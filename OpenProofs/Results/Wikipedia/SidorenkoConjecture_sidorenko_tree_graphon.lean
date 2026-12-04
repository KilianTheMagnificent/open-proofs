import FormalConjectures.Wikipedia.SidorenkoConjecture
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `SidorenkoConjecture.sidorenko_tree_graphon`

Upstream: `SidorenkoConjecture.sidorenko_tree_graphon` (category research solved), `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` line 107.
Proof idea: For `|V| ≤ 1` the tree has `0` edges and both sides equal `1`. For `|V| ≥ 2`, first prove the inequality for any strictly positive symmetric measurable kernel `K : [0, 1]^2 → [ε, 1]` (`ε > 0`): set `d(u) = ∫ v, K(u, v)` and `p = ∫ u, d(u)`, and define the root-independent probability density `P(x) = (1/p) * (∏_{e ∈ E(H)} K(x_e)) * (∏_{v ∈ V} d(x_v)^(1 - deg_H(v)))`. By induction on `|V|` (peeling a farthest leaf `ℓ ≠ r` and integrating out its coordinate), every vertex marginal of `P` equals `d(u) / p`. Applying `log t ≤ t - 1` to `t = (∏ K(x_e)) / (I_H * P(x)) = p * (∏ d(x_v)^(deg_H(v) - 1)) / I_H` and integrating gives `log p - log I_H + (|E(H)| - 1) * ∫ (d(u)/p) log d(u) ≤ 0`, while `∫ (d(u)/p) log d(u) ≥ log p`, yielding `I_H ≥ p^|E(H)|`. Finally, apply this to `K_ε = (1 - ε) W + ε` (which satisfies `W ≤ K_ε ≤ W + ε`) and send `ε → 0⁺`.
-/

open Finset SimpleGraph MeasureTheory
open LimitObjects
open SidorenkoConjecture

namespace OpenProofs.SidorenkoConjecture

section TreeGraphonHelpers

universe u

/- Elementary product and measure helpers -/

private lemma integrable_of_bound_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x)

private lemma prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (ha0 : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hdiff : ∀ i ∈ s, b i ≤ a i + ε) :
    ∏ i ∈ s, b i ≤ (∏ i ∈ s, a i) + (s.card : ℝ) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have ha_x : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hab_x : a x ≤ b x := hab x (Finset.mem_insert_self x s)
    have hb1_x : b x ≤ 1 := hb1 x (Finset.mem_insert_self x s)
    have ha1_x : a x ≤ 1 := le_trans hab_x hb1_x
    have hdiff_x : b x ≤ a x + ε := hdiff x (Finset.mem_insert_self x s)
    have ih' : ∏ i ∈ s, b i ≤ (∏ i ∈ s, a i) + (s.card : ℝ) * ε :=
      ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hab i (Finset.mem_insert_of_mem hi))
         (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hdiff i (Finset.mem_insert_of_mem hi))
    have hpb0 : 0 ≤ ∏ i ∈ s, b i :=
      Finset.prod_nonneg fun i hi =>
        le_trans (ha0 i (Finset.mem_insert_of_mem hi)) (hab i (Finset.mem_insert_of_mem hi))
    have hpb1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one
        (fun i hi => le_trans (ha0 i (Finset.mem_insert_of_mem hi)) (hab i (Finset.mem_insert_of_mem hi)))
        (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hpa0 : 0 ≤ ∏ i ∈ s, a i :=
      Finset.prod_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hba_prod : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i :=
      Finset.prod_le_prod (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hstep1 : b x * ∏ i ∈ s, b i - a x * ∏ i ∈ s, a i =
        (b x - a x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i) := by ring
    have h1 : (b x - a x) * ∏ i ∈ s, b i ≤ ε * 1 :=
      mul_le_mul (by linarith) hpb1 hpb0 hε
    have h2 : a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i) ≤ 1 * ((s.card : ℝ) * ε) :=
      mul_le_mul ha1_x (by linarith) (by linarith) zero_le_one
    push_cast
    linarith

private def insertCoord {V : Type*} [DecidableEq V] (ℓ : V) (y : UnitInterval)
    (x' : {v : V // v ≠ ℓ} → UnitInterval) : V → UnitInterval :=
  fun v => if h : v = ℓ then y else x' ⟨v, h⟩

private lemma integral_pi_split_vertex {V : Type*} [Fintype V] [DecidableEq V] (ℓ : V)
    {F : (V → UnitInterval) → ℝ} (hF : Integrable F (Measure.pi fun _ => volume)) :
    ∫ x : V → UnitInterval, F x ∂(Measure.pi fun _ => volume) =
      ∫ x' : {v : V // v ≠ ℓ} → UnitInterval,
        ∫ y : UnitInterval, F (insertCoord ℓ y x') ∂volume
        ∂(Measure.pi fun _ => volume) := by
  let μV : Measure (V → UnitInterval) := Measure.pi (fun _ : V => (volume : Measure UnitInterval))
  let μNe : Measure ({v : V // ¬ v = ℓ} → UnitInterval) :=
    Measure.pi (fun _ : {v : V // ¬ v = ℓ} => (volume : Measure UnitInterval))
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => UnitInterval) (fun v => v = ℓ)
  let e2 := MeasurableEquiv.piUnique (fun _ : {v : V // v = ℓ} => UnitInterval)
  let e3 := e2.prodCongr (MeasurableEquiv.refl ({v : V // ¬ v = ℓ} → UnitInterval))
  let e := e1.trans e3
  have hmp1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : V => (volume : Measure UnitInterval)) (fun v => v = ℓ)
  have hmp2 := MeasureTheory.measurePreserving_piUnique
    (X := fun _ : {v : V // v = ℓ} => UnitInterval) (fun _ => (volume : Measure UnitInterval))
  have hmp3 := hmp2.prod (MeasurePreserving.id μNe)
  have hmp1' : MeasurePreserving e1 μV
      ((@Measure.pi {v : V // v = ℓ} _ (Fintype.subtypeEq ℓ) _
        (fun _ => (volume : Measure UnitInterval))).prod μNe) := by
    convert hmp1
  have hmp : MeasurePreserving e μV (volume.prod μNe) := hmp3.comp hmp1'
  have hsymm_eq : ∀ p : UnitInterval × ({v : V // v ≠ ℓ} → UnitInterval),
      e.symm p = insertCoord ℓ p.1 p.2 := by
    rintro ⟨y, x'⟩
    funext v
    by_cases hv : v = ℓ
    · subst hv
      simp [e, e1, e2, e3, insertCoord, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd, MeasurableEquiv.prodCongr, Equiv.prodCongr]
    · simp [e, e1, e2, e3, insertCoord, hv, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd, MeasurableEquiv.prodCongr, Equiv.prodCongr]
  have hcomp : ∫ x : V → UnitInterval, F x ∂μV =
      ∫ p : UnitInterval × ({v : V // v ≠ ℓ} → UnitInterval), F (e.symm p) ∂(volume.prod μNe) := by
    rw [← hmp.symm.integral_comp']
  have hint_prod : Integrable (fun p : UnitInterval × ({v : V // v ≠ ℓ} → UnitInterval) =>
      F (insertCoord ℓ p.1 p.2)) (volume.prod μNe) := by
    have h := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [hsymm_eq]
  rw [hcomp]
  have hcongr :
      ∫ p : UnitInterval × ({v : V // v ≠ ℓ} → UnitInterval), F (e.symm p) ∂(volume.prod μNe) =
        ∫ p : UnitInterval × ({v : V // v ≠ ℓ} → UnitInterval), F (insertCoord ℓ p.1 p.2) ∂(volume.prod μNe) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only; rw [hsymm_eq])
  rw [hcongr]
  exact MeasureTheory.integral_prod_symm _ hint_prod

/- Tree leaf-peeling helpers -/

private lemma exists_leaf_ne {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (hcard : 2 ≤ Fintype.card V) (r : V) :
    ∃ ℓ q : V, ℓ ≠ r ∧ q ≠ ℓ ∧ H.Adj q ℓ ∧ H.neighborFinset ℓ = {q} := by
  obtain ⟨ℓ, -, hℓmax⟩ := Finset.exists_max_image Finset.univ (fun v => H.dist r v)
    (Finset.univ_nonempty_iff.mpr hTree.connected.nonempty)
  have hne_exists : ∃ v : V, v ≠ r := by
    by_contra hall
    push Not at hall
    have hss : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hss
    omega
  obtain ⟨v₀, hv₀⟩ := hne_exists
  have hdist_v0_pos : 0 < H.dist r v₀ := by
    by_contra h0
    have hzd : H.dist r v₀ = 0 := by omega
    have hreach : H.Reachable r v₀ := hTree.connected r v₀
    have heq : r = v₀ := (SimpleGraph.Reachable.dist_eq_zero_iff hreach).mp hzd
    exact hv₀ heq.symm
  have hdist_pos : 0 < H.dist r ℓ := lt_of_lt_of_le hdist_v0_pos (hℓmax v₀ (Finset.mem_univ v₀))
  have hℓr : ℓ ≠ r := by
    rintro rfl
    simp at hdist_pos
  obtain ⟨p0, hp0_len⟩ := (hTree.connected r ℓ).exists_walk_length_eq_dist
  let p : H.Walk r ℓ := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_len : p.length = H.dist r ℓ := by
    have h1 : H.dist r ℓ ≤ p.length := SimpleGraph.dist_le p
    have h2 : p.length ≤ p0.length := p0.length_bypass_le_length
    omega
  have hp_rev_path : p.reverse.IsPath := hp_path.reverse
  cases hrev : p.reverse with
  | nil =>
    exfalso
    exact hℓr rfl
  | @cons _ q _ hℓq p' =>
    have hqℓ : H.Adj q ℓ := hℓq.symm
    have hq_ne : q ≠ ℓ := hqℓ.ne
    refine ⟨ℓ, q, hℓr, hq_ne, hqℓ, ?_⟩
    ext w
    rw [mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hℓw
      have hdw_le : H.dist r w ≤ H.dist r ℓ := hℓmax w (Finset.mem_univ w)
      have hdw_ne : H.dist r ℓ ≠ H.dist r w := hTree.dist_ne_of_adj r hℓw
      have hdw_lt : H.dist r w < H.dist r ℓ := by omega
      obtain ⟨pw0, hpw0_len⟩ := (hTree.connected r w).exists_walk_length_eq_dist
      let pw : H.Walk r w := pw0.bypass
      have hpw_path : pw.IsPath := pw0.bypass_isPath
      have hpw_len_lt : pw.length < H.dist r ℓ := by
        have hle : pw.length ≤ pw0.length := pw0.length_bypass_le_length
        omega
      have hℓ_not_mem : ℓ ∉ pw.support := by
        intro hmem
        let htake := pw.takeUntil ℓ hmem
        have hle1 : H.dist r ℓ ≤ htake.length := SimpleGraph.dist_le htake
        have hle2 : htake.length ≤ pw.length := SimpleGraph.Walk.length_takeUntil_le_length pw hmem
        omega
      have hpw_rev_path : pw.reverse.IsPath := hpw_path.reverse
      have hℓ_not_mem_rev : ℓ ∉ pw.reverse.support := by
        simpa [SimpleGraph.Walk.support_reverse] using hℓ_not_mem
      have hpath2 : (SimpleGraph.Walk.cons hℓw pw.reverse).IsPath :=
        SimpleGraph.Walk.IsPath.cons hpw_rev_path hℓ_not_mem_rev
      have hpath1 : (SimpleGraph.Walk.cons hℓq p').IsPath := hrev ▸ hp_rev_path
      have huniq := hTree.existsUnique_path ℓ r
      have heq_walk : SimpleGraph.Walk.cons hℓw pw.reverse = SimpleGraph.Walk.cons hℓq p' :=
        huniq.unique hpath2 hpath1
      have hsup := congrArg SimpleGraph.Walk.support heq_walk
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
      have h2 := hsup.2
      rw [← SimpleGraph.Walk.cons_tail_support pw.reverse, ← SimpleGraph.Walk.cons_tail_support p',
        List.cons.injEq] at h2
      exact h2.1
    · rintro rfl
      exact hℓq

private lemma induce_ne_leaf_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    {ℓ q : V} (hdeg1 : H.neighborFinset ℓ = {q}) (hne : ∃ v : V, v ≠ ℓ) :
    (H.induce {v : V | v ≠ ℓ}).IsTree := by
  have hne' : Nonempty ↑{v : V | v ≠ ℓ} := let ⟨v, hv⟩ := hne; ⟨⟨v, hv⟩⟩
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · obtain ⟨p, hp⟩ := (hTree.existsUnique_path u.1 v.1).exists
    have hℓ_not_mem : ℓ ∉ p.support := by
      intro hmem
      have hu : u.1 ≠ ℓ := u.2
      have hv : v.1 ≠ ℓ := v.2
      let p1 := p.takeUntil ℓ hmem
      let p2 := p.dropUntil ℓ hmem
      have hcat : p1.append p2 = p := SimpleGraph.Walk.take_spec p hmem
      have h1_step : ∃ (x : V) (hℓx : H.Adj ℓ x) (r1 : H.Walk x u.1),
          p1.reverse = SimpleGraph.Walk.cons hℓx r1 := by
        have haux : ∀ {a : V} (w : H.Walk ℓ a), a ≠ ℓ →
            ∃ (x : V) (hℓx : H.Adj ℓ x) (r : H.Walk x a), w = SimpleGraph.Walk.cons hℓx r := by
          intro a w ha
          cases w with
          | nil => exact absurd rfl ha
          | cons hℓx r => exact ⟨_, hℓx, r, rfl⟩
        exact haux p1.reverse hu
      have h2_step : ∃ (y : V) (hℓy : H.Adj ℓ y) (r2 : H.Walk y v.1),
          p2 = SimpleGraph.Walk.cons hℓy r2 := by
        have haux : ∀ {b : V} (w : H.Walk ℓ b), b ≠ ℓ →
            ∃ (y : V) (hℓy : H.Adj ℓ y) (r : H.Walk y b), w = SimpleGraph.Walk.cons hℓy r := by
          intro b w hb
          cases w with
          | nil => exact absurd rfl hb
          | cons hℓy r => exact ⟨_, hℓy, r, rfl⟩
        exact haux p2 hv
      rcases h1_step with ⟨x, hℓx, r1, hp1r⟩
      rcases h2_step with ⟨y, hℓy, r2, hp2c⟩
      have hx : x = q := by
        have : x ∈ H.neighborFinset ℓ := (H.mem_neighborFinset ℓ x).mpr hℓx
        rw [hdeg1, Finset.mem_singleton] at this
        exact this
      have hy : y = q := by
        have : y ∈ H.neighborFinset ℓ := (H.mem_neighborFinset ℓ y).mpr hℓy
        rw [hdeg1, Finset.mem_singleton] at this
        exact this
      have hnodup : p.support.Nodup := hp.support_nodup
      rw [← hcat, SimpleGraph.Walk.support_append] at hnodup
      have hq_in_tail : q ∈ p2.support.tail := by
        rw [hp2c, SimpleGraph.Walk.support_cons, List.tail_cons, ← hy]
        exact SimpleGraph.Walk.start_mem_support r2
      have hq_in_p1 : q ∈ p1.support := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hp1r,
          SimpleGraph.Walk.support_cons, ← hx]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r1)
      exact (List.nodup_append.mp hnodup).2.2 q hq_in_p1 q hq_in_tail rfl
    exact ⟨p.induce {v : V | v ≠ ℓ} (fun z hz => fun h => hℓ_not_mem (h ▸ hz))⟩
  · intro u c hc
    have hmap : (c.map (SimpleGraph.Embedding.induce (G := H) {v : V | v ≠ ℓ}).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := H) {v : V | v ≠ ℓ}).injective
    exact hTree.isAcyclic _ hmap

/- Strictly positive symmetric kernel Sidorenko proof for trees -/

private def evalEdgeK {V : Type*} (K : UnitInterval × UnitInterval → ℝ)
    (hK_symm : ∀ u v, K (u, v) = K (v, u)) (x : V → UnitInterval) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => K (x u, x v), fun u v => hK_symm (x u) (x v)⟩ e

private lemma evalEdgeK_mk {V : Type*} (K : UnitInterval × UnitInterval → ℝ)
    (hK_symm : ∀ u v, K (u, v) = K (v, u)) (x : V → UnitInterval) (u v : V) :
    evalEdgeK K hK_symm x s(u, v) = K (x u, x v) := rfl

private lemma measurable_evalEdgeK {V : Type*} (K : UnitInterval × UnitInterval → ℝ)
    (hK_meas : Measurable K) (hK_symm : ∀ u v, K (u, v) = K (v, u)) (e : Sym2 V) :
    Measurable (fun x : V → UnitInterval => evalEdgeK K hK_symm x e) := by
  induction e using Sym2.ind with
  | _ u v =>
    exact hK_meas.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

private noncomputable def treeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (K : UnitInterval × UnitInterval → ℝ) (hK_symm : ∀ u v, K (u, v) = K (v, u))
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → UnitInterval) : ℝ :=
  let d : UnitInterval → ℝ := fun u => ∫ v : UnitInterval, K (u, v) ∂volume
  let p : ℝ := ∫ u : UnitInterval, d u ∂volume
  (1 / p) * (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) *
    (∏ v : V, (d (x v)) ^ (1 - (H.degree v : ℤ)))

private lemma treeWeight_props {V : Type*} [Fintype V] [DecidableEq V]
    (K : UnitInterval × UnitInterval → ℝ) (hK_meas : Measurable K)
    (hK_symm : ∀ u v, K (u, v) = K (v, u)) {ε : ℝ} (hε : 0 < ε)
    (hK_ge : ∀ q, ε ≤ K q) (hK_le : ∀ q, K q ≤ 1)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Measurable (treeWeight K hK_symm H) ∧
      (∀ x, 0 < treeWeight K hK_symm H x) ∧
      ∃ C : ℝ, ∀ x, |treeWeight K hK_symm H x| ≤ C := by
  let d : UnitInterval → ℝ := fun u => ∫ v : UnitInterval, K (u, v) ∂volume
  let p : ℝ := ∫ u : UnitInterval, d u ∂volume
  have hKu : StronglyMeasurable (Function.uncurry fun u v : UnitInterval => K (u, v)) :=
    hK_meas.stronglyMeasurable
  have hd_meas : Measurable d := hKu.integral_prod_right.measurable
  have hK_int : ∀ u, Integrable (fun v : UnitInterval => K (u, v)) volume := fun u =>
    integrable_of_bound_meas (hK_meas.comp (measurable_const.prodMk measurable_id)) 1
      (fun v => by rw [abs_of_nonneg (le_trans hε.le (hK_ge _))]; exact hK_le _)
  have hd_ge : ∀ u, ε ≤ d u := fun u => by
    calc ε = ∫ _ : UnitInterval, ε ∂volume := by simp
      _ ≤ ∫ v : UnitInterval, K (u, v) ∂volume :=
          integral_mono (integrable_const ε) (hK_int u) (fun v => hK_ge (u, v))
  have hd_le : ∀ u, d u ≤ 1 := fun u => by
    calc ∫ v : UnitInterval, K (u, v) ∂volume
        ≤ ∫ _ : UnitInterval, (1 : ℝ) ∂volume :=
          integral_mono (hK_int u) (integrable_const 1) (fun v => hK_le (u, v))
      _ = 1 := by simp
  have hd_int : Integrable d volume :=
    integrable_of_bound_meas hd_meas 1 (fun u => by
      rw [abs_of_nonneg (le_trans hε.le (hd_ge u))]; exact hd_le u)
  have hp_ge : ε ≤ p := by
    calc ε = ∫ _ : UnitInterval, ε ∂volume := by simp
      _ ≤ ∫ u : UnitInterval, d u ∂volume :=
          integral_mono (integrable_const ε) hd_int hd_ge
  have hp_pos : 0 < p := lt_of_lt_of_le hε hp_ge
  have hε_le1 : ε ≤ 1 := le_trans (hK_ge (0, 0)) (hK_le (0, 0))
  have hmeas : Measurable (treeWeight K hK_symm H) := by
    unfold treeWeight
    refine (measurable_const.mul (Finset.measurable_prod _ fun e _ =>
      measurable_evalEdgeK K hK_meas hK_symm e)).mul ?_
    refine Finset.measurable_prod _ fun v _ => ?_
    exact (hd_meas.comp (measurable_pi_apply v)).pow_const _
  have hpos : ∀ x, 0 < treeWeight K hK_symm H x := by
    intro x
    unfold treeWeight
    refine mul_pos (mul_pos (one_div_pos.mpr hp_pos) ?_) ?_
    · refine Finset.prod_pos fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => exact lt_of_lt_of_le hε (hK_ge _)
    · refine Finset.prod_pos fun v _ => zpow_pos (lt_of_lt_of_le hε (hd_ge _)) _
  refine ⟨hmeas, hpos, (1 / p) * ∏ v : V, ε ^ (-(H.degree v : ℤ)), fun x => ?_⟩
  rw [abs_of_pos (hpos x)]
  unfold treeWeight
  have hpe_le : ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e ≤ 1 := by
    refine Finset.prod_le_one (fun e _ => ?_) (fun e _ => ?_)
    · induction e using Sym2.ind with
      | _ u v => exact le_trans hε.le (hK_ge _)
    · induction e using Sym2.ind with
      | _ u v => exact hK_le _
  have hpd_le : ∏ v : V, (d (x v)) ^ (1 - (H.degree v : ℤ)) ≤
      ∏ v : V, ε ^ (-(H.degree v : ℤ)) := by
    refine Finset.prod_le_prod (fun v _ => (zpow_pos (lt_of_lt_of_le hε (hd_ge _)) _).le) fun v _ => ?_
    have hdu_pos : 0 < d (x v) := lt_of_lt_of_le hε (hd_ge (x v))
    calc (d (x v)) ^ (1 - (H.degree v : ℤ))
        = d (x v) * (d (x v)) ^ (-(H.degree v : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ hdu_pos.ne', zpow_one]
      _ ≤ 1 * (d (x v)) ^ (-(H.degree v : ℤ)) :=
          mul_le_mul_of_nonneg_right (hd_le _) (zpow_pos hdu_pos _).le
      _ = ((d (x v)) ^ (H.degree v))⁻¹ := by rw [one_mul, zpow_neg, zpow_natCast]
      _ ≤ (ε ^ (H.degree v))⁻¹ :=
          inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le (hd_ge _) _)
      _ = ε ^ (-(H.degree v : ℤ)) := by rw [zpow_neg, zpow_natCast]
  calc (1 / p) * (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) *
          (∏ v : V, (d (x v)) ^ (1 - (H.degree v : ℤ)))
      ≤ (1 / p) * 1 * (∏ v : V, ε ^ (-(H.degree v : ℤ))) := by
        refine mul_le_mul ?_ hpd_le (Finset.prod_nonneg fun v _ =>
          (zpow_pos (lt_of_lt_of_le hε (hd_ge _)) _).le) (by positivity)
        exact mul_le_mul_of_nonneg_left hpe_le (one_div_nonneg.mpr hp_pos.le)
    _ = (1 / p) * ∏ v : V, ε ^ (-(H.degree v : ℤ)) := by ring

private lemma treeWeight_marginal_aux (K : UnitInterval × UnitInterval → ℝ)
    (hK_meas : Measurable K) (hK_symm : ∀ u v, K (u, v) = K (v, u))
    {ε : ℝ} (hε : 0 < ε) (hK_ge : ∀ q, ε ≤ K q) (hK_le : ∀ q, K q ≤ 1)
    (φ : UnitInterval → ℝ) (hφ_meas : Measurable φ) (Cφ : ℝ) (hφ_bd : ∀ u, |φ u| ≤ Cφ) :
    ∀ n : ℕ, 2 ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : SimpleGraph V) [DecidableRel H.Adj],
        Fintype.card V = n → H.IsTree → ∀ r : V,
          ∫ x : V → UnitInterval, treeWeight K hK_symm H x * φ (x r)
            ∂(Measure.pi fun _ => volume) =
          ∫ u : UnitInterval,
            ((∫ v : UnitInterval, K (u, v) ∂volume) /
              (∫ u' : UnitInterval, ∫ v : UnitInterval, K (u', v) ∂volume ∂volume)) *
              φ u ∂volume := by
  let d : UnitInterval → ℝ := fun u => ∫ v : UnitInterval, K (u, v) ∂volume
  let p : ℝ := ∫ u : UnitInterval, d u ∂volume
  have hK_int : ∀ u, Integrable (fun v : UnitInterval => K (u, v)) volume := fun u =>
    integrable_of_bound_meas (hK_meas.comp (measurable_const.prodMk measurable_id)) 1
      (fun v => by rw [abs_of_nonneg (le_trans hε.le (hK_ge _))]; exact hK_le _)
  have hd_ge : ∀ u, ε ≤ d u := fun u => by
    calc ε = ∫ _ : UnitInterval, ε ∂volume := by simp
      _ ≤ ∫ v : UnitInterval, K (u, v) ∂volume :=
          integral_mono (integrable_const ε) (hK_int u) (fun v => hK_ge (u, v))
  have hd_pos : ∀ u, 0 < d u := fun u => lt_of_lt_of_le hε (hd_ge u)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ H _ hcard hTree r
    obtain ⟨ℓ, q, hℓr, hqℓ, hqℓ_adj, hℓ_nbr⟩ := exists_leaf_ne H hTree (by omega) r
    let V' := {v : V // v ≠ ℓ}
    let H' : SimpleGraph V' := H.induce {v : V | v ≠ ℓ}
    let q' : V' := ⟨q, hqℓ⟩
    let r' : V' := ⟨r, hℓr.symm⟩
    have hcard_V' : Fintype.card V' + 1 = n := by
      have h1 : Fintype.card V' = Fintype.card V - 1 := by
        simp [V', Fintype.card_subtype_compl]
      omega
    have hdeg_ℓ : H.degree ℓ = 1 := by
      rw [← card_neighborFinset_eq_degree, hℓ_nbr, Finset.card_singleton]
    have hdeg_q : H.degree q = H'.degree q' + 1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hbij : (H.neighborFinset q).erase ℓ =
          (H'.neighborFinset q').map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext v
        simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hvℓ, hqv⟩
          exact ⟨⟨v, hvℓ⟩, hqv, rfl⟩
        · rintro ⟨⟨v, hvℓ⟩, hqv, rfl⟩
          exact ⟨hvℓ, hqv⟩
      have hℓ_mem : ℓ ∈ H.neighborFinset q := (H.mem_neighborFinset q ℓ).mpr hqℓ_adj
      have hcard_er := Finset.card_erase_add_one hℓ_mem
      rw [hbij, Finset.card_map] at hcard_er
      omega
    have hdeg_other : ∀ v : V', v ≠ q' → H.degree v.1 = H'.degree v := by
      intro v hvq
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hbij : H.neighborFinset v.1 =
          (H'.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hvw
          have hwℓ : w ≠ ℓ := by
            rintro rfl
            have hv_in : v.1 ∈ H.neighborFinset w := (H.mem_neighborFinset w v.1).mpr hvw.symm
            rw [hℓ_nbr, Finset.mem_singleton] at hv_in
            exact hvq (Subtype.ext hv_in)
          exact ⟨⟨w, hwℓ⟩, hvw, rfl⟩
        · rintro ⟨⟨w, _⟩, hvw, rfl⟩
          exact hvw
      rw [hbij, Finset.card_map]
    have hedge_split :
        H.edgeFinset =
          insert s(q, ℓ)
            (H'.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
      ext e
      simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      induction e using Sym2.ind with
      | _ u v =>
        change H.Adj u v ↔ s(u, v) = s(q, ℓ) ∨
          ∃ a, a ∈ H'.edgeSet ∧ Sym2.map Subtype.val a = s(u, v)
        constructor
        · intro huv
          by_cases hu : u = ℓ
          · subst hu
            have hvq : v = q := by
              have : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr huv
              rw [hℓ_nbr, Finset.mem_singleton] at this
              exact this
            subst hvq
            exact Or.inl Sym2.eq_swap
          · by_cases hv : v = ℓ
            · subst hv
              have huq : u = q := by
                have : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr huv.symm
                rw [hℓ_nbr, Finset.mem_singleton] at this
                exact this
              subst huq
              exact Or.inl rfl
            · exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
        · rintro (heq | ⟨a, ha, heq⟩)
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hqℓ_adj
            · exact hqℓ_adj.symm
          · induction a using Sym2.ind with
            | _ u' v' =>
              change H.Adj u'.1 v'.1 at ha
              change s(u'.1, v'.1) = s(u, v) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ha
              · exact ha.symm
    have hnotmem_edge :
        s(q, ℓ) ∉ H'.edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro a _ heq
      induction a using Sym2.ind with
      | _ u' v' =>
        change s(u'.1, v'.1) = s(q, ℓ) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact v'.2 h2
        · exact u'.2 h1
    obtain ⟨hw_meas, _, Cw, hw_bd⟩ := treeWeight_props K hK_meas hK_symm hε hK_ge hK_le H
    have hint_F : Integrable (fun x : V → UnitInterval => treeWeight K hK_symm H x * φ (x r))
        (Measure.pi fun _ => volume) := by
      refine integrable_of_bound_meas (hw_meas.mul (hφ_meas.comp (measurable_pi_apply r)))
        (max 0 Cw * max 0 Cφ) (fun x => ?_)
      rw [abs_mul]
      exact mul_le_mul (le_trans (hw_bd x) (le_max_right _ _))
        (le_trans (hφ_bd _) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
    rw [integral_pi_split_vertex ℓ hint_F]
    have hfactor : ∀ (x' : V' → UnitInterval) (y : UnitInterval),
        treeWeight K hK_symm H (insertCoord ℓ y x') * φ (insertCoord ℓ y x' r) =
          (treeWeight K hK_symm H' x' * φ (x' r')) * (K (x' q', y) / d (x' q')) := by
      intro x' y
      have hcoord_ℓ : insertCoord ℓ y x' ℓ = y := by simp [insertCoord]
      have hcoord_v : ∀ v : V', insertCoord ℓ y x' v.1 = x' v := fun v => by
        simp [insertCoord, v.2]
      have hprod_edge :
          ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm (insertCoord ℓ y x') e =
            K (x' q', y) * ∏ e ∈ H'.edgeFinset, evalEdgeK K hK_symm x' e := by
        rw [hedge_split, Finset.prod_insert hnotmem_edge, Finset.prod_map]
        congr 1
        · rw [evalEdgeK_mk, hcoord_ℓ, hcoord_v q']
        · refine Finset.prod_congr rfl fun e _ => ?_
          induction e using Sym2.ind with
          | _ u' v' =>
            change evalEdgeK K hK_symm (insertCoord ℓ y x') s(u'.1, v'.1) =
              evalEdgeK K hK_symm x' s(u', v')
            rw [evalEdgeK_mk, evalEdgeK_mk, hcoord_v u', hcoord_v v']
      have hprod_deg :
          ∏ v : V, (d (insertCoord ℓ y x' v)) ^ (1 - (H.degree v : ℤ)) =
            (∏ v : V', (d (x' v)) ^ (1 - (H'.degree v : ℤ))) / d (x' q') := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
        have hℓ_term : (d (insertCoord ℓ y x' ℓ)) ^ (1 - (H.degree ℓ : ℤ)) = 1 := by
          rw [hdeg_ℓ]
          simp
        rw [hℓ_term, one_mul]
        have hbij_V :
            ∏ v ∈ Finset.univ.erase ℓ, (d (insertCoord ℓ y x' v)) ^ (1 - (H.degree v : ℤ)) =
              ∏ v : V', (d (x' v)) ^ (1 - (H.degree v.1 : ℤ)) := by
          symm
          refine Finset.prod_bij (fun (v : V') _ => v.1) ?_ ?_ ?_ ?_
          · intro v _
            exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
          · intro v₁ _ v₂ _ heq
            exact Subtype.ext heq
          · intro v hv
            exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
          · intro v _
            rw [hcoord_v v]
        rw [hbij_V]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q'),
          ← Finset.mul_prod_erase Finset.univ (fun v : V' => (d (x' v)) ^ (1 - (H'.degree v : ℤ)))
            (Finset.mem_univ q')]
        have hrest :
            ∏ v ∈ Finset.univ.erase q', (d (x' v)) ^ (1 - (H.degree v.1 : ℤ)) =
              ∏ v ∈ Finset.univ.erase q', (d (x' v)) ^ (1 - (H'.degree v : ℤ)) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          rw [hdeg_other v (Finset.mem_erase.mp hv).1]
        rw [hrest, hdeg_q]
        have hq_exp :
            (d (x' q')) ^ (1 - ((H'.degree q' + 1 : ℕ) : ℤ)) =
              (d (x' q')) ^ (1 - (H'.degree q' : ℤ)) / d (x' q') := by
          have hexp : (1 - ((H'.degree q' + 1 : ℕ) : ℤ)) = (1 - (H'.degree q' : ℤ)) - 1 := by
            push_cast
            ring
          rw [hexp, zpow_sub_one₀ (hd_pos _).ne', div_eq_mul_inv]
        rw [hq_exp]
        ring
      have hcoord_r : insertCoord ℓ y x' r = x' r' := hcoord_v r'
      rw [hcoord_r]
      change ((1 / p) * (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm (insertCoord ℓ y x') e) *
          (∏ v : V, (d (insertCoord ℓ y x' v)) ^ (1 - (H.degree v : ℤ)))) * φ (x' r') =
        (((1 / p) * (∏ e ∈ H'.edgeFinset, evalEdgeK K hK_symm x' e) *
          (∏ v : V', (d (x' v)) ^ (1 - (H'.degree v : ℤ)))) * φ (x' r')) *
            (K (x' q', y) / d (x' q'))
      rw [hprod_edge, hprod_deg]
      ring
    have hinner : ∀ x' : V' → UnitInterval,
        ∫ y : UnitInterval, treeWeight K hK_symm H (insertCoord ℓ y x') * φ (insertCoord ℓ y x' r) ∂volume =
          treeWeight K hK_symm H' x' * φ (x' r') := by
      intro x'
      simp_rw [hfactor x']
      rw [integral_const_mul, integral_div]
      have hcancel : (∫ y : UnitInterval, K (x' q', y) ∂volume) / d (x' q') = 1 :=
        div_self (hd_pos (x' q')).ne'
      rw [hcancel, mul_one]
    simp_rw [hinner]
    by_cases hn2 : n = 2
    · have hcard1 : Fintype.card V' = 1 := by omega
      let _instU : Unique V' := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard1).some
      have hH'_edges : H'.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b => exact H'.ne_of_adj he (Subsingleton.elim a b)
      have hH'_deg : ∀ v : V', H'.degree v = 0 := fun v => by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_neighborFinset] at hw
        exact H'.ne_of_adj hw (Subsingleton.elim v w)
      have htw_simp : ∀ x' : V' → UnitInterval,
          treeWeight K hK_symm H' x' * φ (x' r') = (d (x' default) / p) * φ (x' default) := by
        intro x'
        change ((1 / p) * (∏ e ∈ H'.edgeFinset, evalEdgeK K hK_symm x' e) *
            (∏ v : V', (d (x' v)) ^ (1 - (H'.degree v : ℤ)))) * φ (x' r') = _
        rw [hH'_edges, Finset.prod_empty, mul_one]
        have hprod_v : ∏ v : V', (d (x' v)) ^ (1 - (H'.degree v : ℤ)) = d (x' default) := by
          have huniv : (Finset.univ : Finset V') = {default} := by
            ext v
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Subsingleton.elim v default
          rw [huniv, Finset.prod_singleton, hH'_deg default]
          simp
        rw [hprod_v, Subsingleton.elim r' default]
        ring
      simp_rw [htw_simp]
      have hmpU := MeasureTheory.measurePreserving_piUnique
        (X := fun _ : V' => UnitInterval) (fun _ => (volume : Measure UnitInterval))
      exact hmpU.integral_comp' (g := fun u => (d u / p) * φ u)
    · have hH'_tree : H'.IsTree := induce_ne_leaf_isTree H hTree hℓ_nbr ⟨r, hℓr.symm⟩
      exact ih (Fintype.card V') (by omega) (by omega) H' rfl hH'_tree r'

private lemma sidorenko_tree_pos_kernel {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree) (hcard : 2 ≤ Fintype.card V)
    (K : UnitInterval × UnitInterval → ℝ) (hK_meas : Measurable K)
    (hK_symm : ∀ u v, K (u, v) = K (v, u)) {ε : ℝ} (hε : 0 < ε)
    (hK_ge : ∀ q, ε ≤ K q) (hK_le : ∀ q, K q ≤ 1) :
    (∫ q : UnitInterval × UnitInterval, K q ∂(volume.prod volume)) ^ H.edgeFinset.card ≤
      ∫ x : V → UnitInterval, (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e)
        ∂(Measure.pi fun _ => volume) := by
  let μV : Measure (V → UnitInterval) := Measure.pi (fun _ : V => (volume : Measure UnitInterval))
  let d : UnitInterval → ℝ := fun u => ∫ v : UnitInterval, K (u, v) ∂volume
  let p : ℝ := ∫ u : UnitInterval, d u ∂volume
  let I_H : ℝ := ∫ x : V → UnitInterval, (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) ∂μV
  have hK_int_prod : Integrable K (volume.prod volume) :=
    integrable_of_bound_meas hK_meas 1 (fun q => by
      rw [abs_of_nonneg (le_trans hε.le (hK_ge q))]; exact hK_le q)
  have hp_eq : ∫ q : UnitInterval × UnitInterval, K q ∂(volume.prod volume) = p :=
    MeasureTheory.integral_prod K hK_int_prod
  rw [hp_eq]
  have hKu : StronglyMeasurable (Function.uncurry fun u v : UnitInterval => K (u, v)) :=
    hK_meas.stronglyMeasurable
  have hd_meas : Measurable d := hKu.integral_prod_right.measurable
  have hK_int : ∀ u, Integrable (fun v : UnitInterval => K (u, v)) volume := fun u =>
    integrable_of_bound_meas (hK_meas.comp (measurable_const.prodMk measurable_id)) 1
      (fun v => by rw [abs_of_nonneg (le_trans hε.le (hK_ge _))]; exact hK_le _)
  have hd_ge : ∀ u, ε ≤ d u := fun u => by
    calc ε = ∫ _ : UnitInterval, ε ∂volume := by simp
      _ ≤ ∫ v : UnitInterval, K (u, v) ∂volume :=
          integral_mono (integrable_const ε) (hK_int u) (fun v => hK_ge (u, v))
  have hd_le : ∀ u, d u ≤ 1 := fun u => by
    calc ∫ v : UnitInterval, K (u, v) ∂volume
        ≤ ∫ _ : UnitInterval, (1 : ℝ) ∂volume :=
          integral_mono (hK_int u) (integrable_const 1) (fun v => hK_le (u, v))
      _ = 1 := by simp
  have hd_pos : ∀ u, 0 < d u := fun u => lt_of_lt_of_le hε (hd_ge u)
  have hd_int : Integrable d volume :=
    integrable_of_bound_meas hd_meas 1 (fun u => by
      rw [abs_of_nonneg (hd_pos u).le]; exact hd_le u)
  have hp_ge : ε ≤ p := by
    calc ε = ∫ _ : UnitInterval, ε ∂volume := by simp
      _ ≤ ∫ u : UnitInterval, d u ∂volume :=
          integral_mono (integrable_const ε) hd_int hd_ge
  have hp_pos : 0 < p := lt_of_lt_of_le hε hp_ge
  have hprod_meas : Measurable (fun x : V → UnitInterval => ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) :=
    Finset.measurable_prod _ fun e _ => measurable_evalEdgeK K hK_meas hK_symm e
  have hprod_ge : ∀ x, ε ^ H.edgeFinset.card ≤ ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e := by
    intro x
    calc ε ^ H.edgeFinset.card = ∏ _e ∈ H.edgeFinset, ε := by simp
      _ ≤ ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e := by
          refine Finset.prod_le_prod (fun _ _ => hε.le) fun e _ => ?_
          induction e using Sym2.ind with
          | _ u v => exact hK_ge _
  have hprod_le : ∀ x, ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e ≤ 1 := fun x =>
    Finset.prod_le_one (fun e _ => by
      induction e using Sym2.ind with
      | _ u v => exact le_trans hε.le (hK_ge _)) (fun e _ => by
      induction e using Sym2.ind with
      | _ u v => exact hK_le _)
  have hprod_int : Integrable (fun x : V → UnitInterval => ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) μV :=
    integrable_of_bound_meas hprod_meas 1 (fun x => by
      rw [abs_of_nonneg (le_trans (pow_nonneg hε.le _) (hprod_ge x))]; exact hprod_le x)
  have hIH_pos : 0 < I_H := by
    have hge : ε ^ H.edgeFinset.card ≤ I_H := by
      calc ε ^ H.edgeFinset.card = ∫ _ : V → UnitInterval, ε ^ H.edgeFinset.card ∂μV := by simp
        _ ≤ I_H := integral_mono (integrable_const _) hprod_int hprod_ge
    exact lt_of_lt_of_le (pow_pos hε _) hge
  obtain ⟨hw_meas, hw_pos, Cw, hw_bd⟩ := treeWeight_props K hK_meas hK_symm hε hK_ge hK_le H
  have hw_int : Integrable (treeWeight K hK_symm H) μV :=
    integrable_of_bound_meas hw_meas Cw hw_bd
  obtain ⟨r₀⟩ := hTree.connected.nonempty
  have hint_P_eq_one : ∫ x : V → UnitInterval, treeWeight K hK_symm H x ∂μV = 1 := by
    have h1 := treeWeight_marginal_aux K hK_meas hK_symm hε hK_ge hK_le
      (fun _ => 1) measurable_const 1 (fun _ => by norm_num) (Fintype.card V) hcard H rfl hTree r₀
    simp only [mul_one] at h1
    rw [h1, integral_div]
    exact div_self hp_pos.ne'
  have hlog_d_meas : Measurable (fun u : UnitInterval => Real.log (d u)) :=
    Real.measurable_log.comp hd_meas
  have hlog_d_bd : ∀ u : UnitInterval, |Real.log (d u)| ≤ |Real.log ε| := by
    intro u
    have h1 : Real.log ε ≤ Real.log (d u) := Real.log_le_log hε (hd_ge u)
    have h2 : Real.log (d u) ≤ 0 := Real.log_nonpos (hd_pos u).le (hd_le u)
    have h3 : Real.log ε ≤ 0 := le_trans h1 h2
    rw [abs_of_nonpos h2, abs_of_nonpos h3]
    linarith
  have hmarg_log : ∀ v : V,
      ∫ x : V → UnitInterval, treeWeight K hK_symm H x * Real.log (d (x v)) ∂μV =
        ∫ u : UnitInterval, (d u / p) * Real.log (d u) ∂volume := fun v =>
    treeWeight_marginal_aux K hK_meas hK_symm hε hK_ge hK_le
      (fun u => Real.log (d u)) hlog_d_meas |Real.log ε| hlog_d_bd
      (Fintype.card V) hcard H rfl hTree v
  let h : (V → UnitInterval) → ℝ := fun x =>
    p * (∏ v : V, (d (x v)) ^ ((H.degree v : ℤ) - 1)) / I_H
  have hh_pos : ∀ x, 0 < h x := fun x =>
    div_pos (mul_pos hp_pos (Finset.prod_pos fun v _ => zpow_pos (hd_pos _) _)) hIH_pos
  have hPh_eq : ∀ x, treeWeight K hK_symm H x * h x =
      (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) / I_H := by
    intro x
    have hprod_cancel :
        (∏ v : V, (d (x v)) ^ (1 - (H.degree v : ℤ))) *
          (∏ v : V, (d (x v)) ^ ((H.degree v : ℤ) - 1)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun v _ => ?_
      rw [← zpow_add₀ (hd_pos _).ne']
      simp
    dsimp only [treeWeight, h]
    calc (1 / p) * (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) *
            (∏ v : V, (d (x v)) ^ (1 - (H.degree v : ℤ))) *
            (p * (∏ v : V, (d (x v)) ^ ((H.degree v : ℤ) - 1)) / I_H)
        = (p / p) * ((∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) / I_H) *
            ((∏ v : V, (d (x v)) ^ (1 - (H.degree v : ℤ))) *
              (∏ v : V, (d (x v)) ^ ((H.degree v : ℤ) - 1))) := by ring
      _ = (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) / I_H := by
          rw [div_self hp_pos.ne', hprod_cancel, one_mul, mul_one]
  have hlog_h_eq : ∀ x, Real.log (h x) =
      Real.log p - Real.log I_H +
        ∑ v : V, (((H.degree v : ℤ) - 1 : ℤ) : ℝ) * Real.log (d (x v)) := by
    intro x
    dsimp only [h]
    rw [Real.log_div (mul_pos hp_pos (Finset.prod_pos fun v _ => zpow_pos (hd_pos _) _)).ne' hIH_pos.ne',
      Real.log_mul hp_pos.ne' (Finset.prod_pos fun v _ => zpow_pos (hd_pos _) _).ne',
      Real.log_prod (fun v _ => (zpow_pos (hd_pos _) _).ne')]
    have hterm : ∀ v : V, Real.log ((d (x v)) ^ ((H.degree v : ℤ) - 1)) =
        (((H.degree v : ℤ) - 1 : ℤ) : ℝ) * Real.log (d (x v)) := fun v =>
      Real.log_zpow (d (x v)) _
    simp_rw [hterm]
    ring
  have hpointwise : ∀ x, treeWeight K hK_symm H x * Real.log (h x) ≤
      treeWeight K hK_symm H x * h x - treeWeight K hK_symm H x := by
    intro x
    have h1 := Real.log_le_sub_one_of_pos (hh_pos x)
    have h2 := mul_le_mul_of_nonneg_left h1 (hw_pos x).le
    linarith
  have hint_Plh : Integrable (fun x => treeWeight K hK_symm H x * Real.log (h x)) μV := by
    have h_eq : (fun x => treeWeight K hK_symm H x * Real.log (h x)) =
        fun x => (Real.log p - Real.log I_H) * treeWeight K hK_symm H x +
          ∑ v : V, (((H.degree v : ℤ) - 1 : ℤ) : ℝ) *
            (treeWeight K hK_symm H x * Real.log (d (x v))) := by
      funext x
      rw [hlog_h_eq x, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun v _ => ?_
        ring
    rw [h_eq]
    refine (hw_int.const_mul _).add (integrable_finsetSum _ fun v _ => ?_)
    refine Integrable.const_mul ?_ _
    refine integrable_of_bound_meas (hw_meas.mul (hlog_d_meas.comp (measurable_pi_apply v)))
      (max 0 Cw * |Real.log ε|) (fun x => ?_)
    rw [abs_mul]
    exact mul_le_mul (le_trans (hw_bd x) (le_max_right _ _)) (hlog_d_bd _)
      (abs_nonneg _) (le_max_left _ _)
  have hint_Ph : Integrable (fun x => treeWeight K hK_symm H x * h x) μV := by
    simp_rw [hPh_eq]
    exact hprod_int.div_const I_H
  have hKL : ∫ x : V → UnitInterval, treeWeight K hK_symm H x * Real.log (h x) ∂μV ≤ 0 := by
    have hle := integral_mono hint_Plh (hint_Ph.sub hw_int) hpointwise
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hint_Ph hw_int, hint_P_eq_one] at hle
    have hPh_int_eq : ∫ x : V → UnitInterval, treeWeight K hK_symm H x * h x ∂μV = 1 := by
      simp_rw [hPh_eq]
      rw [integral_div]
      exact div_self hIH_pos.ne'
    linarith
  have hLHS_eval :
      ∫ x : V → UnitInterval, treeWeight K hK_symm H x * Real.log (h x) ∂μV =
        Real.log p - Real.log I_H +
          ((H.edgeFinset.card : ℝ) - 1) *
            ∫ u : UnitInterval, (d u / p) * Real.log (d u) ∂volume := by
    have h_eq : (fun x => treeWeight K hK_symm H x * Real.log (h x)) =
        fun x => (Real.log p - Real.log I_H) * treeWeight K hK_symm H x +
          ∑ v : V, (((H.degree v : ℤ) - 1 : ℤ) : ℝ) *
            (treeWeight K hK_symm H x * Real.log (d (x v))) := by
      funext x
      rw [hlog_h_eq x, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun v _ => ?_
        ring
    rw [h_eq]
    have hint_sum_terms : ∀ v ∈ (Finset.univ : Finset V),
        Integrable (fun x : V → UnitInterval =>
          (((H.degree v : ℤ) - 1 : ℤ) : ℝ) * (treeWeight K hK_symm H x * Real.log (d (x v)))) μV := by
      intro v _
      refine Integrable.const_mul ?_ _
      refine integrable_of_bound_meas (hw_meas.mul (hlog_d_meas.comp (measurable_pi_apply v)))
        (max 0 Cw * |Real.log ε|) (fun x => ?_)
      rw [abs_mul]
      exact mul_le_mul (le_trans (hw_bd x) (le_max_right _ _)) (hlog_d_bd _)
        (abs_nonneg _) (le_max_left _ _)
    rw [integral_add (hw_int.const_mul _) (integrable_finsetSum _ hint_sum_terms),
      integral_const_mul, hint_P_eq_one, mul_one, integral_finsetSum _ hint_sum_terms]
    simp_rw [integral_const_mul, hmarg_log]
    rw [← Finset.sum_mul]
    congr 2
    have hsum_deg : ∑ v : V, (H.degree v : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
      have hnat := H.sum_degrees_eq_twice_card_edges
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this
      exact this
    have htree_card : (H.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hTree.card_edgeFinset
      push_cast at this
      exact this
    have hsum_coef :
        ∑ v : V, (((H.degree v : ℤ) - 1 : ℤ) : ℝ) = (H.edgeFinset.card : ℝ) - 1 := by
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum_deg]
      linarith
    exact hsum_coef
  have hentropy_d : Real.log p ≤ ∫ u : UnitInterval, (d u / p) * Real.log (d u) ∂volume := by
    have hpt : ∀ u : UnitInterval, (d u / p) * Real.log (p / d u) ≤ 1 - d u / p := by
      intro u
      have h1 := Real.log_le_sub_one_of_pos (div_pos hp_pos (hd_pos u))
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos (hd_pos u) hp_pos).le
      have h3 : (d u / p) * (p / d u - 1) = 1 - d u / p := by
        field_simp [hp_pos.ne', (hd_pos u).ne']
      linarith
    have hint1 : Integrable (fun u : UnitInterval => (d u / p) * Real.log (d u)) volume :=
      integrable_of_bound_meas ((hd_meas.div_const p).mul hlog_d_meas) ((1 / p) * |Real.log ε|)
        (fun u => by
          rw [abs_mul, abs_of_pos (div_pos (hd_pos u) hp_pos)]
          exact mul_le_mul (div_le_div_of_nonneg_right (hd_le u) hp_pos.le) (hlog_d_bd u)
            (abs_nonneg _) (one_div_nonneg.mpr hp_pos.le))
    have hint2 : Integrable (fun u : UnitInterval => (d u / p) * Real.log p) volume :=
      (hd_int.div_const p).mul_const (Real.log p)
    have hlog_split : ∀ u : UnitInterval,
        (d u / p) * Real.log (p / d u) =
          (d u / p) * Real.log p - (d u / p) * Real.log (d u) := by
      intro u
      rw [Real.log_div hp_pos.ne' (hd_pos u).ne']
      ring
    have hint_lhs : Integrable (fun u : UnitInterval => (d u / p) * Real.log (p / d u)) volume := by
      simp_rw [hlog_split]
      exact hint2.sub hint1
    have hle := integral_mono hint_lhs ((integrable_const 1).sub (hd_int.div_const p)) hpt
    simp only [Pi.sub_apply] at hle
    simp_rw [hlog_split] at hle
    rw [integral_sub hint2 hint1, integral_sub (integrable_const 1) (hd_int.div_const p),
      integral_mul_const, integral_div, div_self hp_pos.ne', one_mul] at hle
    simp at hle
    linarith
  have hedge_ge1 : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    have h1 := hTree.card_edgeFinset
    have : 1 ≤ H.edgeFinset.card := by omega
    exact_mod_cast this
  have hlog_ineq : (H.edgeFinset.card : ℝ) * Real.log p ≤ Real.log I_H := by
    have hmul : ((H.edgeFinset.card : ℝ) - 1) * Real.log p ≤
        ((H.edgeFinset.card : ℝ) - 1) * ∫ u : UnitInterval, (d u / p) * Real.log (d u) ∂volume :=
      mul_le_mul_of_nonneg_left hentropy_d (by linarith)
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log hIH_pos, ← Real.log_pow p H.edgeFinset.card,
    Real.exp_log (pow_pos hp_pos _)] at hexp
  exact hexp

end TreeGraphonHelpers

variable {V W : Type*}

theorem sidorenko_tree_graphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  change (∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume)) ^ H.edgeFinset.card ≤
    ∫ x : V → UnitInterval, (∏ e ∈ H.edgeFinset, W.evalEdge x e) ∂(Measure.pi fun _ => volume)
  by_cases hcard : Fintype.card V ≤ 1
  · have hE0 : H.edgeFinset.card = 0 := by
      have := hTree.card_edgeFinset
      omega
    have hE_empty : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hE0
    rw [hE0, pow_zero, hE_empty]
    simp
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have hW_meas : Measurable (fun q : UnitInterval × UnitInterval => (W q : ℝ)) :=
      measurable_subtype_coe.comp W.measurable
    have hW_int : Integrable (fun q : UnitInterval × UnitInterval => (W q : ℝ)) (volume.prod volume) :=
      integrable_of_bound_meas hW_meas 1 (fun q => by
        rw [abs_of_nonneg (W q).2.1]; exact (W q).2.2)
    have hW_edge_nonneg : 0 ≤ ∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume) :=
      integral_nonneg fun q => (W q).2.1
    have hW_prod_meas : Measurable (fun x : V → UnitInterval => ∏ e ∈ H.edgeFinset, W.evalEdge x e) := by
      refine Finset.measurable_prod _ fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v =>
        exact hW_meas.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))
    have hW_prod_int :
        Integrable (fun x : V → UnitInterval => ∏ e ∈ H.edgeFinset, W.evalEdge x e)
          (Measure.pi fun _ => volume) :=
      integrable_of_bound_meas hW_prod_meas 1 (fun x => by
        have h0 : 0 ≤ ∏ e ∈ H.edgeFinset, W.evalEdge x e := Finset.prod_nonneg fun e _ => by
          induction e using Sym2.ind with
          | _ u v => exact (W (x u, x v)).2.1
        have h1 : ∏ e ∈ H.edgeFinset, W.evalEdge x e ≤ 1 := Finset.prod_le_one (fun e _ => by
          induction e using Sym2.ind with
          | _ u v => exact (W (x u, x v)).2.1) (fun e _ => by
          induction e using Sym2.ind with
          | _ u v => exact (W (x u, x v)).2.2)
        rw [abs_of_nonneg h0]
        exact h1)
    by_contra hlt
    push Not at hlt
    let δ : ℝ :=
      (∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume)) ^ H.edgeFinset.card -
        ∫ x : V → UnitInterval, (∏ e ∈ H.edgeFinset, W.evalEdge x e) ∂(Measure.pi fun _ => volume)
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let ε : ℝ := min (1 / 2) (δ / (2 * (H.edgeFinset.card + 1 : ℝ)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
    have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let K : UnitInterval × UnitInterval → ℝ := fun q => (1 - ε) * (W q : ℝ) + ε
    have hK_meas : Measurable K := (measurable_const.mul hW_meas).add measurable_const
    have hK_symm : ∀ u v, K (u, v) = K (v, u) := fun u v => by
      dsimp only [K]
      rw [W.symmetric u v]
    have hK_ge_ε : ∀ q, ε ≤ K q := fun q => by
      dsimp only [K]
      have h1 : 0 ≤ (1 - ε) * (W q : ℝ) := mul_nonneg (by linarith) (W q).2.1
      linarith
    have hK_le1 : ∀ q, K q ≤ 1 := fun q => by
      dsimp only [K]
      have h1 : (W q : ℝ) ≤ 1 := (W q).2.2
      nlinarith
    have hK_ge_W : ∀ q, (W q : ℝ) ≤ K q := fun q => by
      dsimp only [K]
      have h1 : (W q : ℝ) ≤ 1 := (W q).2.2
      nlinarith
    have hK_le_W_add : ∀ q, K q ≤ (W q : ℝ) + ε := fun q => by
      dsimp only [K]
      have h1 : 0 ≤ (W q : ℝ) := (W q).2.1
      nlinarith
    have hK_int : Integrable K (volume.prod volume) :=
      integrable_of_bound_meas hK_meas 1 (fun q => by
        rw [abs_of_nonneg (le_trans hε_pos.le (hK_ge_ε q))]; exact hK_le1 q)
    have hLHS_le :
        (∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume)) ^ H.edgeFinset.card ≤
          (∫ q : UnitInterval × UnitInterval, K q ∂(volume.prod volume)) ^ H.edgeFinset.card :=
      pow_le_pow_left₀ hW_edge_nonneg (integral_mono hW_int hK_int hK_ge_W) _
    have hmain := sidorenko_tree_pos_kernel H hTree hcard2 K hK_meas hK_symm hε_pos hK_ge_ε hK_le1
    have hK_prod_meas :
        Measurable (fun x : V → UnitInterval => ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e) :=
      Finset.measurable_prod _ fun e _ => measurable_evalEdgeK K hK_meas hK_symm e
    have hK_prod_int :
        Integrable (fun x : V → UnitInterval => ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e)
          (Measure.pi fun _ => volume) :=
      integrable_of_bound_meas hK_prod_meas 1 (fun x => by
        have h0 : 0 ≤ ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e := Finset.prod_nonneg fun e _ => by
          induction e using Sym2.ind with
          | _ u v => exact le_trans hε_pos.le (hK_ge_ε _)
        have h1 : ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e ≤ 1 := Finset.prod_le_one (fun e _ => by
          induction e using Sym2.ind with
          | _ u v => exact le_trans hε_pos.le (hK_ge_ε _)) (fun e _ => by
          induction e using Sym2.ind with
          | _ u v => exact hK_le1 _)
        rw [abs_of_nonneg h0]
        exact h1)
    have hpt_prod : ∀ x : V → UnitInterval,
        ∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e ≤
          (∏ e ∈ H.edgeFinset, W.evalEdge x e) + (H.edgeFinset.card : ℝ) * ε := by
      intro x
      refine prod_sub_prod_le H.edgeFinset (fun e => W.evalEdge x e) (fun e => evalEdgeK K hK_symm x e)
        ε hε_pos.le ?_ ?_ ?_ ?_
      · intro e _
        induction e using Sym2.ind with
        | _ u v => exact (W (x u, x v)).2.1
      · intro e _
        induction e using Sym2.ind with
        | _ u v => exact hK_ge_W (x u, x v)
      · intro e _
        induction e using Sym2.ind with
        | _ u v => exact hK_le1 (x u, x v)
      · intro e _
        induction e using Sym2.ind with
        | _ u v => exact hK_le_W_add (x u, x v)
    have hRHS_le :
        ∫ x : V → UnitInterval, (∏ e ∈ H.edgeFinset, evalEdgeK K hK_symm x e)
            ∂(Measure.pi fun _ => volume) ≤
          (∫ x : V → UnitInterval, (∏ e ∈ H.edgeFinset, W.evalEdge x e)
            ∂(Measure.pi fun _ => volume)) + (H.edgeFinset.card : ℝ) * ε := by
      have h1 := integral_mono hK_prod_int (hW_prod_int.add (integrable_const _)) hpt_prod
      simp only [Pi.add_apply] at h1
      rw [integral_add hW_prod_int (integrable_const _)] at h1
      simpa using h1
    have hε_bound : (H.edgeFinset.card : ℝ) * ε ≤ δ / 2 := by
      have h1 : ε ≤ δ / (2 * (H.edgeFinset.card + 1 : ℝ)) := min_le_right _ _
      have h2 : (H.edgeFinset.card : ℝ) * ε ≤
          (H.edgeFinset.card : ℝ) * (δ / (2 * (H.edgeFinset.card + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h3 : (H.edgeFinset.card : ℝ) * (δ / (2 * (H.edgeFinset.card + 1 : ℝ))) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact le_trans h2 h3
    linarith

end OpenProofs.SidorenkoConjecture
