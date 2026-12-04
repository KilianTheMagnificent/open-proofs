import FormalConjectures.Paper.DegreeSequencesTriangleFree
import OpenProofs.Results.Paper.DegreeSequencesTriangleFree_lemma4

/-!
# `SimpleGraph.theorem2`

Upstream: `SimpleGraph.theorem2` (category research solved), `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` line 287.
Proof idea: Transport `G` along `Fintype.equivFin α` to a triangle-free graph `G₀` on `Fin n`
(`n ≥ 1` by connectedness). Maintain a finite triangle-free extension `H` of `G₀` (with induced
embedding `i : G₀ ↪g H`) such that every `r : Fin n` has `H.degree (i r) ≤ n + r`, every vertex
outside `Set.range i` has degree `≥ 2n`, and every degree `d ≥ 2n` occurs at most `3` times.
Whenever some `r₀` has `H.degree (i r₀) < n + r₀`, take `a = 2 * max (2 * n) (Fintype.card β) + 1`
and attach the auxiliary bipartite graph `Lemma4Aux.J0 a (2 * a)` via a single bridge edge joining
`i r₀` to `u₀ = Sum.inl (Sum.inl 0)`. Because `u₀` has the maximum degree `5a` in `J0 a (2 * a)`,
its degree in the extension becomes `5a + 1` (multiplicity `1`), all other new vertices keep their
degrees in `[a + 2, 5a]` (strictly above all old degrees, each occurring `≤ 3` times), and degree
`4a` occurs exactly `3` times. Since `G₀.degree 0 < n`, at least one step runs; strong induction
on the deficit `∑ r, (n + r - H.degree (i r))` drives every `H.degree (i r)` to the distinct
values `n + r < 2n` (each of multiplicity `1`), yielding `degreeSequenceMultiplicity H = 3`.
Finally `ULift` transports the extension to an arbitrary target universe.
-/

open BigOperators
open scoped Finset
open SimpleGraph

namespace OpenProofs.SimpleGraph

private lemma t2_Hg_deg_inr {γ : Type*} {W : Type} [Fintype γ] [Fintype W] [DecidableEq W]
    (G : _root_.SimpleGraph γ) (v : γ) (J : _root_.SimpleGraph W) (u₀ : W)
    [DecidableRel J.Adj] [DecidableRel (Lemma4Aux.Hg G v J u₀).Adj] (w : W) :
    (Lemma4Aux.Hg G v J u₀).degree (Sum.inr w) = J.degree w + if w = u₀ then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type, add_comm, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    Finset.card_filter]
  congr 1
  · apply Finset.sum_congr rfl
    intro z _
    exact if_congr Iff.rfl rfl rfl
  · by_cases hw : w = u₀
    · subst hw
      simp [Lemma4Aux.Hg, Lemma4Aux.hadj]
    · simp [Lemma4Aux.Hg, Lemma4Aux.hadj, hw]

private lemma t2_J0_deg_le (a : ℕ) [DecidableRel (Lemma4Aux.J0 a (2 * a)).Adj]
    (w : Lemma4Aux.Wv a (2 * a)) :
    (Lemma4Aux.J0 a (2 * a)).degree w ≤ 5 * a := by
  rcases w with (i | i) | (j | j)
  · rw [Lemma4Aux.deg_X1]; omega
  · rw [Lemma4Aux.deg_X2]; have := i.2; omega
  · rw [Lemma4Aux.deg_Y1]; have := j.2; omega
  · rw [Lemma4Aux.deg_Y2]; omega

private lemma t2_card_filter_sum {γ W : Type*} [Fintype γ] [Fintype W]
    (p : γ ⊕ W → Prop) [DecidablePred p] :
    #{y : γ ⊕ W | p y} = #{x : γ | p (Sum.inl x)} + #{w : W | p (Sum.inr w)} := by
  rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

private def t2_deficit {n : ℕ} {G : _root_.SimpleGraph (Fin n)} {β : Type} [Fintype β]
    (H : _root_.SimpleGraph β) [DecidableRel H.Adj] (i : G ↪g H) : ℕ :=
  ∑ r : Fin n, (n + r.val - H.degree (i r))

private lemma t2_step {n : ℕ} {G : _root_.SimpleGraph (Fin n)}
    {β : Type} [Fintype β] (H : _root_.SimpleGraph β) [DecidableRel H.Adj] (i : G ↪g H)
    (hCF : H.CliqueFree 3)
    (hdeg : ∀ r : Fin n, H.degree (i r) ≤ n + r.val)
    (hout : ∀ x : β, x ∉ Set.range i → 2 * n ≤ H.degree x)
    (hmult : ∀ d : ℕ, 2 * n ≤ d → #{x : β | H.degree x = d} ≤ 3)
    (r₀ : Fin n) (hr₀ : H.degree (i r₀) < n + r₀.val) :
    ∃ (β' : Type) (_ : Fintype β') (H' : _root_.SimpleGraph β') (_ : DecidableRel H'.Adj)
      (i' : G ↪g H'),
      H'.CliqueFree 3 ∧
      (∀ r : Fin n, H'.degree (i' r) ≤ n + r.val) ∧
      (∀ y : β', y ∉ Set.range i' → 2 * n ≤ H'.degree y) ∧
      (∀ d : ℕ, 2 * n ≤ d → #{y : β' | H'.degree y = d} ≤ 3) ∧
      (∃ y₀ : β', #{y : β' | H'.degree y = H'.degree y₀} = 3) ∧
      t2_deficit H' i' < t2_deficit H i := by
  classical
  set M := max (2 * n) (Fintype.card β)
  set a := 2 * M + 1
  have ha0 : 0 < a := by omega
  have hab : 2 * a ≤ 2 * a := le_rfl
  have hpar : (a + 2 * a) % 2 = 1 := by omega
  let u₀ : Lemma4Aux.Wv a (2 * a) := Sum.inl (Sum.inl ⟨0, by omega⟩)
  let H' : _root_.SimpleGraph (β ⊕ Lemma4Aux.Wv a (2 * a)) :=
    Lemma4Aux.Hg H (i r₀) (Lemma4Aux.J0 a (2 * a)) u₀
  let i' : G ↪g H' :=
    { toFun := fun r => Sum.inl (i r)
      inj' := fun _ _ h => i.injective (Sum.inl_injective h)
      map_rel_iff' := fun {r s} => by
        change H.Adj (i r) (i s) ↔ G.Adj r s
        exact i.map_rel_iff }
  have hu0_deg : (Lemma4Aux.J0 a (2 * a)).degree u₀ = 5 * a := by
    dsimp only [u₀]
    rw [Lemma4Aux.deg_X1]
    change a - 0 / 2 + 2 * (2 * a) = 5 * a
    omega
  have hdeg_i' : ∀ r : Fin n,
      H'.degree (i' r) = H.degree (i r) + if r = r₀ then 1 else 0 := by
    intro r
    change H'.degree (Sum.inl (i r)) = _
    rw [Lemma4Aux.Hg_deg_inl]
    congr 1
    exact if_congr ⟨fun h => i.injective h, congrArg i⟩ rfl rfl
  refine ⟨β ⊕ Lemma4Aux.Wv a (2 * a), inferInstance, H', inferInstance, i',
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Lemma4Aux.Hg_cliqueFree H (i r₀) (Lemma4Aux.J0 a (2 * a)) u₀ hCF
      (Lemma4Aux.J0_cliqueFree a (2 * a))
  · intro r
    rw [hdeg_i' r]
    split_ifs with hr
    · subst hr; omega
    · have := hdeg r; omega
  · rintro (x | w) hnot
    · have hx_not : x ∉ Set.range i := by
        rintro ⟨r, rfl⟩
        exact hnot ⟨r, rfl⟩
      have hx_ne : x ≠ i r₀ := fun h => hx_not ⟨r₀, h.symm⟩
      rw [Lemma4Aux.Hg_deg_inl, if_neg hx_ne, add_zero]
      exact hout x hx_not
    · rw [t2_Hg_deg_inr]
      have hw := Lemma4Aux.deg_ge a (2 * a) ha0 hab w
      omega
  · intro d hd2n
    rw [t2_card_filter_sum]
    by_cases hd : d < a + 2
    · have hright0 : #{w : Lemma4Aux.Wv a (2 * a) | H'.degree (Sum.inr w) = d} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _
        rw [t2_Hg_deg_inr]
        have hw := Lemma4Aux.deg_ge a (2 * a) ha0 hab w
        omega
      have hleft_le : #{x : β | H'.degree (Sum.inl x) = d} ≤ #{x : β | H.degree x = d} := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [Lemma4Aux.Hg_deg_inl] at hx
        by_cases hxr : x = i r₀
        · rw [if_pos hxr, hxr] at hx
          have := r₀.isLt
          omega
        · rw [if_neg hxr, add_zero] at hx
          exact hx
      have hm := hmult d hd2n
      omega
    · have hleft0 : #{x : β | H'.degree (Sum.inl x) = d} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        rw [Lemma4Aux.Hg_deg_inl]
        have hxlt : H.degree x < Fintype.card β := H.degree_lt_card_verts x
        split_ifs <;> omega
      have hright_le : #{w : Lemma4Aux.Wv a (2 * a) | H'.degree (Sum.inr w) = d} ≤ 3 := by
        by_cases hdtop : d = 5 * a + 1
        · have hsub : (Finset.univ.filter fun w : Lemma4Aux.Wv a (2 * a) =>
              H'.degree (Sum.inr w) = d) ⊆ {u₀} := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            simp only [Finset.mem_singleton]
            by_contra hne
            rw [t2_Hg_deg_inr, if_neg hne, add_zero] at hw
            have hle := t2_J0_deg_le a w
            omega
          have hc := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hc
          omega
        · have hsub : (Finset.univ.filter fun w : Lemma4Aux.Wv a (2 * a) =>
              H'.degree (Sum.inr w) = d) ⊆
              (Finset.univ.filter fun w : Lemma4Aux.Wv a (2 * a) =>
                (Lemma4Aux.J0 a (2 * a)).degree w = d) := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            rw [t2_Hg_deg_inr] at hw
            by_cases hwu : w = u₀
            · rw [if_pos hwu, hwu, hu0_deg] at hw
              omega
            · rw [if_neg hwu, add_zero] at hw
              exact hw
          exact (Finset.card_le_card hsub).trans (Lemma4Aux.count_le a (2 * a) d hab hpar)
      omega
  · let w₀ : Lemma4Aux.Wv a (2 * a) := Sum.inr (Sum.inr ⟨0, by omega⟩)
    have hw0_ne : w₀ ≠ u₀ := Sum.inr_ne_inl
    have hw0_degJ : (Lemma4Aux.J0 a (2 * a)).degree w₀ = 2 * a + 2 * a := by
      dsimp only [w₀]
      rw [Lemma4Aux.deg_Y2]
      change 2 * a + (2 * a - 0 / 2) = 2 * a + 2 * a
      omega
    have hw0_degH' : H'.degree (Sum.inr w₀) = 2 * a + 2 * a := by
      rw [t2_Hg_deg_inr, if_neg hw0_ne, add_zero, hw0_degJ]
    refine ⟨Sum.inr w₀, ?_⟩
    rw [hw0_degH', t2_card_filter_sum]
    have hleft0 : #{x : β | H'.degree (Sum.inl x) = 2 * a + 2 * a} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rw [Lemma4Aux.Hg_deg_inl]
      have hxlt : H.degree x < Fintype.card β := H.degree_lt_card_verts x
      split_ifs <;> omega
    have hright_eq :
        (Finset.univ.filter fun w : Lemma4Aux.Wv a (2 * a) =>
          H'.degree (Sum.inr w) = 2 * a + 2 * a) =
        (Finset.univ.filter fun w : Lemma4Aux.Wv a (2 * a) =>
          (Lemma4Aux.J0 a (2 * a)).degree w = 2 * a + 2 * a) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [t2_Hg_deg_inr]
      by_cases hwu : w = u₀
      · rw [if_pos hwu, hwu, hu0_deg]
        constructor <;> (intro h; omega)
      · rw [if_neg hwu, add_zero]
    rw [hleft0, zero_add, hright_eq]
    exact Lemma4Aux.count_top a (2 * a) ha0 hab hpar
  · unfold t2_deficit
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · rw [hdeg_i' r]; split_ifs <;> omega
    · rw [hdeg_i' r₀, if_pos rfl]; omega

private lemma t2_go {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    ∀ (D : ℕ) (β : Type) [Fintype β] (H : _root_.SimpleGraph β) [DecidableRel H.Adj]
      (i : G ↪g H),
      H.CliqueFree 3 →
      (∀ r : Fin n, H.degree (i r) ≤ n + r.val) →
      (∀ x : β, x ∉ Set.range i → 2 * n ≤ H.degree x) →
      (∀ d : ℕ, 2 * n ≤ d → #{x : β | H.degree x = d} ≤ 3) →
      (∃ x₀ : β, #{x : β | H.degree x = H.degree x₀} = 3) →
      t2_deficit H i = D →
      ∃ (β' : Type) (_ : Fintype β') (H' : _root_.SimpleGraph β') (_ : DecidableRel H'.Adj)
        (_ : G ↪g H'), H'.CliqueFree 3 ∧ H'.degreeSequenceMultiplicity = 3 := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro β _ H _ i hCF hdeg hout hmult hthree hD
    by_cases hD0 : D = 0
    · have hdeg_eq : ∀ r : Fin n, H.degree (i r) = n + r.val := by
        intro r
        have hzero : ∑ q : Fin n, (n + q.val - H.degree (i q)) = 0 := hD.trans hD0
        have hr0 : n + r.val - H.degree (i r) = 0 :=
          (Finset.sum_eq_zero_iff.mp hzero) r (Finset.mem_univ r)
        have hrle := hdeg r
        omega
      obtain ⟨x₀, hx₀⟩ := hthree
      refine ⟨β, inferInstance, H, inferInstance, i, hCF, ?_⟩
      refine Lemma4Aux.dsm_eq_three H (fun d => ?_) x₀ hx₀
      by_cases hd : 2 * n ≤ d
      · exact hmult d hd
      · have hle1 : #{x : β | H.degree x = d} ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro x hx y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hx_mem : x ∈ Set.range i := by
            by_contra hnot
            have := hout x hnot
            omega
          have hy_mem : y ∈ Set.range i := by
            by_contra hnot
            have := hout y hnot
            omega
          obtain ⟨rx, rfl⟩ := hx_mem
          obtain ⟨ry, rfl⟩ := hy_mem
          have hrx := hdeg_eq rx
          have hry := hdeg_eq ry
          have : rx = ry := Fin.ext (by omega)
          rw [this]
        omega
    · have hex : ∃ r₀ : Fin n, H.degree (i r₀) < n + r₀.val := by
        by_contra hall
        push Not at hall
        have hz : t2_deficit H i = 0 :=
          Finset.sum_eq_zero fun r _ => by have := hall r; omega
        omega
      obtain ⟨r₀, hr₀⟩ := hex
      obtain ⟨β₁, _, H₁, _, i₁, hCF₁, hdeg₁, hout₁, hmult₁, hthree₁, hlt⟩ :=
        t2_step H i hCF hdeg hout hmult r₀ hr₀
      rw [hD] at hlt
      exact ih _ hlt β₁ H₁ i₁ hCF₁ hdeg₁ hout₁ hmult₁ hthree₁ rfl

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (d : ℕ → ℕ) (n k r : ℕ)
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem theorem2 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn: G.Connected)
    (h : G.CliqueFree 3) :
    ∃ (β : Type*) (_ : Fintype β) (H : SimpleGraph β) (_ : DecidableRel H.Adj) (i : G ↪g H),
      H.CliqueFree 3 ∧ degreeSequenceMultiplicity H = 3 := by
  classical
  let n := Fintype.card α
  have : Nonempty α := h_conn.nonempty
  have hn : 0 < n := Fintype.card_pos
  let eα : α ≃ Fin n := Fintype.equivFin α
  let G₀ : _root_.SimpleGraph (Fin n) := G.comap eα.symm
  have hG₀ : G₀.CliqueFree 3 := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    exact h _ (is3Clique_iff.mpr ⟨eα.symm x, eα.symm y, eα.symm z, hxy, hxz, hyz, rfl⟩)
  let idEmb : G₀ ↪g G₀ :=
    { toFun := id
      inj' := Function.injective_id
      map_rel_iff' := Iff.rfl }
  have hdeg₀ : ∀ r : Fin n, G₀.degree (idEmb r) ≤ n + r.val := by
    intro r
    have hlt := G₀.degree_lt_card_verts r
    rw [Fintype.card_fin] at hlt
    change G₀.degree r ≤ n + r.val
    omega
  have hout₀ : ∀ x : Fin n, x ∉ Set.range idEmb → 2 * n ≤ G₀.degree x :=
    fun x hx => absurd ⟨x, rfl⟩ hx
  have hmult₀ : ∀ d : ℕ, 2 * n ≤ d → #{x : Fin n | G₀.degree x = d} ≤ 3 := by
    intro d hd
    have h0 : #{x : Fin n | G₀.degree x = d} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      have hlt := G₀.degree_lt_card_verts x
      rw [Fintype.card_fin] at hlt
      omega
    omega
  let r₀ : Fin n := ⟨0, hn⟩
  have hr₀ : G₀.degree (idEmb r₀) < n + r₀.val := by
    have hlt := G₀.degree_lt_card_verts r₀
    rw [Fintype.card_fin] at hlt
    change G₀.degree r₀ < n + 0
    omega
  obtain ⟨β₁, _, H₁, _, i₁, hCF₁, hdeg₁, hout₁, hmult₁, hthree₁, _⟩ :=
    t2_step G₀ idEmb hG₀ hdeg₀ hout₀ hmult₀ r₀ hr₀
  obtain ⟨β₀, _, H₀, _, i₀, hCF₀, hdsm₀⟩ :=
    t2_go G₀ (t2_deficit H₁ i₁) β₁ H₁ i₁ hCF₁ hdeg₁ hout₁ hmult₁ hthree₁ rfl
  let H : _root_.SimpleGraph (ULift β₀) := H₀.comap Equiv.ulift
  let i : G ↪g H :=
    { toFun := fun x => ULift.up (i₀ (eα x))
      inj' := fun x y hxy => eα.injective (i₀.injective (congrArg ULift.down hxy))
      map_rel_iff' := fun {x y} => by
        change H₀.Adj (i₀ (eα x)) (i₀ (eα y)) ↔ G.Adj x y
        rw [i₀.map_rel_iff]
        change G.Adj (eα.symm (eα x)) (eα.symm (eα y)) ↔ G.Adj x y
        simp }
  refine ⟨ULift β₀, inferInstance, H, inferInstance, i, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    exact hCF₀ _ (is3Clique_iff.mpr ⟨x.down, y.down, z.down, hxy, hxz, hyz, rfl⟩)
  · exact (Lemma4Aux.dsm_iso (Iso.comap Equiv.ulift H₀)).symm.trans hdsm₀

end OpenProofs.SimpleGraph
