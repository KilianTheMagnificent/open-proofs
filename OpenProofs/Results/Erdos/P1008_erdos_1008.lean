import FormalConjectures.ErdosProblems.«1008»

/-!
# `Erdos1008.erdos_1008`

Upstream: `Erdos1008.erdos_1008` (category research solved), `FormalConjectures/ErdosProblems/1008.lean` line 45.
Proof idea: Probabilistic deletion (Conlon–Fox–Sudakov), executed deterministically by averaging
over all edge colorings `ω : G.edgeSet → Fin q` for `q = ⌊2 m^(1/3)⌋ + 1`. Each copy of `C_4` in `G`
is determined by two darts `(f 0, f 1)` and `(f 2, f 3)`, so `G` has at most `(2m)^2 = 4m^2` labelled
copies of `C_4`. Taking the color-0 subgraph `H_ω` and deleting one edge from each copy of `C_4` in
`H_ω` (`killCopies`) gives a `C_4`-free subgraph of `G`. Summing `#E(H_ω) ≤ #E(killCopies H_ω) +
labelledCopyCount H_ω C_4` over all `q^m` colorings yields `m * q^(m-1) ≤ 2 * ∑ ω, #E(killCopies H_ω)`,
so some coloring achieves `#E(killCopies H_ω) ≥ m / (2q) ≥ (1/6) m^(2/3)`. For `m < 4`, `G` itself
is already `C_4`-free.
-/

open SimpleGraph
open Erdos1008

namespace OpenProofs.Erdos1008

private lemma card_edgeSet_cycleGraph_four :
    Fintype.card (cycleGraph 4).edgeSet = 4 := by
  have h1 : Fintype.card (cycleGraph 4).Dart = 2 * (cycleGraph 4).edgeFinset.card :=
    (cycleGraph 4).dart_card_eq_twice_card_edges
  have h2 : Fintype.card (cycleGraph 4).Dart = ∑ v : Fin 4, (cycleGraph 4).degree v :=
    (cycleGraph 4).dart_card_eq_sum_degrees
  have h3 : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 :=
    fun v => SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)
  have h4 : (cycleGraph 4).edgeFinset.card = 4 := by
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  rwa [SimpleGraph.edgeFinset, Set.toFinset_card] at h4

private lemma cycleGraph_four_ne_bot : cycleGraph 4 ≠ ⊥ := by
  intro h
  have hadj : (cycleGraph 4).Adj 0 1 := by simp [SimpleGraph.cycleGraph_adj]
  rw [h] at hadj
  exact hadj

private lemma card_fun_eq_zero_on {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (q : ℕ) [NeZero q] :
    Fintype.card {ω : α → Fin q // ∀ x ∈ S, ω x = 0} = q ^ (Fintype.card α - S.card) := by
  let e : {ω : α → Fin q // ∀ x ∈ S, ω x = 0} ≃ ({x : α // x ∉ S} → Fin q) :=
    { toFun := fun ω x => ω.1 x.1
      invFun := fun g => ⟨fun a => if h : a ∈ S then 0 else g ⟨a, h⟩, fun a ha => dif_pos ha⟩
      left_inv := fun ω => by
        ext a
        by_cases h : a ∈ S
        · simp [h, ω.2 a h]
        · simp [h]
      right_inv := fun g => by
        ext ⟨a, ha⟩
        simp [ha] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private def subOfColoring {V : Type*} (G : SimpleGraph V) {q : ℕ} [NeZero q]
    (ω : G.edgeSet → Fin q) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, ω ⟨s(u, v), h⟩ = 0
  symm := ⟨fun u v ⟨h, hω⟩ => ⟨h.symm, by convert hω using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.ne_of_adj h rfl⟩

private lemma subOfColoring_le {V : Type*} (G : SimpleGraph V) {q : ℕ} [NeZero q]
    (ω : G.edgeSet → Fin q) : subOfColoring G ω ≤ G :=
  fun _ _ ⟨h, _⟩ => h

private lemma edgeSet_ncard_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = Fintype.card G.edgeSet := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

private lemma labelledCopyCount_eq_card {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [inst : Fintype (Copy H G)] :
    G.labelledCopyCount H = @Fintype.card (Copy H G) inst := by
  unfold SimpleGraph.labelledCopyCount
  exact congrArg (@Fintype.card (Copy H G)) (Subsingleton.elim _ _)

private lemma edgeSet_ncard_subOfColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q : ℕ} [NeZero q] (ω : G.edgeSet → Fin q)
    [Fintype G.edgeSet] :
    (subOfColoring G ω).edgeSet.ncard = Fintype.card {e : G.edgeSet // ω e = 0} := by
  classical
  rw [edgeSet_ncard_eq_card]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨e, he⟩ =>
        ⟨⟨e, SimpleGraph.edgeSet_mono (subOfColoring_le G ω) he⟩, ?_⟩
      invFun := fun ⟨⟨e, he⟩, hω⟩ => ⟨e, ?_⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  · induction e using Sym2.inductionOn with
    | hf u v =>
      obtain ⟨_, hω⟩ := he
      exact hω
  · induction e using Sym2.inductionOn with
    | hf u v => exact ⟨he, hω⟩

private lemma labelledCopyCount_subOfColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q : ℕ} [NeZero q] (ω : G.edgeSet → Fin q)
    [Fintype (Copy (cycleGraph 4) G)] :
    (subOfColoring G ω).labelledCopyCount (cycleGraph 4) =
      Fintype.card {f : Copy (cycleGraph 4) G //
        ∀ e : (cycleGraph 4).edgeSet, ω (f.mapEdgeSet e) = 0} := by
  classical
  rw [labelledCopyCount_eq_card]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun f =>
        ⟨(Copy.ofLE _ _ (subOfColoring_le G ω)).comp f, fun ⟨e, he⟩ => ?_⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨⟨⇑f, fun {u v} hadj => ⟨f.toHom.map_rel' hadj, hf ⟨s(u, v), hadj⟩⟩⟩, f.injective'⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun ⟨f, _⟩ => by ext x; rfl }
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hadj : (subOfColoring G ω).Adj (f u) (f v) := f.toHom.map_rel' he
    obtain ⟨_, hω⟩ := hadj
    exact hω

private lemma labelledCopyCount_cycleGraph_four_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.labelledCopyCount (cycleGraph 4) ≤ 4 * G.edgeSet.ncard ^ 2 := by
  classical
  rw [labelledCopyCount_eq_card, Set.ncard_eq_toFinset_card']
  have h01 : (cycleGraph 4).Adj 0 1 := by simp [SimpleGraph.cycleGraph_adj]
  have h23 : (cycleGraph 4).Adj 2 3 := by simp [SimpleGraph.cycleGraph_adj]
  let φ : Copy (cycleGraph 4) G → G.Dart × G.Dart := fun f =>
    (⟨(f 0, f 1), f.toHom.map_rel' h01⟩, ⟨(f 2, f 3), f.toHom.map_rel' h23⟩)
  have hφ : Function.Injective φ := by
    intro f g hfg
    have h1 : (φ f).1 = (φ g).1 := congrArg Prod.fst hfg
    have h2 : (φ f).2 = (φ g).2 := congrArg Prod.snd hfg
    have hf0 : f 0 = g 0 := congrArg (fun d : G.Dart => d.fst) h1
    have hf1 : f 1 = g 1 := congrArg (fun d : G.Dart => d.snd) h1
    have hf2 : f 2 = g 2 := congrArg (fun d : G.Dart => d.fst) h2
    have hf3 : f 3 = g 3 := congrArg (fun d : G.Dart => d.snd) h2
    ext x
    fin_cases x <;> assumption
  calc
    Fintype.card (Copy (cycleGraph 4) G)
        ≤ Fintype.card (G.Dart × G.Dart) := Fintype.card_le_of_injective φ hφ
    _ = Fintype.card G.Dart * Fintype.card G.Dart := Fintype.card_prod _ _
    _ = (2 * G.edgeFinset.card) * (2 * G.edgeFinset.card) := by
        rw [G.dart_card_eq_twice_card_edges]
    _ = 4 * G.edgeSet.toFinset.card ^ 2 := by
        rw [SimpleGraph.edgeFinset]; ring

private lemma sum_card_subtype_comm {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a : α, Fintype.card {b : β // P a b} = ∑ b : β, Fintype.card {a : α // P a b} := by
  simp_rw [Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_comm

private lemma sum_edgeSet_ncard_subOfColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {q : ℕ} [NeZero q] [Fintype G.edgeSet] :
    ∑ ω : G.edgeSet → Fin q, (subOfColoring G ω).edgeSet.ncard =
      G.edgeSet.ncard * q ^ (G.edgeSet.ncard - 1) := by
  classical
  simp_rw [edgeSet_ncard_subOfColoring]
  rw [sum_card_subtype_comm (fun (ω : G.edgeSet → Fin q) (e : G.edgeSet) => ω e = 0)]
  have hterm : ∀ e : G.edgeSet,
      Fintype.card {ω : G.edgeSet → Fin q // ω e = 0} = q ^ (G.edgeSet.ncard - 1) := by
    intro e
    have heq : Fintype.card {ω : G.edgeSet → Fin q // ω e = 0} =
        Fintype.card {ω : G.edgeSet → Fin q // ∀ x ∈ ({e} : Finset G.edgeSet), ω x = 0} := by
      refine Fintype.card_congr ?_
      exact Equiv.subtypeEquivRight (fun ω => by simp)
    rw [heq, card_fun_eq_zero_on, Finset.card_singleton, edgeSet_ncard_eq_card]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, edgeSet_ncard_eq_card]

private lemma sum_labelledCopyCount_subOfColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {q : ℕ} [NeZero q] [Fintype G.edgeSet] :
    ∑ ω : G.edgeSet → Fin q, (subOfColoring G ω).labelledCopyCount (cycleGraph 4) =
      G.labelledCopyCount (cycleGraph 4) * q ^ (G.edgeSet.ncard - 4) := by
  classical
  simp_rw [labelledCopyCount_subOfColoring]
  rw [sum_card_subtype_comm
    (fun (ω : G.edgeSet → Fin q) (f : Copy (cycleGraph 4) G) =>
      ∀ e : (cycleGraph 4).edgeSet, ω (f.mapEdgeSet e) = 0)]
  have hterm : ∀ f : Copy (cycleGraph 4) G,
      Fintype.card {ω : G.edgeSet → Fin q //
        ∀ e : (cycleGraph 4).edgeSet, ω (f.mapEdgeSet e) = 0} =
        q ^ (G.edgeSet.ncard - 4) := by
    intro f
    let S : Finset G.edgeSet := Finset.univ.image f.mapEdgeSet
    have hS : S.card = 4 := by
      rw [Finset.card_image_of_injective _ f.mapEdgeSet.injective, Finset.card_univ,
        card_edgeSet_cycleGraph_four]
    have heq :
        Fintype.card {ω : G.edgeSet → Fin q //
          ∀ e : (cycleGraph 4).edgeSet, ω (f.mapEdgeSet e) = 0} =
        Fintype.card {ω : G.edgeSet → Fin q // ∀ x ∈ S, ω x = 0} := by
      refine Fintype.card_congr ?_
      exact Equiv.subtypeEquivRight fun ω =>
        ⟨fun h x hx => by
          rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
          exact h e,
         fun h e => h (f.mapEdgeSet e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    rw [heq, card_fun_eq_zero_on, hS, edgeSet_ncard_eq_card]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, labelledCopyCount_eq_card]

theorem erdos_1008 :
    ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  refine ⟨1 / 6, by norm_num, fun V _ G => ?_⟩
  classical
  set m : ℕ := G.edgeSet.ncard with hm_def
  by_cases hm4 : m < 4
  · refine ⟨G, le_rfl, ?_, ?_⟩
    · intro ⟨f⟩
      have hle := Fintype.card_le_of_injective _ f.mapEdgeSet.injective
      rw [card_edgeSet_cycleGraph_four, ← edgeSet_ncard_eq_card, ← hm_def] at hle
      omega
    · by_cases hm0 : m = 0
      · simp [hm0]
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hpow : (m : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) := by
          calc
            (m : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
            _ = (m : ℝ) := Real.rpow_one _
        linarith
  · have hm4' : 4 ≤ m := Nat.le_of_not_lt hm4
    let q : ℕ := ⌊2 * (m : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1
    have hq_pos : 0 < q := Nat.succ_pos _
    have : NeZero q := ⟨hq_pos.ne'⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hq_gt : 2 * (m : ℝ) ^ (1 / 3 : ℝ) < (q : ℝ) := by
      simpa [q] using Nat.lt_floor_add_one (2 * (m : ℝ) ^ (1 / 3 : ℝ))
    have h8m_real : (8 * m : ℝ) ≤ (q : ℝ) ^ 3 := by
      have h1 : (2 * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (q : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hq_gt.le 3
      have h2 : (2 * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 8 * (m : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hm_pos.le]
        norm_num
      linarith
    have h8m : 8 * m ≤ q ^ 3 := by exact_mod_cast h8m_real
    have hq_le : (q : ℝ) ≤ 3 * (m : ℝ) ^ (1 / 3 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hone : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
      have hfl : (⌊2 * (m : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 3 : ℝ) :=
        Nat.floor_le (by positivity)
      push_cast [q]
      linarith
    let Hfun : (G.edgeSet → Fin q) → SimpleGraph V :=
      fun ω => (subOfColoring G ω).killCopies (cycleGraph 4)
    have hpoint : ∀ ω : G.edgeSet → Fin q,
        (subOfColoring G ω).edgeSet.ncard ≤
          (Hfun ω).edgeSet.ncard + (subOfColoring G ω).labelledCopyCount (cycleGraph 4) := by
      intro ω
      have h1 := SimpleGraph.le_card_edgeFinset_killCopies_add_copyCount
        (G := subOfColoring G ω) (H := cycleGraph 4)
      have h2 := SimpleGraph.copyCount_le_labelledCopyCount
        (G := subOfColoring G ω) (H := cycleGraph 4)
      have hnc1 : (subOfColoring G ω).edgeSet.ncard = (subOfColoring G ω).edgeFinset.card :=
        Set.ncard_eq_toFinset_card' (subOfColoring G ω).edgeSet
      have hnc2 : (Hfun ω).edgeSet.ncard = (Hfun ω).edgeFinset.card :=
        Set.ncard_eq_toFinset_card' (Hfun ω).edgeSet
      rw [hnc1, hnc2]
      exact h1.trans (Nat.add_le_add_left h2 _)
    have hsum_le :
        ∑ ω : G.edgeSet → Fin q, (subOfColoring G ω).edgeSet.ncard ≤
          (∑ ω : G.edgeSet → Fin q, (Hfun ω).edgeSet.ncard) +
            ∑ ω : G.edgeSet → Fin q, (subOfColoring G ω).labelledCopyCount (cycleGraph 4) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ω _ => hpoint ω
    rw [sum_edgeSet_ncard_subOfColoring, sum_labelledCopyCount_subOfColoring, ← hm_def] at hsum_le
    have hcopies : G.labelledCopyCount (cycleGraph 4) ≤ 4 * m ^ 2 := by
      simpa [hm_def] using labelledCopyCount_cycleGraph_four_le G
    have hqpow : q ^ (m - 1) = q ^ 3 * q ^ (m - 4) := by
      rw [← pow_add]
      congr 1
      omega
    have hdouble_copies : 2 * (G.labelledCopyCount (cycleGraph 4) * q ^ (m - 4)) ≤
        m * q ^ (m - 1) := by
      calc
        2 * (G.labelledCopyCount (cycleGraph 4) * q ^ (m - 4))
            ≤ 2 * (4 * m ^ 2 * q ^ (m - 4)) := by gcongr
        _ = (8 * m) * (m * q ^ (m - 4)) := by ring
        _ ≤ q ^ 3 * (m * q ^ (m - 4)) := by gcongr
        _ = m * (q ^ 3 * q ^ (m - 4)) := by ring
        _ = m * q ^ (m - 1) := by rw [← hqpow]
    have hsum_bound : m * q ^ (m - 1) ≤ 2 * ∑ ω : G.edgeSet → Fin q, (Hfun ω).edgeSet.ncard := by
      have hmul2 : 2 * (m * q ^ (m - 1)) ≤
          2 * (∑ ω : G.edgeSet → Fin q, (Hfun ω).edgeSet.ncard) +
            2 * (G.labelledCopyCount (cycleGraph 4) * q ^ (m - 4)) := by
        linarith
      omega
    have hne : (Finset.univ : Finset (G.edgeSet → Fin q)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨fun _ => 0⟩
    obtain ⟨ω, _, hω_max⟩ :=
      Finset.exists_max_image Finset.univ (fun ω : G.edgeSet → Fin q => (Hfun ω).edgeSet.ncard) hne
    have hsum_max : ∑ ω' : G.edgeSet → Fin q, (Hfun ω').edgeSet.ncard ≤
        q ^ m * (Hfun ω).edgeSet.ncard := by
      calc
        ∑ ω' : G.edgeSet → Fin q, (Hfun ω').edgeSet.ncard
            ≤ ∑ _ω' : G.edgeSet → Fin q, (Hfun ω).edgeSet.ncard :=
              Finset.sum_le_sum fun ω' _ => hω_max ω' (Finset.mem_univ ω')
        _ = Fintype.card (G.edgeSet → Fin q) * (Hfun ω).edgeSet.ncard := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = q ^ m * (Hfun ω).edgeSet.ncard := by
              rw [Fintype.card_fun, Fintype.card_fin, ← edgeSet_ncard_eq_card, ← hm_def]
    have hqm : q ^ m = q * q ^ (m - 1) := by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
    have hnat_bound : m ≤ 2 * q * (Hfun ω).edgeSet.ncard := by
      have h1 : m * q ^ (m - 1) ≤ (2 * q * (Hfun ω).edgeSet.ncard) * q ^ (m - 1) := by
        calc
          m * q ^ (m - 1) ≤ 2 * ∑ ω' : G.edgeSet → Fin q, (Hfun ω').edgeSet.ncard := hsum_bound
          _ ≤ 2 * (q ^ m * (Hfun ω).edgeSet.ncard) := Nat.mul_le_mul_left 2 hsum_max
          _ = 2 * (q * q ^ (m - 1) * (Hfun ω).edgeSet.ncard) := by rw [hqm]
          _ = (2 * q * (Hfun ω).edgeSet.ncard) * q ^ (m - 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (pow_pos hq_pos _)
    refine ⟨Hfun ω, (SimpleGraph.killCopies_le_left).trans (subOfColoring_le G ω),
      SimpleGraph.free_killCopies cycleGraph_four_ne_bot, ?_⟩
    have hreal_bound : (m : ℝ) ≤ 2 * (q : ℝ) * ((Hfun ω).edgeSet.ncard : ℝ) := by
      exact_mod_cast hnat_bound
    have hm_split : (m : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hm_pos]
      norm_num
    have hstep : (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) ≤
        (m : ℝ) ^ (1 / 3 : ℝ) * (6 * ((Hfun ω).edgeSet.ncard : ℝ)) := by
      calc
        (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) := hm_split.symm
        _ ≤ 2 * (q : ℝ) * ((Hfun ω).edgeSet.ncard : ℝ) := hreal_bound
        _ ≤ 2 * (3 * (m : ℝ) ^ (1 / 3 : ℝ)) * ((Hfun ω).edgeSet.ncard : ℝ) := by gcongr
        _ = (m : ℝ) ^ (1 / 3 : ℝ) * (6 * ((Hfun ω).edgeSet.ncard : ℝ)) := by ring
    have hcancel : (m : ℝ) ^ (2 / 3 : ℝ) ≤ 6 * ((Hfun ω).edgeSet.ncard : ℝ) :=
      le_of_mul_le_mul_left hstep (by positivity)
    linarith

end OpenProofs.Erdos1008
