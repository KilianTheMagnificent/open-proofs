import FormalConjectures.Wikipedia.SidorenkoConjecture
import OpenProofs.Results.Wikipedia.SidorenkoConjecture_sidorenko_tree_graphon
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# `SidorenkoConjecture.sidorenko_even_cycle_graphon`

Upstream: `SidorenkoConjecture.sidorenko_even_cycle_graphon` (category research solved), `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` line 119.
Proof idea: For `k = 1`, `cycleGraph 2` is the single edge `K_2`, so both sides equal `graphonEdgeDensity W`. For `k ≥ 2`, `cycleGraph (2 * k)` has `2 * k` edges and decomposes into two edge-disjoint `k`-edge paths between vertices `0` and `k`. Splitting the product probability measure on `Fin (2 * k) → [0, 1]` into endpoints `(x 0, x k)` and the two independent `(k - 1)`-tuples of internal vertices (reversing the second) expresses `graphonHomDensity (cycleGraph (2 * k)) W` as `∫ e, (∫ y, P(e, y))^2`, where `∫ e, ∫ y, P(e, y) = graphonHomDensity (pathGraph (k + 1)) W`. Applying Cauchy–Schwarz (`(convexOn_pow 2).map_integral_le`) gives `t(C_{2k}, W) ≥ t(P_{k+1}, W)^2`, and applying `sidorenko_tree_graphon` to the tree `pathGraph (k + 1)` yields `t(P_{k+1}, W) ≥ p(W)^k`, hence `t(C_{2k}, W) ≥ p(W)^(2 * k)`.
-/

open Finset SimpleGraph MeasureTheory
open LimitObjects
open SidorenkoConjecture

namespace OpenProofs.SidorenkoConjecture

section EvenCycleGraphonHelpers

open scoped Classical

private lemma integrable_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]
    exact h1 x)

private lemma card_edgeFinset_pathGraph (k : ℕ) :
    (pathGraph (k + 1)).edgeFinset.card = k := by
  have hbij : (pathGraph (k + 1)).edgeFinset.card = (Finset.univ : Finset (Fin k)).card := by
    symm
    refine Finset.card_bij (fun (i : Fin k) _ => s(i.castSucc, i.succ)) ?_ ?_ ?_
    · intro i _
      rw [mem_edgeFinset]
      change (pathGraph (k + 1)).Adj i.castSucc i.succ
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    · intro i₁ _ i₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
        omega
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        change (pathGraph (k + 1)).Adj u v at he
        rw [SimpleGraph.pathGraph_adj] at he
        rcases he with h1 | h1
        · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
          congr 1; exact Fin.ext (by simp [h1])
        · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]
          congr 1; exact Fin.ext (by simp [h1])
  simpa using hbij

private lemma pathGraph_isTree (k : ℕ) : (pathGraph (k + 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected k, ?_⟩
  have h1 : Nat.card (pathGraph (k + 1)).edgeSet = (pathGraph (k + 1)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  rw [h1, card_edgeFinset_pathGraph, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_edgeFinset_cycleGraph_even_ge2 (k : ℕ) (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).edgeFinset.card = 2 * k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * k = m + 3 := ⟨2 * k - 3, by omega⟩
  rw [hm]
  let C := cycleGraph (m + 3)
  have hdeg : ∀ v : Fin (m + 3), C.degree v = 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have hset : C.neighborFinset v = {v - 1, v + 1} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      have hns : w ∈ C.neighborSet v ↔ w ∈ ({v - 1, v + 1} : Set (Fin (m + 3))) := by
        rw [show C = cycleGraph ((m + 1) + 2) from rfl, SimpleGraph.cycleGraph_neighborSet]
      simpa [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] using hns
    rw [hset, Finset.card_pair]
    intro heq
    have h2 : (2 : Fin (m + 3)) = 0 := by
      have hsub : (v + 1) - (v - 1) = 0 := sub_eq_zero.mpr heq.symm
      have h1 : (v + 1) - (v - 1) = (1 : Fin (m + 3)) + 1 := by
        rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
      have h11 : ((1 : Fin (m + 3)) + 1) = (2 : Fin (m + 3)) := rfl
      rw [← h11, ← h1]
      exact hsub
    have hval := congrArg Fin.val h2
    have h2val : (2 : Fin (m + 3)).val = 2 := by
      change 2 % (m + 3) = 2
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2val] at hval
    simp at hval
  have hsum := C.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change C.edgeFinset.card = m + 3
  omega

private def pathEquiv (k : ℕ) (hk : 2 ≤ k) : Fin 2 ⊕ Fin (k - 1) ≃ Fin (k + 1) where
  toFun
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨k, by omega⟩
    | Sum.inr i => ⟨i.val + 1, by omega⟩
  invFun j :=
    if h0 : j.val = 0 then Sum.inl ⟨0, by omega⟩
    else if hk' : j.val = k then Sum.inl ⟨1, by omega⟩
    else Sum.inr ⟨j.val - 1, by omega⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
    · interval_cases i <;> simp [show k ≠ 0 by omega]
    · simp [show i + 1 ≠ k by omega]
  right_inv j := by
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases hk' : j.val = k
      · have hk0 : k ≠ 0 := by omega
        simp only [hk', hk0, ↓reduceDIte]
        exact Fin.ext hk'.symm
      · simp only [h0, hk', ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

private def cycleEquiv (k : ℕ) (hk : 2 ≤ k) :
    Fin 2 ⊕ (Fin (k - 1) ⊕ Fin (k - 1)) ≃ Fin (2 * k) where
  toFun
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨k, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨i.val + 1, by omega⟩
    | Sum.inr (Sum.inr i) => ⟨2 * k - 1 - i.val, by omega⟩
  invFun j :=
    if h0 : j.val = 0 then Sum.inl ⟨0, by omega⟩
    else if hk' : j.val = k then Sum.inl ⟨1, by omega⟩
    else if hlt : j.val < k then Sum.inr (Sum.inl ⟨j.val - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨2 * k - 1 - j.val, by omega⟩)
  left_inv x := by
    rcases x with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩)
    · interval_cases i <;> simp [show k ≠ 0 by omega]
    · simp [show i + 1 ≠ k by omega, show i + 1 < k by omega]
    · have h1 : 2 * k - 1 - i ≠ 0 := by omega
      have h2 : 2 * k - 1 - i ≠ k := by omega
      have h3 : ¬ (2 * k - 1 - i < k) := by omega
      simp [h1, h2, h3]
      omega
  right_inv j := by
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases hk' : j.val = k
      · have hk0 : k ≠ 0 := by omega
        simp only [hk', hk0, ↓reduceDIte]
        exact Fin.ext hk'.symm
      · by_cases hlt : j.val < k
        · simp only [h0, hk', hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [h0, hk', hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)

private def pathWeight (k : ℕ) (hk : 2 ≤ k) (W : LimitObjects.Graphon)
    (e : Fin 2 → UnitInterval) (y : Fin (k - 1) → UnitInterval) : ℝ :=
  let assign : Fin (k + 1) → UnitInterval :=
    fun j =>
      if h0 : j.val = 0 then e 0
      else if hk' : j.val = k then e 1
      else y ⟨j.val - 1, by omega⟩
  ∏ i : Fin k, (W (assign i.castSucc, assign i.succ) : ℝ)

private lemma graphonHomIntegrand_pathGraph (k : ℕ) (hk : 2 ≤ k) (W : LimitObjects.Graphon)
    (e : Fin 2 → UnitInterval) (y : Fin (k - 1) → UnitInterval) :
    ∏ edge ∈ (pathGraph (k + 1)).edgeFinset,
      W.evalEdge ((MeasurableEquiv.piCongrLeft (fun _ => UnitInterval) (pathEquiv k hk))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitInterval)).symm (e, y))) edge =
    pathWeight k hk W e y := by
  let z : Fin (k + 1) → UnitInterval :=
    (MeasurableEquiv.piCongrLeft (fun _ => UnitInterval) (pathEquiv k hk))
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitInterval)).symm (e, y))
  have hz_eq : ∀ j : Fin (k + 1), z j =
      if h0 : j.val = 0 then e 0
      else if hk' : j.val = k then e 1
      else y ⟨j.val - 1, by omega⟩ := by
    intro j
    dsimp only [z]
    rw [MeasurableEquiv.coe_piCongrLeft]
    conv_lhs => rw [← (pathEquiv k hk).apply_symm_apply j]
    rw [Equiv.piCongrLeft_apply_apply]
    simp only [MeasurableEquiv.coe_sumPiEquivProdPi_symm, pathEquiv, Equiv.coe_fn_symm_mk]
    by_cases h0 : j.val = 0
    · simp [h0, Equiv.sumPiEquivProdPi]
    · by_cases hk' : j.val = k
      · simp [hk', show k ≠ 0 by omega, Equiv.sumPiEquivProdPi]
      · simp [h0, hk', Equiv.sumPiEquivProdPi]
  unfold pathWeight
  symm
  refine Finset.prod_bij (fun (i : Fin k) _ => s(i.castSucc, i.succ)) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_edgeFinset]
    change (pathGraph (k + 1)).Adj i.castSucc i.succ
    rw [SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  · intro i₁ _ i₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
      omega
  · intro edge hedge
    rw [mem_edgeFinset] at hedge
    induction edge using Sym2.ind with
    | _ u v =>
      change (pathGraph (k + 1)).Adj u v at hedge
      rw [SimpleGraph.pathGraph_adj] at hedge
      rcases hedge with h1 | h1
      · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1; exact Fin.ext (by simp [h1])
      · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [Sym2.eq_swap]
        congr 1; exact Fin.ext (by simp [h1])
  · intro i _
    change (W (_, _) : ℝ) = (W (z i.castSucc, z i.succ) : ℝ)
    rw [hz_eq i.castSucc, hz_eq i.succ]

private lemma graphonHomIntegrand_cycleGraph (k : ℕ) (hk : 2 ≤ k) (W : LimitObjects.Graphon)
    (e : Fin 2 → UnitInterval) (y z : Fin (k - 1) → UnitInterval) :
    ∏ edge ∈ (cycleGraph (2 * k)).edgeFinset,
      W.evalEdge ((MeasurableEquiv.piCongrLeft (fun _ => UnitInterval) (cycleEquiv k hk))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitInterval)).symm
          (e, (MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitInterval)).symm (y, z)))) edge =
    pathWeight k hk W e y * pathWeight k hk W e z := by
  let x : Fin (2 * k) → UnitInterval :=
    (MeasurableEquiv.piCongrLeft (fun _ => UnitInterval) (cycleEquiv k hk))
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitInterval)).symm
        (e, (MeasurableEquiv.sumPiEquivProdPi (fun _ => UnitInterval)).symm (y, z)))
  have hx_eq : ∀ j : Fin (2 * k), x j =
      if h0 : j.val = 0 then e 0
      else if hk' : j.val = k then e 1
      else if hlt : j.val < k then y ⟨j.val - 1, by omega⟩
      else z ⟨2 * k - 1 - j.val, by omega⟩ := by
    intro j
    dsimp only [x]
    rw [MeasurableEquiv.coe_piCongrLeft]
    conv_lhs => rw [← (cycleEquiv k hk).apply_symm_apply j]
    rw [Equiv.piCongrLeft_apply_apply]
    simp only [MeasurableEquiv.coe_sumPiEquivProdPi_symm, cycleEquiv, Equiv.coe_fn_symm_mk]
    by_cases h0 : j.val = 0
    · simp [h0, Equiv.sumPiEquivProdPi]
    · by_cases hk' : j.val = k
      · simp [hk', show k ≠ 0 by omega, Equiv.sumPiEquivProdPi]
      · by_cases hlt : j.val < k
        · simp [h0, hk', hlt, Equiv.sumPiEquivProdPi]
        · simp [h0, hk', hlt, Equiv.sumPiEquivProdPi]
  let topE : Fin k → Sym2 (Fin (2 * k)) := fun i => s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  let botE : Fin k → Sym2 (Fin (2 * k)) := fun i =>
    s(⟨(2 * k - i.val) % (2 * k), Nat.mod_lt _ (by omega)⟩, ⟨2 * k - 1 - i.val, by omega⟩)
  have hmap :
      ∏ edge ∈ (cycleGraph (2 * k)).edgeFinset, W.evalEdge x edge =
        ∏ s : Fin k ⊕ Fin k, W.evalEdge x (Sum.elim topE botE s) := by
    symm
    refine Finset.prod_bij (fun (s : Fin k ⊕ Fin k) _ => Sum.elim topE botE s) ?_ ?_ ?_ ?_
    · intro s _
      rw [mem_edgeFinset]
      cases s with
      | inl i =>
        change (cycleGraph (2 * k)).Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        rw [SimpleGraph.cycleGraph_adj']
        right
        rw [Fin.val_sub]
        dsimp only
        have : (2 * k - i.val + (i.val + 1)) = 2 * k + 1 := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      | inr i =>
        change (cycleGraph (2 * k)).Adj
          ⟨(2 * k - i.val) % (2 * k), _⟩ ⟨2 * k - 1 - i.val, _⟩
        rw [SimpleGraph.cycleGraph_adj']
        left
        rw [Fin.val_sub]
        dsimp only
        by_cases hi0 : i.val = 0
        · simp only [hi0, Nat.sub_zero, Nat.mod_self]
          have : 2 * k - (2 * k - 1) + 0 = 1 := by omega
          rw [this]
          exact Nat.mod_eq_of_lt (by omega)
        · have hmod : (2 * k - i.val) % (2 * k) = 2 * k - i.val := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have : 2 * k - (2 * k - 1 - i.val) + (2 * k - i.val) = 2 * k + 1 := by omega
          rw [this, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
    · intro s₁ _ s₂ _ heq
      cases s₁ with
      | inl i₁ =>
        cases s₂ with
        | inl i₂ =>
          dsimp [Sum.elim, topE] at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h1))
          · have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            dsimp at hv1 hv2
            omega
        | inr i₂ =>
          exfalso
          dsimp [Sum.elim, topE, botE] at heq
          rw [Sym2.eq_iff] at heq
          by_cases hi2 : i₂.val = 0
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hi2] at hv1 hv2
              omega
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hi2] at hv1 hv2
          · have hmod : (2 * k - i₂.val) % (2 * k) = 2 * k - i₂.val := Nat.mod_eq_of_lt (by omega)
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hmod] at hv1 hv2
              omega
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hmod] at hv1 hv2
              omega
      | inr i₁ =>
        cases s₂ with
        | inl i₂ =>
          exfalso
          dsimp [Sum.elim, topE, botE] at heq
          rw [Sym2.eq_iff] at heq
          by_cases hi1 : i₁.val = 0
          · rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hi1] at hv1 hv2
              omega
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hi1] at hv1 hv2
          · have hmod : (2 * k - i₁.val) % (2 * k) = 2 * k - i₁.val := Nat.mod_eq_of_lt (by omega)
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hmod] at hv1 hv2
              omega
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              simp [hmod] at hv1 hv2
              omega
        | inr i₂ =>
          dsimp [Sum.elim, botE] at heq
          rw [Sym2.eq_iff] at heq
          have hpair : ∀ (a b : Fin k),
              ((2 * k - a.val) % (2 * k) = 2 * k - 1 - b.val ∧
                2 * k - 1 - a.val = (2 * k - b.val) % (2 * k)) → False := by
            intro a b ⟨h1, h2⟩
            by_cases ha : a.val = 0
            · simp [ha] at h1 h2; omega
            · by_cases hb : b.val = 0
              · simp [hb] at h1 h2; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h1
                rw [Nat.mod_eq_of_lt (by omega)] at h2
                omega
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv2 := congrArg Fin.val h2
            dsimp at hv2
            exact congrArg Sum.inr (Fin.ext (by omega))
          · exact absurd ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩ (hpair i₁ i₂)
    · intro edge hedge
      rw [mem_edgeFinset] at hedge
      induction edge using Sym2.ind with
      | _ u v =>
        change (cycleGraph (2 * k)).Adj u v at hedge
        rw [SimpleGraph.cycleGraph_adj'] at hedge
        have hstep : ∀ a b : Fin (2 * k), (b - a).val = 1 →
            ∃ s : Fin k ⊕ Fin k, Sum.elim topE botE s = s(a, b) := by
          intro a b hba
          rw [Fin.val_sub] at hba
          have hcases : (a.val + 1 = b.val) ∨ (a.val = 2 * k - 1 ∧ b.val = 0) := by
            have ha := a.isLt
            have hb := b.isLt
            by_cases hlt : 2 * k - a.val + b.val < 2 * k
            · rw [Nat.mod_eq_of_lt hlt] at hba
              omega
            · have hmod : (2 * k - a.val + b.val) % (2 * k) = 2 * k - a.val + b.val - 2 * k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at hba
              omega
          rcases hcases with h1 | ⟨ha, hb⟩
          · by_cases hak : a.val < k
            · refine ⟨Sum.inl ⟨a.val, hak⟩, ?_⟩
              dsimp [Sum.elim, topE]
              congr 1 <;> exact Fin.ext (by simp [h1])
            · refine ⟨Sum.inr ⟨2 * k - 1 - a.val, by omega⟩, ?_⟩
              dsimp [Sum.elim, botE]
              rw [Sym2.eq_swap]
              have hmod : (2 * k - (2 * k - 1 - a.val)) % (2 * k) = a.val + 1 := by
                have hsub : 2 * k - (2 * k - 1 - a.val) = a.val + 1 := by omega
                rw [hsub]
                exact Nat.mod_eq_of_lt (by omega)
              congr 1
              · exact Fin.ext (by dsimp; omega)
              · exact Fin.ext (by dsimp; omega)
          · refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
            dsimp [Sum.elim, botE]
            rw [Sym2.eq_swap]
            congr 1 <;> exact Fin.ext (by simp [ha, hb])
        rcases hedge with h1 | h1
        · obtain ⟨s, hs⟩ := hstep v u h1
          exact ⟨s, Finset.mem_univ _, hs.trans Sym2.eq_swap⟩
        · obtain ⟨s, hs⟩ := hstep u v h1
          exact ⟨s, Finset.mem_univ _, hs⟩
    · intro _ _
      rfl
  rw [hmap, Fintype.prod_sum_type]
  congr 1
  · unfold pathWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [Sum.elim, topE]
    change (W (x ⟨i.val, _⟩, x ⟨i.val + 1, _⟩) : ℝ) = _
    rw [hx_eq ⟨i.val, _⟩, hx_eq ⟨i.val + 1, _⟩]
    dsimp only
    have hi1 : i.val < k := i.isLt
    have hi2 : i.val ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    by_cases hi0 : i.val = 0
    · simp [hi0, show ¬(1 = k) by omega, show 1 < k by omega]
    · by_cases hik : i.val + 1 = k
      · simp [hi0, hi1, hi2, hik, hk0]
      · simp [hi0, hi1, hi2, hik, show i.val + 1 < k by omega]
  · unfold pathWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [Sum.elim, botE]
    change (W (x ⟨(2 * k - i.val) % (2 * k), _⟩, x ⟨2 * k - 1 - i.val, _⟩) : ℝ) = _
    rw [hx_eq ⟨(2 * k - i.val) % (2 * k), _⟩, hx_eq ⟨2 * k - 1 - i.val, _⟩]
    dsimp only
    by_cases hi0 : i.val = 0
    · simp only [hi0, Nat.sub_zero, Nat.mod_self, ↓reduceDIte,
        show 2 * k - 1 ≠ 0 by omega, show 2 * k - 1 ≠ k by omega,
        show ¬(2 * k - 1 < k) by omega, show (1 : ℕ) ≠ k by omega, zero_add]
      have hidx : (⟨2 * k - 1 - (2 * k - 1), by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp
    · have hmod : (2 * k - i.val) % (2 * k) = 2 * k - i.val := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, show 2 * k - i.val ≠ 0 by omega, show 2 * k - i.val ≠ k by omega,
        show ¬(2 * k - i.val < k) by omega, show 2 * k - 1 - i.val ≠ 0 by omega,
        show ¬(2 * k - 1 - i.val < k) by omega, ↓reduceDIte]
      by_cases hik : i.val + 1 = k
      · have heqk : 2 * k - 1 - i.val = k := by omega
        have hidx : (⟨2 * k - 1 - (2 * k - i.val), by omega⟩ : Fin (k - 1)) =
            ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [heqk, hi0, show i.val ≠ k by omega, hik, hidx]
      · have hnek : 2 * k - 1 - i.val ≠ k := by omega
        have hidx1 : (⟨2 * k - 1 - (2 * k - i.val), by omega⟩ : Fin (k - 1)) =
            ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨2 * k - 1 - (2 * k - 1 - i.val), by omega⟩ : Fin (k - 1)) =
            ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [hnek, hi0, show i.val ≠ k by omega, hik, hidx1, hidx2]

end EvenCycleGraphonHelpers

variable {V W : Type*}

theorem sidorenko_even_cycle_graphon (k : ℕ) (hk : 1 ≤ k)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      graphonHomDensity (cycleGraph (2 * k)) W := by
  classical
  change (∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume)) ^
      (cycleGraph (2 * k)).edgeFinset.card ≤
    ∫ x : Fin (2 * k) → UnitInterval,
      (∏ edge ∈ (cycleGraph (2 * k)).edgeFinset, W.evalEdge x edge)
      ∂(Measure.pi fun _ => volume)
  by_cases hk1 : k = 1
  · subst hk1
    have hE : (cycleGraph 2).edgeFinset = {s((0 : Fin 2), (1 : Fin 2))} := by
      ext e
      rw [mem_edgeFinset, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        change (cycleGraph 2).Adj u v ↔ s(u, v) = s(0, 1)
        rw [SimpleGraph.cycleGraph_two_eq_top, top_adj, Sym2.eq_iff]
        fin_cases u <;> fin_cases v <;> decide
    have hcard : (cycleGraph 2).edgeFinset.card = 1 := by rw [hE, Finset.card_singleton]
    rw [mul_one, hcard, pow_one, hE]
    simp only [Finset.prod_singleton]
    let e2 : Unit ⊕ Unit ≃ Fin 2 :=
      { toFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
        invFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
        left_inv := fun s => by rcases s with ⟨⟩ | ⟨⟩ <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    let eU := MeasurableEquiv.piUnique (fun _ : Unit => UnitInterval)
    let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => UnitInterval)
    let eCong := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => UnitInterval) e2
    let eAll : UnitInterval × UnitInterval ≃ᵐ (Fin 2 → UnitInterval) :=
      (eU.symm.prodCongr eU.symm).trans (eSum.symm.trans eCong)
    have hmp1 := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin 2 => (volume : Measure UnitInterval)) e2
    have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Unit ⊕ Unit => UnitInterval) (fun _ => (volume : Measure UnitInterval))
    have hmpU := MeasureTheory.measurePreserving_piUnique
      (X := fun _ : Unit => UnitInterval) (fun _ => (volume : Measure UnitInterval))
    have hmp : MeasurePreserving eAll (volume.prod volume) (Measure.pi fun _ : Fin 2 => volume) :=
      (hmp1.comp hmp2).comp (hmpU.symm.prod hmpU.symm)
    rw [← hmp.integral_comp']
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
    rfl
  · have hk2 : 2 ≤ k := by omega
    have hE_cyc : (cycleGraph (2 * k)).edgeFinset.card = 2 * k :=
      card_edgeFinset_cycleGraph_even_ge2 k hk2
    rw [hE_cyc]
    have htree_ineq :=
      OpenProofs.SidorenkoConjecture.sidorenko_tree_graphon (pathGraph (k + 1))
        (pathGraph_isTree k) W
    change (∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume)) ^
        (pathGraph (k + 1)).edgeFinset.card ≤
      ∫ x : Fin (k + 1) → UnitInterval,
        (∏ edge ∈ (pathGraph (k + 1)).edgeFinset, W.evalEdge x edge)
        ∂(Measure.pi fun _ => volume) at htree_ineq
    rw [card_edgeFinset_pathGraph] at htree_ineq
    let μ2 : Measure (Fin 2 → UnitInterval) :=
      Measure.pi (fun _ : Fin 2 => (volume : Measure UnitInterval))
    let μI : Measure (Fin (k - 1) → UnitInterval) :=
      Measure.pi (fun _ : Fin (k - 1) => (volume : Measure UnitInterval))
    have hW_meas : Measurable (fun q : UnitInterval × UnitInterval => (W q : ℝ)) :=
      measurable_subtype_coe.comp W.measurable
    have hPW_meas : Measurable (fun p : (Fin 2 → UnitInterval) × (Fin (k - 1) → UnitInterval) =>
        pathWeight k hk2 W p.1 p.2) := by
      unfold pathWeight
      refine Finset.measurable_prod _ fun i _ => ?_
      have hcoord : ∀ j : Fin (k + 1),
          Measurable (fun p : (Fin 2 → UnitInterval) × (Fin (k - 1) → UnitInterval) =>
            if h0 : j.val = 0 then p.1 0
            else if hk' : j.val = k then p.1 1
            else p.2 ⟨j.val - 1, by omega⟩) := by
        intro j
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceDIte]
          exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
        · by_cases hk' : j.val = k
          · have hk0 : k ≠ 0 := by omega
            simp only [hk', hk0, ↓reduceDIte]
            exact (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
          · simp only [h0, hk', ↓reduceDIte]
            exact (measurable_pi_apply (⟨j.val - 1, by omega⟩ : Fin (k - 1))).comp measurable_snd
      exact hW_meas.comp ((hcoord i.castSucc).prodMk (hcoord i.succ))
    have hPW_nonneg : ∀ e y, 0 ≤ pathWeight k hk2 W e y := fun e y =>
      Finset.prod_nonneg fun _ _ => (W _).2.1
    have hPW_le1 : ∀ e y, pathWeight k hk2 W e y ≤ 1 := fun e y =>
      Finset.prod_le_one (fun _ _ => (W _).2.1) (fun _ _ => (W _).2.2)
    let g : (Fin 2 → UnitInterval) → ℝ :=
      fun e => ∫ y : Fin (k - 1) → UnitInterval, pathWeight k hk2 W e y ∂μI
    have hpath_eq :
        ∫ x : Fin (k + 1) → UnitInterval,
            (∏ edge ∈ (pathGraph (k + 1)).edgeFinset, W.evalEdge x edge)
            ∂(Measure.pi fun _ => volume) =
          ∫ e : Fin 2 → UnitInterval, g e ∂μ2 := by
      let ePath : (Fin 2 → UnitInterval) × (Fin (k - 1) → UnitInterval) ≃ᵐ
          (Fin (k + 1) → UnitInterval) :=
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (k - 1) => UnitInterval)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => UnitInterval) (pathEquiv k hk2))
      have hmp1 := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (k + 1) => (volume : Measure UnitInterval)) (pathEquiv k hk2)
      have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (X := fun _ : Fin 2 ⊕ Fin (k - 1) => UnitInterval) (fun _ => (volume : Measure UnitInterval))
      have hmp : MeasurePreserving ePath (μ2.prod μI) (Measure.pi fun _ => volume) := hmp1.comp hmp2
      rw [← hmp.integral_comp']
      have hcongr :
          ∫ p : (Fin 2 → UnitInterval) × (Fin (k - 1) → UnitInterval),
              (∏ edge ∈ (pathGraph (k + 1)).edgeFinset, W.evalEdge (ePath p) edge)
              ∂(μ2.prod μI) =
            ∫ p : (Fin 2 → UnitInterval) × (Fin (k - 1) → UnitInterval),
              pathWeight k hk2 W p.1 p.2 ∂(μ2.prod μI) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p =>
          graphonHomIntegrand_pathGraph k hk2 W p.1 p.2)
      rw [hcongr]
      exact MeasureTheory.integral_prod _ (integrable_Icc hPW_meas
        (fun p => hPW_nonneg p.1 p.2) (fun p => hPW_le1 p.1 p.2))
    have hcyc_eq :
        ∫ x : Fin (2 * k) → UnitInterval,
            (∏ edge ∈ (cycleGraph (2 * k)).edgeFinset, W.evalEdge x edge)
            ∂(Measure.pi fun _ => volume) =
          ∫ e : Fin 2 → UnitInterval, (g e) ^ 2 ∂μ2 := by
      let eCyc : (Fin 2 → UnitInterval) ×
            ((Fin (k - 1) → UnitInterval) × (Fin (k - 1) → UnitInterval)) ≃ᵐ
          (Fin (2 * k) → UnitInterval) :=
        ((MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.sumPiEquivProdPi
            (fun _ : Fin (k - 1) ⊕ Fin (k - 1) => UnitInterval)).symm).trans
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin 2 ⊕ (Fin (k - 1) ⊕ Fin (k - 1)) => UnitInterval)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * k) => UnitInterval) (cycleEquiv k hk2)))
      have hmp1 := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (2 * k) => (volume : Measure UnitInterval)) (cycleEquiv k hk2)
      have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (X := fun _ : Fin 2 ⊕ (Fin (k - 1) ⊕ Fin (k - 1)) => UnitInterval)
        (fun _ => (volume : Measure UnitInterval))
      have hmp_inner :
          MeasurePreserving
            (MeasurableEquiv.sumPiEquivProdPi
              (fun _ : Fin (k - 1) ⊕ Fin (k - 1) => UnitInterval)).symm
            (μI.prod μI)
            (Measure.pi fun _ : Fin (k - 1) ⊕ Fin (k - 1) => (volume : Measure UnitInterval)) :=
        MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
          (X := fun _ : Fin (k - 1) ⊕ Fin (k - 1) => UnitInterval)
          (fun _ => (volume : Measure UnitInterval))
      have : IsProbabilityMeasure μ2 := Measure.pi.instIsProbabilityMeasure _
      have : IsProbabilityMeasure μI := Measure.pi.instIsProbabilityMeasure _
      have : IsProbabilityMeasure
          (Measure.pi fun _ : Fin (k - 1) ⊕ Fin (k - 1) => (volume : Measure UnitInterval)) :=
        Measure.pi.instIsProbabilityMeasure _
      have : SFinite (μI.prod μI) := inferInstance
      have hmp3 := (MeasurePreserving.id μ2).prod hmp_inner
      have hmp : MeasurePreserving eCyc (μ2.prod (μI.prod μI)) (Measure.pi fun _ => volume) :=
        (hmp1.comp hmp2).comp hmp3
      rw [← hmp.integral_comp']
      have hcongr :
          ∫ p : (Fin 2 → UnitInterval) × ((Fin (k - 1) → UnitInterval) × (Fin (k - 1) → UnitInterval)),
              (∏ edge ∈ (cycleGraph (2 * k)).edgeFinset, W.evalEdge (eCyc p) edge)
              ∂(μ2.prod (μI.prod μI)) =
            ∫ p : (Fin 2 → UnitInterval) × ((Fin (k - 1) → UnitInterval) × (Fin (k - 1) → UnitInterval)),
              pathWeight k hk2 W p.1 p.2.1 * pathWeight k hk2 W p.1 p.2.2
              ∂(μ2.prod (μI.prod μI)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p =>
          graphonHomIntegrand_cycleGraph k hk2 W p.1 p.2.1 p.2.2)
      rw [hcongr]
      have hprod_meas :
          Measurable (fun p : (Fin 2 → UnitInterval) × ((Fin (k - 1) → UnitInterval) × (Fin (k - 1) → UnitInterval)) =>
            pathWeight k hk2 W p.1 p.2.1 * pathWeight k hk2 W p.1 p.2.2) :=
        (hPW_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          (hPW_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      rw [MeasureTheory.integral_prod _ (integrable_Icc hprod_meas
        (fun p => mul_nonneg (hPW_nonneg p.1 p.2.1) (hPW_nonneg p.1 p.2.2))
        (fun p => mul_le_one₀ (hPW_le1 p.1 p.2.1) (hPW_nonneg p.1 p.2.2) (hPW_le1 p.1 p.2.2)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
      dsimp only
      rw [MeasureTheory.integral_prod_mul, sq]
    have hg_meas : Measurable g :=
      (hPW_meas.stronglyMeasurable : StronglyMeasurable (Function.uncurry (pathWeight k hk2 W))).integral_prod_right.measurable
    have hg_nonneg : ∀ e, 0 ≤ g e := fun e => integral_nonneg fun y => hPW_nonneg e y
    have hg_le1 : ∀ e, g e ≤ 1 := fun e => by
      calc g e
          ≤ ∫ _ : Fin (k - 1) → UnitInterval, (1 : ℝ) ∂μI :=
            integral_mono (integrable_Icc (hPW_meas.comp (measurable_const.prodMk measurable_id))
              (fun y => hPW_nonneg e y) (fun y => hPW_le1 e y))
              (integrable_const 1) (fun y => hPW_le1 e y)
        _ = 1 := by simp
    have hcs : (∫ e : Fin 2 → UnitInterval, g e ∂μ2) ^ 2 ≤
        ∫ e : Fin 2 → UnitInterval, (g e) ^ 2 ∂μ2 :=
      (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall hg_nonneg)
        (integrable_Icc hg_meas hg_nonneg hg_le1)
        (integrable_Icc (hg_meas.pow_const 2) (fun e => sq_nonneg (g e))
          (fun e => pow_le_one₀ (hg_nonneg e) (hg_le1 e)))
    have hp_nonneg : 0 ≤ ∫ q : UnitInterval × UnitInterval, (W q : ℝ) ∂(volume.prod volume) :=
      integral_nonneg fun q => (W q).2.1
    rw [hcyc_eq, mul_comm 2 k, pow_mul]
    rw [hpath_eq] at htree_ineq
    exact le_trans (pow_le_pow_left₀ (pow_nonneg hp_nonneg k) htree_ineq 2) hcs

end OpenProofs.SidorenkoConjecture
