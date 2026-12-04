import FormalConjectures.Wikipedia.SidorenkoConjecture
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# `SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon`

Upstream: `SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon` (category research solved), `FormalConjectures/Wikipedia/SidorenkoConjecture.lean` line 132.
Proof idea: Split the product probability measure on `(A ⊕ B) → [0, 1]` into `(A → [0, 1]) × (B → [0, 1])` via `measurePreserving_sumPiEquivProdPi_symm` and Fubini (`integral_prod`). Since `K_{A,B}` has `|A| * |B|` edges matching `A × B`, the inner integral over `y : B → [0, 1]` factors by `integral_fintype_prod_eq_pow` into `(∫ u, ∏ a, W(x a, u)) ^ |B|`. Applying Jensen's inequality (`(convexOn_pow |B|).map_integral_le`), swapping integrals via `integral_integral_swap`, factoring the integral over `x : A → [0, 1]` into `(∫ v, W(v, u)) ^ |A|`, and applying Jensen a second time (`(convexOn_pow |A|).map_integral_le`) together with symmetry of `W` yields `(graphonEdgeDensity W) ^ (|A| * |B|) ≤ graphonHomDensity (completeBipartiteGraph A B) W`.
-/

open Finset SimpleGraph MeasureTheory
open LimitObjects
open SidorenkoConjecture

namespace OpenProofs.SidorenkoConjecture

section CompleteBipartiteGraphonHelpers

private lemma card_edgeFinset_completeBipartite_types (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableRel (completeBipartiteGraph A B).Adj] :
    (completeBipartiteGraph A B).edgeFinset.card = Fintype.card A * Fintype.card B := by
  let H := completeBipartiteGraph A B
  have hdeg_inl : ∀ a : A, H.degree (Sum.inl a) = Fintype.card B := by
    intro a
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have heq : Finset.univ.filter (fun w => H.Adj (Sum.inl a) w) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      cases w <;> simp [H, completeBipartiteGraph]
    rw [heq]
    simp
  have hdeg_inr : ∀ b : B, H.degree (Sum.inr b) = Fintype.card A := by
    intro b
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have heq : Finset.univ.filter (fun w => H.Adj (Sum.inr b) w) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w
      cases w <;> simp [H, completeBipartiteGraph]
    rw [heq]
    simp
  have hsum : ∑ v : A ⊕ B, H.degree v = 2 * (Fintype.card A * Fintype.card B) := by
    rw [Fintype.sum_sum_type]
    simp only [hdeg_inl, hdeg_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have h := H.sum_degrees_eq_twice_card_edges
  rw [hsum] at h
  change H.edgeFinset.card = Fintype.card A * Fintype.card B
  omega

private lemma evalEdge_sym2_mk {V : Type*} (W : LimitObjects.Graphon) (z : V → UnitInterval)
    (u v : V) : W.evalEdge z s(u, v) = (W (z u, z v) : ℝ) := rfl

private lemma graphonHomIntegrand_completeBipartite {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableRel (completeBipartiteGraph A B).Adj]
    (W : LimitObjects.Graphon) (z : A ⊕ B → UnitInterval) :
    graphonHomIntegrand (completeBipartiteGraph A B) W z =
      ∏ b : B, ∏ a : A, (W (z (Sum.inl a), z (Sum.inr b)) : ℝ) := by
  change ∏ e ∈ (completeBipartiteGraph A B).edgeFinset, W.evalEdge z e = _
  rw [Finset.prod_comm]
  symm
  rw [← Fintype.prod_prod_type (f := fun p : A × B => (W (z (Sum.inl p.1), z (Sum.inr p.2)) : ℝ))]
  refine Finset.prod_bij (fun (p : A × B) _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _
    rw [mem_edgeFinset]
    change (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b)
    simp [completeBipartiteGraph]
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact nomatch h1
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      change (completeBipartiteGraph A B).Adj u v at he
      cases u with
      | inl a =>
        cases v with
        | inl a' => simp [completeBipartiteGraph] at he
        | inr b => exact ⟨(a, b), Finset.mem_univ _, rfl⟩
      | inr b =>
        cases v with
        | inl a => exact ⟨(a, b), Finset.mem_univ _, Sym2.eq_swap⟩
        | inr b' => simp [completeBipartiteGraph] at he
  · rintro ⟨a, b⟩ _
    exact (evalEdge_sym2_mk W z (Sum.inl a) (Sum.inr b)).symm

private lemma integrable_of_measurable_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]
    exact h1 x)

private lemma pow_integral_le_integral_pow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (n : ℕ) (hm : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂μ) ^ n ≤ ∫ x, (f x) ^ n ∂μ :=
  (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall h0) (integrable_of_measurable_Icc hm h0 h1)
    (integrable_of_measurable_Icc (hm.pow_const n) (fun x => pow_nonneg (h0 x) n)
      (fun x => pow_le_one₀ (h0 x) (h1 x)))

private lemma integral_le_one_of_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 := by
  calc ∫ x, f x ∂μ
      ≤ ∫ _ : α, (1 : ℝ) ∂μ :=
        integral_mono (integrable_of_measurable_Icc hm h0 h1) (integrable_const 1) h1
    _ = 1 := by simp

end CompleteBipartiteGraphonHelpers

variable {V W : Type*}

open scoped Classical in
theorem sidorenko_completeBipartiteGraph_graphon {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      graphonHomDensity (completeBipartiteGraph A B) W := by
  change (∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume)) ^
      (completeBipartiteGraph A B).edgeFinset.card ≤
    ∫ z : (A ⊕ B) → UnitInterval,
      graphonHomIntegrand (completeBipartiteGraph A B) W z ∂(Measure.pi fun _ => volume)
  rw [card_edgeFinset_completeBipartite_types A B]
  let μA : Measure (A → UnitInterval) := Measure.pi (fun _ : A => (volume : Measure UnitInterval))
  let μB : Measure (B → UnitInterval) := Measure.pi (fun _ : B => (volume : Measure UnitInterval))
  have hW_meas : Measurable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) :=
    measurable_subtype_coe.comp W.measurable
  have hW_nonneg : ∀ p : UnitInterval × UnitInterval, 0 ≤ (W p : ℝ) := fun p => (W p).2.1
  have hW_le_one : ∀ p : UnitInterval × UnitInterval, (W p : ℝ) ≤ 1 := fun p => (W p).2.2
  have hmp := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : A ⊕ B => UnitInterval) (fun _ => (volume : Measure UnitInterval))
  have hrhs_split :
      ∫ z : (A ⊕ B) → UnitInterval,
        graphonHomIntegrand (completeBipartiteGraph A B) W z ∂(Measure.pi fun _ => volume) =
      ∫ p : (A → UnitInterval) × (B → UnitInterval),
        (∏ b : B, ∏ a : A, (W (p.1 a, p.2 b) : ℝ)) ∂(μA.prod μB) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [graphonHomIntegrand_completeBipartite]
    rfl
  have hprod_meas :
      Measurable (fun p : (A → UnitInterval) × (B → UnitInterval) =>
        ∏ b : B, ∏ a : A, (W (p.1 a, p.2 b) : ℝ)) := by
    refine Finset.measurable_prod _ fun b _ => Finset.measurable_prod _ fun a _ => ?_
    exact hW_meas.comp ((measurable_pi_apply a).comp measurable_fst |>.prodMk
      ((measurable_pi_apply b).comp measurable_snd))
  have hprod_nonneg : ∀ p : (A → UnitInterval) × (B → UnitInterval),
      0 ≤ ∏ b : B, ∏ a : A, (W (p.1 a, p.2 b) : ℝ) := fun p =>
    Finset.prod_nonneg fun b _ => Finset.prod_nonneg fun a _ => hW_nonneg _
  have hprod_le_one : ∀ p : (A → UnitInterval) × (B → UnitInterval),
      ∏ b : B, ∏ a : A, (W (p.1 a, p.2 b) : ℝ) ≤ 1 := fun p =>
    Finset.prod_le_one (fun b _ => Finset.prod_nonneg fun a _ => hW_nonneg _)
      (fun b _ => Finset.prod_le_one (fun a _ => hW_nonneg _) (fun a _ => hW_le_one _))
  have hrhs_iter :
      ∫ p : (A → UnitInterval) × (B → UnitInterval),
        (∏ b : B, ∏ a : A, (W (p.1 a, p.2 b) : ℝ)) ∂(μA.prod μB) =
      ∫ x : A → UnitInterval,
        (∫ u : UnitInterval, ∏ a : A, (W (x a, u) : ℝ) ∂volume) ^ Fintype.card B ∂μA := by
    rw [MeasureTheory.integral_prod _
      (integrable_of_measurable_Icc hprod_meas hprod_nonneg hprod_le_one)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact MeasureTheory.integral_fintype_prod_eq_pow (fun u : UnitInterval =>
      ∏ a : A, (W (x a, u) : ℝ))
  let F : (A → UnitInterval) × UnitInterval → ℝ := fun p => ∏ a : A, (W (p.1 a, p.2) : ℝ)
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod _ fun a _ => ?_
    exact hW_meas.comp (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  have hF_nonneg : ∀ p, 0 ≤ F p := fun p => Finset.prod_nonneg fun a _ => hW_nonneg _
  have hF_le_one : ∀ p, F p ≤ 1 := fun p =>
    Finset.prod_le_one (fun a _ => hW_nonneg _) (fun a _ => hW_le_one _)
  let g : (A → UnitInterval) → ℝ := fun x => ∫ u : UnitInterval, F (x, u) ∂volume
  have hg_meas : Measurable g := hF_meas.stronglyMeasurable.integral_prod_right.measurable
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => integral_nonneg fun u => hF_nonneg (x, u)
  have hg_le_one : ∀ x, g x ≤ 1 := fun x =>
    integral_le_one_of_le_one (hF_meas.comp (measurable_const.prodMk measurable_id))
      (fun u => hF_nonneg (x, u)) (fun u => hF_le_one (x, u))
  have hjensenB : (∫ x : A → UnitInterval, g x ∂μA) ^ Fintype.card B ≤
      ∫ x : A → UnitInterval, (g x) ^ Fintype.card B ∂μA :=
    pow_integral_le_integral_pow (Fintype.card B) hg_meas hg_nonneg hg_le_one
  have hswap :
      ∫ x : A → UnitInterval, g x ∂μA =
        ∫ u : UnitInterval, (∫ v : UnitInterval, (W (v, u) : ℝ) ∂volume) ^ Fintype.card A ∂volume := by
    dsimp only [g]
    rw [MeasureTheory.integral_integral_swap
      (integrable_of_measurable_Icc hF_meas hF_nonneg hF_le_one)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact MeasureTheory.integral_fintype_prod_eq_pow (fun v : UnitInterval => (W (v, u) : ℝ))
  let h : UnitInterval → ℝ := fun u => ∫ v : UnitInterval, (W (v, u) : ℝ) ∂volume
  have hW_swap_meas : Measurable (fun p : UnitInterval × UnitInterval => (W (p.2, p.1) : ℝ)) :=
    hW_meas.comp measurable_swap
  have hh_meas : Measurable h := hW_swap_meas.stronglyMeasurable.integral_prod_right.measurable
  have hh_nonneg : ∀ u, 0 ≤ h u := fun u => integral_nonneg fun v => hW_nonneg (v, u)
  have hh_le_one : ∀ u, h u ≤ 1 := fun u =>
    integral_le_one_of_le_one (hW_meas.comp (measurable_id.prodMk measurable_const))
      (fun v => hW_nonneg (v, u)) (fun v => hW_le_one (v, u))
  have hjensenA : (∫ u : UnitInterval, h u ∂volume) ^ Fintype.card A ≤
      ∫ u : UnitInterval, (h u) ^ Fintype.card A ∂volume :=
    pow_integral_le_integral_pow (Fintype.card A) hh_meas hh_nonneg hh_le_one
  have hedge_eq :
      ∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume) =
        ∫ u : UnitInterval, h u ∂volume := by
    rw [MeasureTheory.integral_prod _
      (integrable_of_measurable_Icc hW_meas hW_nonneg hW_le_one)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [W.symmetric u v]
  have hedge_nonneg : 0 ≤ ∫ u : UnitInterval, h u ∂volume :=
    integral_nonneg hh_nonneg
  rw [hrhs_split, hrhs_iter, hedge_eq, pow_mul]
  calc ((∫ u : UnitInterval, h u ∂volume) ^ Fintype.card A) ^ Fintype.card B
      ≤ (∫ u : UnitInterval, (h u) ^ Fintype.card A ∂volume) ^ Fintype.card B :=
        pow_le_pow_left₀ (pow_nonneg hedge_nonneg _) hjensenA (Fintype.card B)
    _ = (∫ x : A → UnitInterval, g x ∂μA) ^ Fintype.card B := by rw [← hswap]
    _ ≤ ∫ x : A → UnitInterval, (g x) ^ Fintype.card B ∂μA := hjensenB

end OpenProofs.SidorenkoConjecture
