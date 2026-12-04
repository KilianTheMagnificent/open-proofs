import FormalConjectures.ErdosProblems.«501»

/-!
# `Erdos501.erdos_501.variants.hechler_CH`

Upstream: `Erdos501.erdos_501.variants.hechler_CH` (category research solved), `FormalConjectures/ErdosProblems/501.lean` line 102.
Proof idea: Assuming CH (`ℵ₁ = 𝔠`), take a well-ordering `R` of `ℝ` whose every proper initial
segment has cardinality `< 𝔠 = ℵ₁ = succ ℵ₀`, hence `≤ ℵ₀` (countable), obtained by slicing
`WellOrderingRel` on `ℝ` at the least element with a `𝔠`-sized initial segment. Define
`A x = {y : ℝ | R y x ∧ |y| ≤ |x| + 1}`. Each `A x` is bounded (`⊆ closedBall 0 (|x| + 1)`) and
countable (hence has Lebesgue outer measure `0 < 1`). Any infinite set `X ⊆ ℝ` fails to be
independent: if `X` is bounded (`|x| ≤ M`), pigeonhole on `x ↦ ⌊|x|⌋₊ ∈ range (M + 1)` yields
distinct `x, y ∈ X` with `|x| ≤ |y| + 1` and `|y| ≤ |x| + 1`, so the `R`-smaller lies in `A` of the
`R`-larger; if `X` is unbounded, taking the `R`-minimum `x₀ ∈ X` and any `y ∈ X` with `|x₀| < |y|`
gives `R x₀ y` and `|x₀| ≤ |y| + 1`, so `x₀ ∈ A y`.
-/

open Set MeasureTheory
open scoped Cardinal ENNReal
open Erdos501

namespace OpenProofs.Erdos501

private lemma e501_exists_initial_wellOrder :
    ∃ (α : Type) (r : α → α → Prop), WellFounded r ∧ (∀ x y : α, r x y ∨ x = y ∨ r y x) ∧
      #α = 𝔠 ∧ ∀ a : α, #{b : α // r b a} < 𝔠 := by
  let r : ℝ → ℝ → Prop := WellOrderingRel
  have hwf : WellFounded r := IsWellFounded.wf
  have htri : ∀ x y : ℝ, r x y ∨ x = y ∨ r y x := fun x y => trichotomous_of WellOrderingRel x y
  let S : Set ℝ := {a : ℝ | #{b : ℝ // r b a} = 𝔠}
  by_cases hS : S.Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hwf.has_min S hS
    let α : Type := {b : ℝ // r b m}
    let r' : α → α → Prop := fun x y => r x.1 y.1
    refine ⟨α, r', InvImage.wf Subtype.val hwf, fun x y => ?_, hm_mem, fun a => ?_⟩
    · rcases htri x.1 y.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    · have hle : #{b : α // r' b a} ≤ #{b : ℝ // r b a.1} :=
        Cardinal.mk_le_of_injective (f := fun b => ⟨b.1.1, b.2⟩)
          (fun _ _ hxy => Subtype.ext (Subtype.ext (congrArg (fun c : {b : ℝ // r b a.1} => c.1) hxy)))
      have hle_c : #{b : ℝ // r b a.1} ≤ 𝔠 :=
        (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_real
      have hne : #{b : ℝ // r b a.1} ≠ 𝔠 := fun heq => hm_min a.1 heq a.2
      exact hle.trans_lt (lt_of_le_of_ne hle_c hne)
  · refine ⟨ℝ, r, hwf, htri, Cardinal.mk_real, fun a => ?_⟩
    have hle_c : #{b : ℝ // r b a} ≤ 𝔠 :=
      (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_real
    have hne : #{b : ℝ // r b a} ≠ 𝔠 := fun heq => hS ⟨a, heq⟩
    exact lt_of_le_of_ne hle_c hne

theorem erdos_501.variants.hechler_CH :
    (ℵ₁ = 𝔠) →
    ∃ (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) ∧
      (∀ x, volume.toOuterMeasure (A x) < 1) ∧
      ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y) := by
  intro hCH
  obtain ⟨α, r, hwf, htri, hα, hinit⟩ := e501_exists_initial_wellOrder
  let e : ℝ ≃ α := Classical.choice (Cardinal.eq.mp (Cardinal.mk_real.trans hα.symm))
  let R : ℝ → ℝ → Prop := fun y x => r (e y) (e x)
  have hR_wf : WellFounded R := InvImage.wf e hwf
  have hR_tri : ∀ x y : ℝ, R x y ∨ x = y ∨ R y x := fun x y => by
    rcases htri (e x) (e y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (e.injective h))
    · exact Or.inr (Or.inr h)
  have hR_cnt : ∀ x : ℝ, ({y : ℝ | R y x} : Set ℝ).Countable := fun x => by
    have hlt_c : #↥({y : ℝ | R y x} : Set ℝ) < 𝔠 :=
      (Cardinal.mk_le_of_injective (f := fun y : ↥({y : ℝ | R y x} : Set ℝ) =>
        (⟨e y.1, y.2⟩ : {b : α // r b (e x)}))
        (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))).trans_lt (hinit (e x))
    have h2 := lt_of_lt_of_eq (Cardinal.lift_lt_continuum.mpr hlt_c) hCH.symm
    rw [← zero_add (1 : Ordinal), ← Cardinal.succ_aleph, Cardinal.aleph_zero, Order.lt_succ_iff]
      at h2
    have hle_nat : #↥({y : ℝ | R y x} : Set ℝ) ≤ #ℕ := by
      rw [Cardinal.mk_nat]
      exact Cardinal.lift_le.mp (h2.trans_eq Cardinal.lift_aleph0.symm)
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hle_nat
    exact Set.countable_coe_iff.mp ⟨g, g.injective⟩
  let A : ℝ → Set ℝ := fun x => {y : ℝ | R y x ∧ |y| ≤ |x| + 1}
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x
    refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := |x| + 1) |>.subset fun y hy => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hy.2
  · intro x
    rw [Measure.toOuterMeasure_apply]
    have hcnt : (A x).Countable := (hR_cnt x).mono fun _ hy => hy.1
    rw [hcnt.measure_zero volume]
    exact zero_lt_one
  · rintro ⟨X, hX_inf, hX_pair⟩
    by_cases hbdd : ∃ M : ℕ, ∀ x ∈ X, |x| ≤ (M : ℝ)
    · obtain ⟨M, hM⟩ := hbdd
      obtain ⟨F, hFX, hFcard⟩ := hX_inf.exists_subset_card_eq (M + 2)
      have hcard_lt : (Finset.range (M + 1)).card < F.card := by
        rw [Finset.card_range, hFcard]; omega
      have hmaps : ∀ x ∈ F, ⌊|x|⌋₊ ∈ Finset.range (M + 1) := fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (hM x (hFX hx))))
      obtain ⟨x, hxF, y, hyF, hxy, hfl⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      have hle_xy : |x| ≤ |y| + 1 := by
        have h1 := Nat.lt_floor_add_one |x|
        have h2 := Nat.floor_le (abs_nonneg y)
        rw [hfl] at h1
        linarith
      have hle_yx : |y| ≤ |x| + 1 := by
        have h1 := Nat.lt_floor_add_one |y|
        have h2 := Nat.floor_le (abs_nonneg x)
        rw [← hfl] at h1
        linarith
      rcases hR_tri x y with h | h | h
      · exact hX_pair (hFX hxF) (hFX hyF) hxy ⟨h, hle_xy⟩
      · exact hxy h
      · exact hX_pair (hFX hyF) (hFX hxF) hxy.symm ⟨h, hle_yx⟩
    · push Not at hbdd
      obtain ⟨x₀, hx₀, hx₀_min⟩ := hR_wf.has_min X hX_inf.nonempty
      obtain ⟨M, hM⟩ := exists_nat_ge |x₀|
      obtain ⟨y, hy, hyM⟩ := hbdd M
      have hlt : |x₀| < |y| := lt_of_le_of_lt hM hyM
      have hne : x₀ ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hRxy : R x₀ y := by
        rcases hR_tri x₀ y with h | h | h
        · exact h
        · exact absurd h hne
        · exact absurd h (hx₀_min y hy)
      exact hX_pair hx₀ hy hne ⟨hRxy, by linarith⟩

end OpenProofs.Erdos501
