import FormalConjectures.ErdosProblems.«501»

/-!
# `Erdos501.erdos_501.variants.erdosHajnal_finite`

Upstream: `Erdos501.erdos_501.variants.erdosHajnal_finite` (category research solved), `FormalConjectures/ErdosProblems/501.lean` line 88.
Proof idea: Forward bounded slicing + backward outer-measure selection (via `Nat.rec`). Given `n`
and any `L : ℝ`, the interval `I = (L, L + n + 1)` has Lebesgue measure `n + 1 > n` and is the
monotone union of `F m = {x ∈ I | A x ⊆ [-m, m]}`; by continuity from below
(`Monotone.measure_iUnion`, valid for arbitrary non-measurable sets), some `m` gives
`volume (F m) > n`. Iterating `Nat.rec` forward builds strictly increasing `R_0 < R_1 < ...` and
slices `S_k ⊆ (R_{k-1}, R_k)` of outer measure `> n` with `A x ⊆ [-R_k, R_k]` for all `x ∈ S_k`,
so `y ∉ A x` whenever `x ∈ S_i, y ∈ S_j, i < j`. Iterating `Nat.rec` backward picks
`x_t ∈ S_{n - t} \ ⋃_{s < t} A (x_s)` for `0 ≤ t < n` (nonempty since
`volume (⋃_{s < t} A (x_s)) ≤ t ≤ n < volume (S_{n - t})`). Then `{x_0, ..., x_{n-1}}` has size `n`
(strictly decreasing) and is pairwise independent.
-/

open Set MeasureTheory
open scoped Cardinal ENNReal
open Erdos501

namespace OpenProofs.Erdos501

private lemma e501_exists_slice (A : ℝ → Set ℝ) (hbdd : ∀ x, Bornology.IsBounded (A x))
    (n : ℕ) (L : ℝ) :
    ∃ (R : ℝ) (S : Set ℝ),
      L < R ∧ S ⊆ Set.Ioo L R ∧ (n : ℝ≥0∞) < volume S ∧ ∀ x ∈ S, A x ⊆ Set.Icc (-R) R := by
  let I : Set ℝ := Set.Ioo L (L + ((n : ℝ) + 1))
  have hI_vol : volume I = (n : ℝ≥0∞) + 1 := by
    dsimp only [I]
    rw [Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hI_gt : (n : ℝ≥0∞) < volume I := by
    rw [hI_vol]
    exact ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero
  let F : ℕ → Set ℝ := fun m => {x ∈ I | A x ⊆ Set.Icc (-(m : ℝ)) (m : ℝ)}
  have hF_mono : Monotone F := by
    intro m₁ m₂ hm x ⟨hxI, hxsub⟩
    refine ⟨hxI, fun y hy => ?_⟩
    have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
    rcases hxsub hy with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hF_union : (⋃ m : ℕ, F m) = I := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
      exact hm.1
    · intro hxI
      obtain ⟨r, hr⟩ := (hbdd x).subset_closedBall (0 : ℝ)
      obtain ⟨m, hm⟩ := exists_nat_ge r
      refine Set.mem_iUnion.mpr ⟨m, hxI, fun y hy => ?_⟩
      have hdist : dist y (0 : ℝ) ≤ r := Metric.mem_closedBall.mp (hr hy)
      rw [Real.dist_eq, sub_zero] at hdist
      exact abs_le.mp (hdist.trans hm)
  rw [← hF_union, hF_mono.measure_iUnion, lt_iSup_iff] at hI_gt
  obtain ⟨m, hm⟩ := hI_gt
  let R : ℝ := max (m : ℝ) (L + ((n : ℝ) + 1))
  have hLR : L < R :=
    (show L < L + ((n : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) n]).trans_le (le_max_right _ _)
  have hsubI : F m ⊆ Set.Ioo L R := fun x hx =>
    ⟨hx.1.1, hx.1.2.trans_le (le_max_right _ _)⟩
  have hsubA : ∀ x ∈ F m, A x ⊆ Set.Icc (-R) R := fun x hx y hy => by
    have hmR : (m : ℝ) ≤ R := le_max_left _ _
    rcases hx.2 hy with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  exact ⟨R, F m, hLR, hsubI, hm, hsubA⟩

theorem erdos_501.variants.erdosHajnal_finite :
    ∀ (n : ℕ) (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) →
      (∀ x, volume.toOuterMeasure (A x) < 1) →
      ∃ X : Finset ℝ, n ≤ X.card ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y) := by
  classical
  intro n A hbdd hvol
  let slice : ℕ → ℝ × Set ℝ :=
    Nat.rec ((0 : ℝ), (∅ : Set ℝ)) fun _ p =>
      let h := e501_exists_slice A hbdd n p.1
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let R : ℕ → ℝ := fun k => (slice k).1
  let S : ℕ → Set ℝ := fun k => (slice k).2
  have hslice : ∀ k : ℕ,
      R k < R (k + 1) ∧ S (k + 1) ⊆ Set.Ioo (R k) (R (k + 1)) ∧
        (n : ℝ≥0∞) < volume (S (k + 1)) ∧ ∀ x ∈ S (k + 1), A x ⊆ Set.Icc (-R (k + 1)) (R (k + 1)) :=
    fun k => Classical.choose_spec (Classical.choose_spec (e501_exists_slice A hbdd n (slice k).1))
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ fun k => (hslice k).1
  have hpick_exists : ∀ (t : ℕ) (_ht : t < n) (f : ℕ → ℝ),
      ∃ y : ℝ, y ∈ S (n - t) ∧ ∀ s < t, y ∉ A (f s) := by
    intro t ht f
    by_contra hall
    push Not at hall
    have hcov : S (n - t) ⊆ ⋃ s ∈ Finset.range t, A (f s) := by
      intro y hy
      obtain ⟨s, hst, hys⟩ := hall y hy
      exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr hst, hys⟩
    have hle : volume (S (n - t)) ≤ (n : ℝ≥0∞) := by
      calc volume (S (n - t))
          ≤ volume (⋃ s ∈ Finset.range t, A (f s)) := measure_mono hcov
        _ ≤ ∑ s ∈ Finset.range t, volume (A (f s)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _s ∈ Finset.range t, (1 : ℝ≥0∞) := Finset.sum_le_sum fun s _ => by
            have h := (hvol (f s)).le
            rw [Measure.toOuterMeasure_apply] at h
            exact h
        _ = (t : ℝ≥0∞) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ (n : ℝ≥0∞) := Nat.cast_le.mpr ht.le
    have hgt : (n : ℝ≥0∞) < volume (S (n - t)) := by
      rw [show n - t = (n - t - 1) + 1 by omega]
      exact (hslice (n - t - 1)).2.2.1
    exact not_lt_of_ge hle hgt
  let seq : ℕ → ℕ → ℝ :=
    Nat.rec (fun _ => (0 : ℝ)) fun t f =>
      if ht : t < n then
        let y := Classical.choose (hpick_exists t ht f)
        fun i => if i = t then y else f i
      else f
  have hseq_succ : ∀ k i : ℕ, seq (k + 1) i =
      if hk : k < n then
        if i = k then Classical.choose (hpick_exists k hk (seq k)) else seq k i
      else seq k i := fun k i => by
    have h : seq (k + 1) = if hk : k < n then
        fun j => if j = k then Classical.choose (hpick_exists k hk (seq k)) else seq k j
      else seq k := rfl
    rw [h]
    by_cases hk : k < n
    · rw [dif_pos hk, dif_pos hk]
    · rw [dif_neg hk, dif_neg hk]
  have hseq_stable : ∀ m t : ℕ, t < m → seq m t = seq (t + 1) t := by
    intro m t htm
    induction m, htm using Nat.le_induction with
    | base => rfl
    | succ k htk ih =>
      have hne : t ≠ k := by omega
      rw [hseq_succ k t]
      by_cases hk : k < n
      · rw [dif_pos hk, if_neg hne]; exact ih
      · rw [dif_neg hk]; exact ih
  let xof : ℕ → ℝ := fun t => seq (t + 1) t
  have hx_spec : ∀ t (ht : t < n), xof t ∈ S (n - t) ∧ ∀ s < t, xof t ∉ A (xof s) := by
    intro t ht
    have hspec := Classical.choose_spec (hpick_exists t ht (seq t))
    have heq : xof t = Classical.choose (hpick_exists t ht (seq t)) := by
      dsimp only [xof]
      rw [hseq_succ t t, dif_pos ht, if_pos rfl]
    rw [heq]
    refine ⟨hspec.1, fun s hst => ?_⟩
    have hs : seq t s = xof s := hseq_stable t s hst
    rw [← hs]
    exact hspec.2 s hst
  have hx_anti : ∀ s t : ℕ, s < t → t < n → xof t < xof s ∧ xof s ∉ A (xof t) := by
    intro s t hst htn
    have ht_mem : xof t ∈ S ((n - t - 1) + 1) := by
      rw [show (n - t - 1) + 1 = n - t by omega]; exact (hx_spec t htn).1
    have hs_mem : xof s ∈ S ((n - s - 1) + 1) := by
      rw [show (n - s - 1) + 1 = n - s by omega]; exact (hx_spec s (hst.trans htn)).1
    have ht_lt : xof t < R ((n - t - 1) + 1) := ((hslice (n - t - 1)).2.1 ht_mem).2
    have hs_gt : R (n - s - 1) < xof s := ((hslice (n - s - 1)).2.1 hs_mem).1
    have hRle : R ((n - t - 1) + 1) ≤ R (n - s - 1) :=
      hR_mono.monotone (show (n - t - 1) + 1 ≤ n - s - 1 by omega)
    refine ⟨lt_of_lt_of_le ht_lt (hRle.trans hs_gt.le), fun hmem => ?_⟩
    have hbd := ((hslice (n - t - 1)).2.2.2 (xof t) ht_mem hmem).2
    linarith
  let X : Finset ℝ := (Finset.range n).image xof
  refine ⟨X, ?_, ?_⟩
  · have hcard : X.card = n := by
      dsimp only [X]
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro s hs t ht heq
      have hsn : s < n := Finset.mem_range.mp hs
      have htn : t < n := Finset.mem_range.mp ht
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · exact absurd heq (ne_of_gt (hx_anti s t hlt htn).1)
      · rfl
      · exact absurd heq (ne_of_lt (hx_anti t s hgt hsn).1)
    omega
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨t, ht, rfl⟩
    have hsn : s < n := Finset.mem_range.mp hs
    have htn : t < n := Finset.mem_range.mp ht
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact (hx_anti s t hlt htn).2
    · exact absurd rfl hxy
    · exact (hx_spec s hsn).2 t hgt

end OpenProofs.Erdos501
