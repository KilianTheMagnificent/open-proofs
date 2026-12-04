import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Filling a real interval by a convergent series of finite choices. -/
namespace OpenProofs.Lib.IntervalChoiceSeries
open Filter Finset
open scoped Topology

lemma ic_finite_cover (M : ℕ) (f : ℕ → ℝ) (L U x : ℝ)
    (hlo : f M + L ≤ x) (hhi : x ≤ f 0 + U)
    (hgap : ∀ k, k < M → f k - f (k + 1) ≤ U - L) :
    ∃ k ≤ M, L ≤ x - f k ∧ x - f k ≤ U := by
  classical
  have hex : ∃ k, f k + L ≤ x := ⟨M, hlo⟩
  let k := Nat.find hex
  have hk : k ≤ M := Nat.find_min' hex hlo
  have hkl : f k + L ≤ x := Nat.find_spec hex
  refine ⟨k, hk, by linarith, ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0]
    linarith
  · have hprev : ¬ f (k - 1) + L ≤ x := Nat.find_min hex (by dsimp [k]; omega)
    have hg := hgap (k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hg
    linarith

lemma ic_series_from_cover (M : ℕ) (f : ℕ → ℕ → ℝ) (L U : ℕ → ℝ)
    (hL : ∀ n, 0 ≤ L n) (hU : Tendsto U atTop (𝓝 0))
    (hf : ∀ n k, k ≤ M → 0 ≤ f n k)
    (hcover : ∀ n x, L n ≤ x ∧ x ≤ U n →
      ∃ k ≤ M, L (n + 1) ≤ x - f n k ∧ x - f n k ≤ U (n + 1))
    (x : ℝ) (hx : L 0 ≤ x ∧ x ≤ U 0) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ M) ∧ HasSum (fun n => f n (d n)) x := by
  classical
  let next (n : ℕ) (r : {r : ℝ // L n ≤ r ∧ r ≤ U n}) :
      {r : ℝ // L (n + 1) ≤ r ∧ r ≤ U (n + 1)} :=
    ⟨r.val - f n (Classical.choose (hcover n r.val r.property)),
      (Classical.choose_spec (hcover n r.val r.property)).2⟩
  let state : (n : ℕ) → {r : ℝ // L n ≤ r ∧ r ≤ U n} := Nat.rec ⟨x, hx⟩ next
  let d (n : ℕ) := Classical.choose (hcover n (state n).val (state n).property)
  have hd (n : ℕ) : d n ≤ M := (Classical.choose_spec (hcover n (state n).val (state n).property)).1
  have hstep (n : ℕ) : (state (n + 1)).val = (state n).val - f n (d n) := rfl
  have hzero : (state 0).val = x := rfl
  have hsum (n : ℕ) : ∑ i ∈ range n, f i (d i) = x - (state n).val := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [sum_range_succ, ih, hstep]
      ring
  have hstate : Tendsto (fun n => (state n).val) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hL n).trans (state n).property.1)
      (fun n => (state n).property.2) hU
  refine ⟨d, hd, (hasSum_iff_tendsto_nat_of_nonneg (fun n => hf n (d n) (hd n)) x).mpr ?_⟩
  have h : Tendsto (fun n => x - (state n).val) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub hstate
  simpa only [hsum, sub_zero] using h

lemma ic_series_interval (M : ℕ) (f : ℕ → ℕ → ℝ) (L U : ℕ → ℝ)
    (hL : ∀ n, 0 ≤ L n) (hU : Tendsto U atTop (𝓝 0))
    (hf : ∀ n k, k ≤ M → 0 ≤ f n k)
    (hLstep : ∀ n, L n = f n M + L (n + 1))
    (hUstep : ∀ n, U n = f n 0 + U (n + 1))
    (hgap : ∀ n k, k < M → f n k - f n (k + 1) ≤ U (n + 1) - L (n + 1))
    (x : ℝ) (hx : L 0 ≤ x ∧ x ≤ U 0) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ M) ∧ HasSum (fun n => f n (d n)) x := by
  apply ic_series_from_cover M f L U hL hU hf _ x hx
  intro n y hy
  apply ic_finite_cover M (f n) (L (n + 1)) (U (n + 1)) y
  · simpa only [← hLstep] using hy.1
  · simpa only [← hUstep] using hy.2
  · exact hgap n

end OpenProofs.Lib.IntervalChoiceSeries
