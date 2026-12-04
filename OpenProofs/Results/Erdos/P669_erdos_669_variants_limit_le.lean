import FormalConjectures.ErdosProblems.«669»
import OpenProofs.Lib.OrchardCubic

/-!
# `Erdos669.erdos_669.variants.limit_le`

Upstream: `Erdos669.erdos_669.variants.limit_le` (category research solved), `FormalConjectures/ErdosProblems/669.lean` line 241.
Proof idea: By `OpenProofs.Lib.card_lines_mul_choose_two_le`, for all `n ≥ 1` and `k ≥ 2`,
`maxLinesAtLeast k n * k * (k - 1) ≤ n * (n - 1) ≤ n^2`, hence
`(maxLinesAtLeast k n : ℝ) / n^2 ≤ 1 / (k * (k - 1))`. Passing to the limit gives `L ≤ 1 / (k * (k - 1))`.
-/

open Filter
open scoped Topology EuclideanGeometry
open Erdos669

namespace OpenProofs.Erdos669

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · refine ⟨(2 * r + 1) * r, ?_⟩
      rw [show 2 * r + 1 - 1 = 2 * r by omega]
      ring
  exact Nat.mul_div_cancel' heven

theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  refine le_of_tendsto hL (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hk2 : 0 < k.choose 2 := Nat.choose_pos hk
  have hnat : maxLinesAtLeast k n ≤ n.choose 2 / k.choose 2 := by
    refine csSup_le' ?_
    rintro _ ⟨S, rfl, rfl⟩
    rw [Nat.le_div_iff_mul_le hk2]
    exact (OpenProofs.Lib.card_lines_mul_choose_two_le S k
      (linesWithAtLeastPointsFor k (S : Set ℝ²))
      (fun L hL => by
        obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
        exact ⟨p, Finset.mem_coe.1 hp, q, Finset.mem_coe.1 hq, hpq, rfl⟩)
      (fun L hL => hL.2)).2
  have hmul : maxLinesAtLeast k n * k.choose 2 ≤ n.choose 2 :=
    (Nat.mul_le_mul_right (k.choose 2) hnat).trans (Nat.div_mul_le_self _ _)
  have hmul2 : maxLinesAtLeast k n * (k * (k - 1)) ≤ n * n := by
    calc
      maxLinesAtLeast k n * (k * (k - 1))
          = maxLinesAtLeast k n * (2 * k.choose 2) := by rw [two_mul_choose_two]
      _ = 2 * (maxLinesAtLeast k n * k.choose 2) := by ring
      _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hmul
      _ = n * (n - 1) := two_mul_choose_two n
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hreal : (maxLinesAtLeast k n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ≤ (n : ℝ) ^ 2 := by
    have hk1 : 1 ≤ k := by omega
    have hcast : ((maxLinesAtLeast k n * (k * (k - 1)) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast hmul2
    push_cast [Nat.cast_sub hk1] at hcast
    nlinarith
  have hkpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_div_iff₀ hnpos hkpos]
  linarith

end OpenProofs.Erdos669
