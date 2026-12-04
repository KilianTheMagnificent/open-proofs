import FormalConjectures.ErdosProblems.«669»
import OpenProofs.Lib.OrchardCubic

/-!
# `Erdos669.erdos_669.variants.burr_grunbaum_sloane_atLeast`

Upstream: `Erdos669.erdos_669.variants.burr_grunbaum_sloane_atLeast` (category research solved), `FormalConjectures/ErdosProblems/669.lean` line 220.
Proof idea: The double-counting bound `OpenProofs.Lib.card_lines_mul_choose_two_le` with `k = 3`
gives `maxLinesAtLeast 3 n ≤ n^2 / 6`. The serpentine cubic construction
`OpenProofs.Lib.exists_serpentine_finset` plus `exactly_le_atLeast` gives
`n^2 / 6 - n / 2 ≤ maxLinesExactly 3 n ≤ maxLinesAtLeast 3 n`. `OpenProofs.Lib.orchard_isBigO` concludes `=O(n)`.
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

theorem erdos_669.variants.burr_grunbaum_sloane_atLeast :
    (fun n : ℕ => (maxLinesAtLeast 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  refine OpenProofs.Lib.orchard_isBigO (fun n => ?_) (fun n => ?_)
  · obtain ⟨S, hScard, -, hcnt⟩ := OpenProofs.Lib.exists_serpentine_finset n
    have hle : (EuclideanGeometry.linesWithPointsFor 3 (S : Set ℝ²)).ncard ≤ maxLinesAtLeast 3 n :=
      (le_csSup (lineCountsExactly_bddAbove 3 n) ⟨S, hScard, rfl⟩).trans
        (erdos_669.variants.exactly_le_atLeast 3 n)
    have hnat : n * n ≤ 6 * maxLinesAtLeast 3 n + 3 * n := by omega
    have hreal : ((n * n : ℕ) : ℝ) ≤ ((6 * maxLinesAtLeast 3 n + 3 * n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  · have hnat : maxLinesAtLeast 3 n ≤ n * n / 6 := by
      refine csSup_le' ?_
      rintro _ ⟨S, rfl, rfl⟩
      have hup := (OpenProofs.Lib.card_lines_mul_choose_two_le S 3
        (linesWithAtLeastPointsFor 3 (S : Set ℝ²))
        (fun L hL => by
          obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
          exact ⟨p, Finset.mem_coe.1 hp, q, Finset.mem_coe.1 hq, hpq, rfl⟩)
        (fun L hL => hL.2)).2
      have h6 : (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard * 6 ≤ S.card * S.card := by
        have hc3 : (3 : ℕ).choose 2 = 3 := by decide
        rw [hc3] at hup
        calc
          (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard * 6
              = 2 * ((linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard * 3) := by ring
          _ ≤ 2 * S.card.choose 2 := Nat.mul_le_mul_left 2 hup
          _ = S.card * (S.card - 1) := two_mul_choose_two S.card
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr h6
    have hmul : maxLinesAtLeast 3 n * 6 ≤ n * n :=
      (Nat.mul_le_mul_right 6 hnat).trans (Nat.div_mul_le_self _ _)
    have hreal : ((maxLinesAtLeast 3 n * 6 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast hmul
    push_cast at hreal
    linarith

end OpenProofs.Erdos669
