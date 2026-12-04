import FormalConjectures.ErdosProblems.«588»
import OpenProofs.Lib.OrchardCubic

/-!
# `Erdos588.erdos_588.variants.three_lower`

Upstream: `Erdos588.erdos_588.variants.three_lower` (category research solved), `FormalConjectures/ErdosProblems/588.lean` line 100.
Proof idea: The serpentine cubic (`OpenProofs.Lib.exists_serpentine_finset`) yields
`n^2 / 6 - n / 2 ≤ numLinesWithPointsMax 3 n` for all `n`, whence `OpenProofs.Lib.orchard_three_lower`
gives `(1/6 - ε) * n^2 ≤ numLinesWithPointsMax 3 n` eventually for every `ε > 0`.
-/

open EuclideanGeometry Filter Asymptotics
open scoped EuclideanGeometry
open Erdos588

namespace OpenProofs.Erdos588

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · refine ⟨(2 * r + 1) * r, ?_⟩
      rw [show 2 * r + 1 - 1 = 2 * r by omega]
      ring
  exact Nat.mul_div_cancel' heven

private lemma lines3_le_sq_div_six {n : ℕ} {S : Set ℝ²} (hcard : S.ncard = n) (hfin : S.Finite) :
    (linesWithPointsFor 3 S).ncard ≤ n * n / 6 := by
  let Sf : Finset ℝ² := hfin.toFinset
  have hSf_coe : (Sf : Set ℝ²) = S := hfin.coe_toFinset
  have hSf_card : Sf.card = n := by rw [← Set.ncard_eq_toFinset_card S hfin, hcard]
  have hup := (OpenProofs.Lib.card_lines_mul_choose_two_le Sf 3 (linesWithPointsFor 3 S)
    (fun L hL => by
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
      exact ⟨p, hfin.mem_toFinset.mpr hp, q, hfin.mem_toFinset.mpr hq, hpq, rfl⟩)
    (fun L hL => by rw [hSf_coe]; exact hL.2.ge)).2
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc3, hSf_card] at hup
  have h6 : (linesWithPointsFor 3 S).ncard * 6 ≤ n * n := by
    calc
      (linesWithPointsFor 3 S).ncard * 6
          = 2 * ((linesWithPointsFor 3 S).ncard * 3) := by ring
      _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hup
      _ = n * (n - 1) := two_mul_choose_two n
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr h6

theorem erdos_588.variants.three_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (numLinesWithPointsMax 3 n : ℝ) := by
  refine OpenProofs.Lib.orchard_three_lower (fun n => ?_)
  have hbdd : BddAbove {((linesWithPointsFor 3 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (3 + 1) S)} := by
    refine ⟨n * n / 6, ?_⟩
    rintro _ ⟨S, hcard, hfin, -, rfl⟩
    exact lines3_le_sq_div_six hcard hfin
  obtain ⟨S, hScard, hnc4, hcnt⟩ := OpenProofs.Lib.exists_serpentine_finset n
  have hle : (linesWithPointsFor 3 (S : Set ℝ²)).ncard ≤ numLinesWithPointsMax 3 n :=
    le_csSup hbdd ⟨(S : Set ℝ²), by rw [Set.ncard_coe_finset, hScard], S.finite_toSet, hnc4, rfl⟩
  have hnat : n * n ≤ 6 * numLinesWithPointsMax 3 n + 3 * n := by omega
  have hreal : ((n * n : ℕ) : ℝ) ≤ ((6 * numLinesWithPointsMax 3 n + 3 * n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

end OpenProofs.Erdos588
