import FormalConjectures.ErdosProblems.«349»
import OpenProofs.Results.Erdos.P349_one_two_isGoodPair
import OpenProofs.Results.Erdos.P349_alpha_le_one_not_isGoodPair
import OpenProofs.Results.Erdos.P349_alpha_gt_two_not_isGoodPair
import OpenProofs.Results.Erdos.P349_int_coeff_ge_two_not_isGoodPair

/-!
# `Erdos349.integer_isGoodPair_iff`

Upstream: `Erdos349.integer_isGoodPair_iff` (category research solved), `FormalConjectures/ErdosProblems/349.lean` line 161.
Proof idea: Combines the four established integer cases: `(1, 2)` is good, `t ≥ 2` fails by
divisibility, `α ≤ 1` fails by boundedness, and `α > 2` fails by subset-sum counting.
-/

open Set Filter Real Nat Function
open Erdos349

namespace OpenProofs.Erdos349

theorem integer_isGoodPair_iff (t α : ℤ) (ht : 1 ≤ t) (hα : 1 ≤ α) :
    IsGoodPair (t : ℝ) (α : ℝ) ↔ t = 1 ∧ α = 2 := by
  constructor
  · intro hgood
    have ht1 : t = 1 := by
      by_contra hne
      exact OpenProofs.Erdos349.int_coeff_ge_two_not_isGoodPair t (by omega) α hgood
    have hα2 : α = 2 := by
      by_cases hle : α ≤ 1
      · exact False.elim (OpenProofs.Erdos349.alpha_le_one_not_isGoodPair (t : ℝ) (α : ℝ)
          (by exact_mod_cast (by omega : 0 < t))
          (by exact_mod_cast (by omega : 0 < α))
          (by exact_mod_cast hle) hgood)
      · by_cases hgt : 2 < α
        · exact False.elim (OpenProofs.Erdos349.alpha_gt_two_not_isGoodPair (t : ℝ) (α : ℝ)
            (by exact_mod_cast (by omega : 0 < t))
            (by exact_mod_cast hgt) hgood)
        · omega
    exact ⟨ht1, hα2⟩
  · rintro ⟨rfl, rfl⟩
    simpa using OpenProofs.Erdos349.one_two_isGoodPair

end OpenProofs.Erdos349
