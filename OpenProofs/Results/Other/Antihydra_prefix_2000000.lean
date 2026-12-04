import FormalConjectures.Other.BeaverMathOlympiad
import OpenProofs.Lib.AntihydraPrefix

/-! Kernel-verified prefix of Antihydra (`beaver_math_olympiad_problem_2_antihydra`) for all `n ≤ 2000000`. -/

namespace OpenProofs.Antihydra

theorem prefix_2000000
    (a : ℕ → ℕ) (b : ℕ → ℤ)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    (n : ℕ) (hn : n ≤ 2000000) :
    b n ≥ 0 :=
  OpenProofs.Lib.Antihydra.antihydra_prefix_2000000 a b a_ini a_rec b_ini b_rec n hn

end OpenProofs.Antihydra
