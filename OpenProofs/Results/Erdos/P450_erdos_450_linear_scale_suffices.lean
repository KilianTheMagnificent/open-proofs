import FormalConjectures.ErdosProblems.«450»
import OpenProofs.Lib.P450Imported.TuranBundle

/-!
# `Erdos450.erdos_450.linear_scale_suffices`

Upstream: `Erdos450.erdos_450.linear_scale_suffices` (category research solved), `FormalConjectures/ErdosProblems/450.lean` line 73.
Proof idea: Use the MIT-licensed Turán prime-square-period sieve bundle
`OpenProofs.Lib.P450Imported.TuranBundle`, which constructs an explicit linear scale
`turanLinearAnswer ε n` with uniform density at most `ε` across every interval `(x, x + y)`
for sufficiently large `n`, and unfold its isolated definitions to the exact upstream statement.
-/

open Erdos450

namespace OpenProofs.Erdos450

theorem erdos_450.linear_scale_suffices :
    ∃ Y : ℝ → ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, (Y ε n : ℝ) ≤ C * n) ∧ IsSufficientScale Y := by
  refine ⟨OpenProofs.Lib.P450Imported.turanLinearAnswer, ?_, ?_⟩
  · intro ε _
    refine ⟨(OpenProofs.Lib.P450Imported.primeSquarePeriod
      (OpenProofs.Lib.P450Imported.turanPrimeSet ε) + 2 : ℕ), ?_⟩
    intro n
    simp [OpenProofs.Lib.P450Imported.turanLinearAnswer, Nat.cast_mul, mul_comm]
  · intro ε hε
    obtain ⟨N, hN⟩ := OpenProofs.Lib.P450Imported.turanLinearAnswer_isSufficientScale ε hε
    refine ⟨N, fun n hn y hy x => ?_⟩
    have hcount :
        _root_.Erdos450.localCount n x y = OpenProofs.Lib.P450Imported.localCount n x y := by
      unfold _root_.Erdos450.localCount OpenProofs.Lib.P450Imported.localCount
        OpenProofs.Lib.P450Imported.badIntegers
      congr 1
    simpa only [hcount] using hN n hn y hy x

end OpenProofs.Erdos450
