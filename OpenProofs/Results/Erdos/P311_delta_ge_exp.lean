import FormalConjectures.ErdosProblems.«311»
import Mathlib.NumberTheory.Chebyshev
import OpenProofs.Lib.PrimeNumberTheorem
import OpenProofs.Results.Erdos.P311_delta_ge_inv_lcm

/-!
# `Erdos311.delta_ge_exp`

Upstream: `Erdos311.delta_ge_exp` (category textbook), `FormalConjectures/ErdosProblems/311.lean` line 70.
Proof idea: combine the elementary bound `1 / lcm(1, …, N) ≤ delta N` (`OpenProofs.Erdos311.delta_ge_inv_lcm`)
with the identity `log(lcm(1, …, N)) = ψ(N)` (`Chebyshev.psi_eq_log_lcmUpto`) and the Prime Number Theorem
upper bound `ψ(N) ≤ (1 + ε) * N` for all sufficiently large `N` (`OpenProofs.Lib.PrimeNumberTheorem.eventually_psi_le`),
which is proved via Newman's analytic Tauberian theorem (`OpenProofs.Lib.NewmanTauberian`) and Mathlib's
non-vanishing of `riemannZeta` on `Re(s) ≥ 1`.
-/

open Finset Filter Topology
open Erdos311

namespace OpenProofs.Erdos311

theorem delta_ge_exp : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Real.exp (-(1 + ε) * N) ≤ delta N := by
  intro ε hε
  have hpsi : ∀ᶠ N : ℕ in atTop, Chebyshev.psi (N : ℝ) ≤ (1 + ε) * (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (OpenProofs.Lib.PrimeNumberTheorem.eventually_psi_le hε)
  filter_upwards [hpsi] with N hN
  have hlog : Chebyshev.psi (N : ℝ) = Real.log (Nat.lcmUpto N : ℝ) :=
    Chebyshev.psi_eq_log_lcmUpto N
  have hpos : (0 : ℝ) < (Nat.lcmUpto N : ℝ) := by exact_mod_cast Nat.lcmUpto_pos N
  have hlcm_le : (Nat.lcmUpto N : ℝ) ≤ Real.exp ((1 + ε) * (N : ℝ)) := by
    rw [← Real.exp_log hpos, ← hlog]
    exact Real.exp_le_exp.mpr hN
  have hinv : Real.exp (-(1 + ε) * (N : ℝ)) ≤ 1 / (Nat.lcmUpto N : ℝ) := by
    rw [show -(1 + ε) * (N : ℝ) = -((1 + ε) * (N : ℝ)) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos hlcm_le
  exact hinv.trans (OpenProofs.Erdos311.delta_ge_inv_lcm N)

end OpenProofs.Erdos311
