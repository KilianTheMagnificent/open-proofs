import FormalConjectures.ErdosProblems.«1010»
import OpenProofs.Results.Erdos.P1010_erdos_1010

/-!
# `Erdos1010.erdos_1010.variants.erdos`

Upstream: `Erdos1010.erdos_1010.variants.erdos` (category research solved), `FormalConjectures/ErdosProblems/1010.lean` line 74.
Proof idea: Direct corollary of `Erdos1010.erdos_1010` taking `c = 1 / 4`: for `t = 0` the bound
`0 ≤ (G.cliqueFinset 3).card` is immediate, and for `t ≥ 1` the inequality `(t : ℝ) < (1 / 4) * n`
forces `n ≥ 5` and hence `t < n / 2`, where `Erdos1010.erdos_1010` applies directly.
-/

open SimpleGraph
open Erdos1010
open scoped Classical

namespace OpenProofs.Erdos1010

theorem erdos_1010.variants.erdos : ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, t < c * n →
    ∀ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + t →
      t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  refine ⟨1 / 4, by norm_num, fun n t ht G hcard => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · have h4t : 4 * t < n := by
      have : (4 * t : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    exact OpenProofs.Erdos1010.erdos_1010 n t (by omega) G hcard

end OpenProofs.Erdos1010
