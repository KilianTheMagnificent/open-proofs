import FormalConjectures.Paper.ClaudesCycles
import OpenProofs.Lib.ClaudeOdd

/-!
# `ClaudesCycles.cube_hamiltonian_arc_decomposition`

Upstream: `ClaudesCycles.cube_hamiltonian_arc_decomposition` (category research solved), `FormalConjectures/Paper/ClaudesCycles.lean` line 121.
Proof idea: use the explicit three direction rules and the return-map orbit analysis
in the referenced KnuthClaudeLean proof. The adapted construction proves bijectivity,
full support, a single orbit for each cycle, and unique coverage of each outgoing arc.
Its vertex, adjacency and Hamiltonian definitions reduce to the upstream definitions.
-/

open ClaudesCycles

namespace OpenProofs.ClaudesCycles

theorem cube_hamiltonian_arc_decomposition {m : ℕ} [NeZero m] (hm : Odd m) (hm' : 1 < m) :
    HasHamiltonianArcDecomposition m := by
  exact OpenProofs.Lib.ClaudeOdd.cube_hamiltonian_arc_decomposition hm hm'

end OpenProofs.ClaudesCycles
