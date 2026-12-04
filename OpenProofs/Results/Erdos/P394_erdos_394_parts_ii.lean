import FormalConjectures.ErdosProblems.«394»
import OpenProofs.Lib.P394Imported.HierarchyBundle05

/-!
# `Erdos394.erdos_394.parts.ii`

Upstream: `Erdos394.erdos_394.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/394.lean` line 78.
Proof idea: Use the licensed dense-hierarchy proof: root-box moment and lattice
estimates compare adjacent consecutive-product witness sums on a geometric grid,
then a growing parameter makes their ratio tend to zero. Unfold the isolated
source definitions to the exact upstream real-cutoff statement.
-/

open Nat Filter Finset
open scoped Asymptotics Topology Nat
open Erdos394

namespace OpenProofs.Erdos394

theorem erdos_394.parts.ii :
    ∀ k ≥ 2, (fun (x : ℝ) ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
    (t (k + 1) n : ℝ)) =o[atTop]
    (fun (x : ℝ) ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
    (t k n : ℝ)) := by
  simpa only [OpenProofs.Lib.P394Imported.SecondQuestion,
    OpenProofs.Lib.P394Imported.Tsum, OpenProofs.Lib.P394Imported.t,
    OpenProofs.Lib.P394Imported.consecutiveProduct, _root_.Erdos394.t] using
    OpenProofs.Lib.P394Imported.erdos394_second_target_proved

end OpenProofs.Erdos394
