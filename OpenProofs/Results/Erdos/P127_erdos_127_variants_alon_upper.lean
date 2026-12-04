import FormalConjectures.ErdosProblems.«127»
import OpenProofs.Lib.BipartiteExcess

/-!
# `Erdos127.erdos_127.variants.alon_upper`

Upstream: `Erdos127.erdos_127.variants.alon_upper` (category research solved), `FormalConjectures/ErdosProblems/127.lean` line 72.
Proof idea: Greedily decompose an edge count into disjoint complete graphs.
A square-root estimate bounds every bipartite cut of the residual graph.
Separate the largest clique to sharpen the excess above the Edwards baseline
to at most three times the fourth root. Apply this witness graph to every
admissible natural-number excess and then bound their supremum.
-/

open Filter Asymptotics SimpleGraph
open Erdos127

namespace OpenProofs.Erdos127

theorem erdos_127.variants.alon_upper : ∃ C : ℝ, ∀ m : ℕ, (f m : ℝ) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨3,?_⟩
  intro m
  simpa only [_root_.Erdos127.f] using
    OpenProofs.Lib.BipartiteExcess.bg_universal_excess_bound m

end OpenProofs.Erdos127
