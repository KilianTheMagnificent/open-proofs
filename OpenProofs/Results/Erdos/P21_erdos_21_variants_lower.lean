import FormalConjectures.ErdosProblems.«21»
import OpenProofs.Lib.ErdosLovaszFamilies

/-!
# `Erdos21.erdos_21.variants.lower`

Upstream: `Erdos21.erdos_21.variants.lower` (category research solved), `FormalConjectures/ErdosProblems/21.lean` line 90.
Proof idea: Greedily remove edges meeting a vertex of degree at least four,
three or two according to the remaining family size. An integer potential
bounds the resulting transversal. A smaller family would have a transversal
of size at most n-1, contradicting the avoidance property. All n-subsets of
a (2n-1)-set supply a family for every positive n, so the infimum is attained.
-/

open Filter
open Erdos21

namespace OpenProofs.Erdos21

theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  exact OpenProofs.Lib.ErdosLovaszFamilies.elf_lower n

end OpenProofs.Erdos21
