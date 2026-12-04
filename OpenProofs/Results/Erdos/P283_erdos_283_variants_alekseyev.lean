import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.SquareEgyptianData.All

/-!
# `Erdos283.erdos_283.variants.alekseyev`

Upstream: `Erdos283.erdos_283.variants.alekseyev` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 124.
Proof idea: Check one explicit finite-set witness for every integer from 8543 through 54533, requiring avoidance of 21 and 39 from 9498 onward. The four transformations from Alekseyev double the previous denominators and add a fixed disjoint set, preserving reciprocal sum one and giving square sum 4m+c in each residue class. Strong induction then extends the finite certificates to every integer above 8542. Source attribution and data hashes are in OpenProofs/Lib/SquareEgyptianData/README.md and provenance.json.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.alekseyev :
  ∀ (m : ℕ), m > 8542 →
    ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
      (∑ n ∈ S, (1 / (n : ℚ))) = 1 ∧
      (∑ n ∈ S, (n : ℤ)^2) = (m : ℤ) := by
  exact OpenProofs.Lib.SquareEgyptianCertificates.ae_main_from_certificates
    OpenProofs.Lib.SquareEgyptianData.ae_base

end OpenProofs.Erdos283
