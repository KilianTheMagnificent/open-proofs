import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283.variants.graham_alpha`

Upstream: `Erdos283.erdos_283.variants.graham_alpha` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 81.
Proof idea: Apply the rational-alpha polynomial Egyptian-sum theorem and take the image of its strictly increasing denominator sequence. Injectivity preserves both sums. The licensed general proof is documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.graham_alpha :
  ∀ (p : ℚ[X]) (α : ℚ),
    (∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z) →
    0 < p.leadingCoeff →
    (¬ ∃ (d : ℤ), d ≥ 2 ∧ ∀ (n : ℤ), n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z) →
    α > 0 →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
        (∑ n ∈ S, (1 / (n : ℚ))) = α ∧
        (∑ n ∈ S, p.eval (n : ℚ)) = (m : ℚ) := by
  intro p α hi hl hn hα
  exact OpenProofs.Lib.PolynomialEgyptianBridge.pe_finite_representations p α hα hi hl hn

end OpenProofs.Erdos283
