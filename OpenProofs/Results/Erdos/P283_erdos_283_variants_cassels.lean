import FormalConjectures.ErdosProblems.«283»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-!
# `Erdos283.erdos_283.variants.cassels`

Upstream: `Erdos283.erdos_283.variants.cassels` (category research solved), `FormalConjectures/ErdosProblems/283.lean` line 98.
Proof idea: Use the general polynomial Egyptian-sum theorem with reciprocal sum one, retaining the distinct positive summands and their polynomial sum. The licensed general proof is documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Filter Polynomial Finset
open Erdos283

namespace OpenProofs.Erdos283

theorem erdos_283.variants.cassels :
  ∀ (p : ℚ[X]),
    (∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z) →
    0 < p.leadingCoeff →
    (¬ ∃ (d : ℤ), d ≥ 2 ∧ ∀ (n : ℤ), n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z) →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
        (∑ n ∈ S, p.eval (n : ℚ)) = (m : ℚ) := by
  intro p hi hl hn
  filter_upwards [OpenProofs.Lib.PolynomialEgyptianBridge.pe_finite_representations p 1 (by norm_num) hi hl hn] with m hm
  obtain ⟨S, hS, _, hp⟩ := hm
  exact ⟨S, hS, hp⟩

end OpenProofs.Erdos283
