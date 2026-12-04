import OpenProofs.Lib.PoissonPadding
import OpenProofs.Results.Arxiv.math_0608009_PoissonConjecture_poisson_conjecture_variants_dimension_two

/-! Extend the checked rank-two counterexample by identity canonical pairs.

Renaming preserves the bracket; mixed brackets with the additional variables vanish.
Setting the additional variables to zero intertwines the padded endomorphism with
its rank-two source, so surjectivity of the padded map would imply surjectivity
of the checked counterexample. -/

open MvPolynomial Arxiv.«math.0608009» OpenProofs.Lib OpenProofs.PoissonTwo
namespace OpenProofs.Arxiv.«math.0608009»

variable {K : Type*} [Field K] [CharZero K]

theorem poisson_conjecture.variants.dimension_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ¬ PoissonConjectureFor K n := by
  intro h
  exact ppPadNotSurjective (Fin.castLE hn) (Fin.castLE_injective hn)
    (pc2End (K := K)) pc2NotSurjective
    (h _ (ppPadIsPoisson (Fin.castLE hn) (Fin.castLE_injective hn) _ pc2IsPoisson)).2

end OpenProofs.Arxiv.«math.0608009»
