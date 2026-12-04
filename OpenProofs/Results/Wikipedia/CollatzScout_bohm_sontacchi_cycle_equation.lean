import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzScout

/-! Böhm–Sontacchi (1978) exact cycle equation for positive periodic points of `collatzStep`. -/

namespace OpenProofs.CollatzScout

theorem bohm_sontacchi_cycle_equation (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : CollatzConjecture.collatzStep^[p] n = n) :
    ∃ (o e : ℕ) (a : ℕ → ℕ),
      o + e = p ∧ 0 < o ∧ 3 ^ o < 2 ^ e ∧
      (∀ j, j < o → a j ≤ e) ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ < o → a j₁ < a j₂) ∧
      (2 ^ e - 3 ^ o) * n = ∑ j ∈ Finset.range o, 3 ^ (o - 1 - j) * 2 ^ (a j) :=
  OpenProofs.Lib.CollatzScout.cs_bohm_sontacchi_cycle_equation n p hn hp hcyc

end OpenProofs.CollatzScout
