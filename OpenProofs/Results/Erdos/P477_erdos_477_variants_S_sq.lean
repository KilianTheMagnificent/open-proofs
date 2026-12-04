import FormalConjectures.ErdosProblems.«477»

/-!
# `Erdos477.erdos_477.variants.S_sq`

Upstream: `Erdos477.erdos_477.variants.S_sq` (category research solved), `FormalConjectures/ErdosProblems/477.lean` line 61.
Proof idea: Suppose `A ⊆ ℤ` is a unique-sum complement for the squares `{k^2 : k ∈ ℤ}`.
Then no nonzero difference `a₁ - a₂` of distinct elements `a₁, a₂ ∈ A` can be written as
a difference of two squares `x^2 - y^2`, because otherwise `a₁ + y^2 = a₂ + x^2` would yield
two distinct representations of the same integer. Since every integer congruent to `0`, `1`,
or `3` mod `4` is a difference of two squares (`4q = (q+1)^2 - (q-1)^2`,
`4q+1 = (2q+1)^2 - (2q)^2`, `4q+3 = (2q+2)^2 - (2q+1)^2`), every pair of distinct elements
of `A` must differ by `2` mod `4`. Hence `A` has at most two elements (three distinct elements
would give two differences congruent to `2` mod `4` whose sum is `0` mod `4`), so `A` is
bounded below by some `M : ℤ`. Since all squares are nonnegative, every element of
`A + {k^2}` is at least `M`, contradicting that `M - 1` has a representation.
-/

open Polynomial Set
open Erdos477

namespace OpenProofs.Erdos477

theorem erdos_477.variants.S_sq :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  intro A
  by_contra h
  have huniq : ∀ z : ℤ, ∃! p ∈ A ×ˢ Set.range ((X : ℤ[X]) ^ 2).eval, z = p.1 + p.2 := by
    intro z
    by_contra hz
    exact h ⟨z, hz⟩
  have hsq_mem : ∀ k : ℤ, k ^ 2 ∈ Set.range ((X : ℤ[X]) ^ 2).eval := by
    intro k
    exact ⟨k, by simp only [eval_pow, eval_X]⟩
  have hdiff : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → (a₁ - a₂) % 4 = 2 := by
    intro a₁ ha₁ a₂ ha₂ hne
    have hno : ∀ x y : ℤ, a₁ - a₂ ≠ x ^ 2 - y ^ 2 := by
      intro x y hxy
      have hz1 : (a₁, y ^ 2) ∈ A ×ˢ Set.range ((X : ℤ[X]) ^ 2).eval ∧
          a₁ + y ^ 2 = (a₁, y ^ 2).1 + (a₁, y ^ 2).2 :=
        ⟨⟨ha₁, hsq_mem y⟩, rfl⟩
      have hz2 : (a₂, x ^ 2) ∈ A ×ˢ Set.range ((X : ℤ[X]) ^ 2).eval ∧
          a₁ + y ^ 2 = (a₂, x ^ 2).1 + (a₂, x ^ 2).2 := by
        refine ⟨⟨ha₂, hsq_mem x⟩, ?_⟩
        dsimp only
        linarith
      have heq := (huniq (a₁ + y ^ 2)).unique hz1 hz2
      exact hne (congrArg Prod.fst heq)
    let q : ℤ := (a₁ - a₂) / 4
    let r : ℤ := (a₁ - a₂) % 4
    have hdiv : a₁ - a₂ = 4 * q + r := by
      dsimp only [q, r]
      omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      dsimp only [r]
      omega
    rcases hr with hr | hr | hr | hr
    · exfalso
      apply hno (q + 1) (q - 1)
      rw [hdiv, hr]
      ring
    · exfalso
      apply hno (2 * q + 1) (2 * q)
      rw [hdiv, hr]
      ring
    · exact hr
    · exfalso
      apply hno (2 * q + 2) (2 * q + 1)
      rw [hdiv, hr]
      ring
  have hbdd : ∃ M : ℤ, ∀ a ∈ A, M ≤ a := by
    obtain ⟨p₀, hp₀, _⟩ := huniq 0
    have ha₀ : p₀.1 ∈ A := hp₀.1.1
    by_cases h1 : ∃ a₁ ∈ A, a₁ ≠ p₀.1
    · rcases h1 with ⟨a₁, ha₁, hne₁⟩
      refine ⟨min p₀.1 a₁, ?_⟩
      intro a ha
      by_cases h_eq0 : a = p₀.1
      · rw [h_eq0]
        exact min_le_left _ _
      · by_cases h_eq1 : a = a₁
        · rw [h_eq1]
          exact min_le_right _ _
        · have hm01 := hdiff a₁ ha₁ p₀.1 ha₀ hne₁
          have hm0 := hdiff a ha p₀.1 ha₀ h_eq0
          have hm1 := hdiff a ha a₁ ha₁ h_eq1
          omega
    · refine ⟨p₀.1, ?_⟩
      intro a ha
      have ha_eq : a = p₀.1 := by
        by_contra hne
        exact h1 ⟨a, ha, hne⟩
      linarith
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨p, ⟨⟨hp1, k, hk⟩, hsum⟩, _⟩ := huniq (M - 1)
  have hp1_ge : M ≤ p.1 := hM p.1 hp1
  have hp2_nonneg : 0 ≤ p.2 := by
    simp only [eval_pow, eval_X] at hk
    rw [← hk]
    exact sq_nonneg k
  linarith

end OpenProofs.Erdos477
