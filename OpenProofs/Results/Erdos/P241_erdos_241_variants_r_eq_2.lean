import FormalConjectures.ErdosProblems.«241»
import FormalConjectures.ErdosProblems.«30»
import OpenProofs.Results.Erdos.P30_erdos_30_variants_isEquivalent_sqrt

/-!
# `Erdos241.erdos_241.variants.r_eq_2`

Upstream: `Erdos241.erdos_241.variants.r_eq_2` (category research solved), `FormalConjectures/ErdosProblems/241.lean` line 121.
Proof idea: Identify uniqueness of two-element multiset sums in `A : Finset ℕ` with the Sidon
condition `IsSidon (A : Set ℕ)`, showing `Erdos241.f N 2 = Erdos30.h N` for every `N : ℕ`.
Rewriting `N ^ (1 / 2) = Real.sqrt N` then transfers the verified asymptotic
`OpenProofs.Erdos30.erdos_30.variants.isEquivalent_sqrt` directly to `BoseChowlaConjecture 2`.
-/

open Filter Finset
open scoped Asymptotics
open Erdos241

namespace OpenProofs.Erdos241

private lemma e241_two_sums_iff (A : Finset ℕ) :
    (∀ m₁ m₂ : Multiset ℕ, m₁.card = 2 → m₂.card = 2 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂) ↔ IsSidon (A : Set ℕ) := by
  constructor
  · intro h a ha c hc b hb d hd hab
    have he : ({a, b} : Multiset ℕ) = {c, d} :=
      h {a, b} {c, d} (by simp) (by simp)
        (by simpa using And.intro ha hb) (by simpa using And.intro hc hd)
        (by simpa using hab)
    have hm : a ∈ ({c, d} : Multiset ℕ) := by rw [← he]; simp
    simp at hm
    rcases hm with h | h
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr ⟨h, by omega⟩
  · intro h m₁ m₂ h₁ h₂ hm₁ hm₂ he
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h₁
    obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.mp h₂
    have hab : a + b = c + d := by simpa using he
    rcases h a (hm₁ a (by simp)) c (hm₂ c (by simp))
      b (hm₁ b (by simp)) d (hm₂ d (by simp)) hab with h | h
    · simp [h.1, h.2]
    · rw [h.1, h.2]
      exact Multiset.pair_comm d c

private lemma e241_f_eq_sidon (N : ℕ) : Erdos241.f N 2 = Erdos30.h N := by
  classical
  dsimp only [Erdos241.f, Erdos30.h, Finset.maxSidonSubsetCard]
  apply congrArg (fun s : Finset (Finset ℕ) => s.sup Finset.card)
  ext A
  rw [@Finset.mem_filter, @Finset.mem_filter, e241_two_sums_iff]

theorem erdos_241.variants.r_eq_2 :
    BoseChowlaConjecture 2 := by
  change (fun N : ℕ => (Erdos241.f N 2 : ℝ)) ~[atTop]
    (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))
  have hfun : (fun N : ℕ => (Erdos241.f N 2 : ℝ)) = (fun N : ℕ => (Erdos30.h N : ℝ)) :=
    funext fun N => congrArg (Nat.cast : ℕ → ℝ) (e241_f_eq_sidon N)
  have hpow : (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) =
      (fun N : ℕ => (N : ℝ).sqrt) :=
    funext fun N => by rw [Real.sqrt_eq_rpow]; norm_num
  rw [hfun, hpow]
  exact OpenProofs.Erdos30.erdos_30.variants.isEquivalent_sqrt

end OpenProofs.Erdos241
