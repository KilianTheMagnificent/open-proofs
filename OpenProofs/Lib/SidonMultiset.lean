import FormalConjectures.ErdosProblems.«241»
import FormalConjectures.ErdosProblems.«30»

/-! Two-element multiset uniqueness and the Sidon extremal function. -/
namespace OpenProofs.Lib.SidonMultiset
open Filter Finset
open scoped Asymptotics

lemma sm_two_sums_iff (A : Finset ℕ) :
    (∀ m₁ m₂ : Multiset ℕ, m₁.card = 2 → m₂.card = 2 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂) ↔ IsSidon (A : Set ℕ) := by
  constructor
  · intro h a ha c hc b hb d hd hab
    have he : ({a, b} : Multiset ℕ) = {c, d} :=
      h {a, b} {c, d} (by simp) (by simp)
        (by simpa using And.intro ha hb) (by simpa using And.intro hc hd)
        (by simpa using hab)
    have hm : a ∈ ({c, d} : Multiset ℕ) := he ▸ (by simp)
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

lemma sm_f_eq_sidon (N : ℕ) : Erdos241.f N 2 = Erdos30.h N := by
  classical
  unfold Erdos241.f Erdos30.h Finset.maxSidonSubsetCard
  congr 1
  ext A
  simp only [Finset.mem_filter]
  rw [sm_two_sums_iff]

lemma sm_f_elementary_bound (N : ℕ) : Erdos241.f N 2 ≤ Nat.sqrt (2 * N) + 1 := by
  classical
  rw [sm_f_eq_sidon]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hsid⟩ := Finset.mem_filter.mp hA
  have hsub := Finset.mem_powerset.mp hsub
  apply Erdos30.erdos_30.variants.lindstrom_weak A N hsid
  intro a ha
  have haN := Finset.mem_Icc.mp (hsub ha)
  exact Finset.mem_range.mpr (by omega)

lemma sm_bose_chowla_of_sidon
    (h : (fun N => (Erdos30.h N : ℝ)) ~[atTop] fun N => (N : ℝ).sqrt) :
    Erdos241.BoseChowlaConjecture 2 := by
  unfold Erdos241.BoseChowlaConjecture
  simpa only [sm_f_eq_sidon, Real.sqrt_eq_rpow, one_div, Nat.cast_ofNat] using h

end OpenProofs.Lib.SidonMultiset
