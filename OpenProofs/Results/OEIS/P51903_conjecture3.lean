import FormalConjectures.OEIS.«51903»

/-!
# `OeisA51903.conjecture3`

Upstream: `OeisA51903.conjecture3` (category research solved), `FormalConjectures/OEIS/51903.lean` line 99.
Proof idea: Take `n = 7 * 631 * 881 * 3511 ^ 2 * 201961 = 9687963167864344937`. All five base
factors `7, 631, 881, 3511, 201961` are prime, so `n` is odd and `n.primeFactorsList` is a
permutation of `[7, 631, 881, 3511, 3511, 201961]`, giving `a n = 2 > 1`. Moreover, the
multiplicative orders of `2` modulo `7, 631, 881, 3511 ^ 2, 201961` are `3, 45, 55, 1755, 55`,
respectively, and `n ≡ 2` modulo each of these orders. Hence `2 ^ n ≡ 2 ^ 2` modulo each pairwise
coprime prime-power factor of `n`, and combining them gives `2 ^ n ≡ 2 ^ 2 [MOD n]`.
-/

open OeisA51903

namespace OpenProofs.OeisA51903

private lemma o51903_foldr_max_eq {l : List ℕ} {m : ℕ}
    (hmem : m ∈ l) (hle : ∀ x ∈ l, x ≤ m) : l.foldr max 0 = m := by
  induction l with
  | nil => simp at hmem
  | cons x t ih =>
    simp only [List.foldr_cons]
    have hxm : x ≤ m := hle x (by simp)
    have htle : ∀ y ∈ t, y ≤ m := fun y hy => hle y (List.mem_cons_of_mem x hy)
    have hfold_le : t.foldr max 0 ≤ m := by
      clear hmem hle hxm ih
      induction t with
      | nil => simp
      | cons a s ihs =>
        simp only [List.foldr_cons]
        exact max_le (htle a (by simp)) (ihs (fun y hy => htle y (List.mem_cons_of_mem a hy)))
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmemt
    · exact max_eq_left hfold_le
    · rw [ih hmemt htle]
      exact max_eq_right hxm

private lemma o51903_pow_two_modeq (n d q : ℕ) (hord : Nat.ModEq q (2 ^ d) 1)
    (hmod : n % d = 2) : Nat.ModEq q (2 ^ n) (2 ^ 2) := by
  have hdiv := Nat.div_add_mod n d
  rw [hmod] at hdiv
  rw [← hdiv, pow_add, pow_mul]
  calc (2 ^ d) ^ (n / d) * 2 ^ 2 ≡ 1 ^ (n / d) * 2 ^ 2 [MOD q] :=
        (hord.pow (n / d)).mul_right _
    _ = 2 ^ 2 := by simp

private lemma o51903_modeq_mul_of_coprime {a b m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (h1 : Nat.ModEq m₁ a b) (h2 : Nat.ModEq m₂ a b) : Nat.ModEq (m₁ * m₂) a b := by
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at h1 h2 ⊢
  rw [Nat.cast_mul]
  have hcopZ : IsCoprime (m₁ : ℤ) (m₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcopZ.mul_dvd h1 h2

private lemma o51903_two_pow_1755 : Nat.ModEq (3511 ^ 2) (2 ^ 1755) 1 := by
  set M : ℕ := 3511 ^ 2
  have h1 : Nat.ModEq M (2 ^ 27) 10946518 := by decide
  have h2 : Nat.ModEq M (2 ^ 54) 8213226 := by
    have : 2 ^ 54 = (2 ^ 27) ^ 2 := by norm_num
    rw [this]
    exact (h1.pow 2).trans (by decide)
  have h3 : Nat.ModEq M (2 ^ 108) 5761947 := by
    have : 2 ^ 108 = (2 ^ 54) ^ 2 := by norm_num
    rw [this]
    exact (h2.pow 2).trans (by decide)
  have h4 : Nat.ModEq M (2 ^ 216) 2270438 := by
    have : 2 ^ 216 = (2 ^ 108) ^ 2 := by norm_num
    rw [this]
    exact (h3.pow 2).trans (by decide)
  have h5 : Nat.ModEq M (2 ^ 432) 7214790 := by
    have : 2 ^ 432 = (2 ^ 216) ^ 2 := by rw [← pow_mul]
    rw [this]
    exact (h4.pow 2).trans (by decide)
  have h6 : Nat.ModEq M (2 ^ 864) 3290724 := by
    have : 2 ^ 864 = (2 ^ 432) ^ 2 := by rw [← pow_mul]
    rw [this]
    exact (h5.pow 2).trans (by decide)
  have h7 : Nat.ModEq M (2 ^ 1728) 6384758 := by
    have : 2 ^ 1728 = (2 ^ 864) ^ 2 := by rw [← pow_mul]
    rw [this]
    exact (h6.pow 2).trans (by decide)
  have h1755 : 2 ^ 1755 = 2 ^ 1728 * 2 ^ 27 := by rw [← pow_add]
  rw [h1755]
  exact (h7.mul h1).trans (by decide)

theorem conjecture3 :
    ∃ n : ℕ, Odd n ∧ 1 < a n ∧ 2 ^ n ≡ 2 ^ (a n) [MOD n] := by
  let n : ℕ := 7 * 631 * 881 * 3511 ^ 2 * 201961
  have hp7 : Nat.Prime 7 := by norm_num
  have hp631 : Nat.Prime 631 := by norm_num
  have hp881 : Nat.Prime 881 := by norm_num
  have hp3511 : Nat.Prime 3511 := by norm_num
  have hp201961 : Nat.Prime 201961 := by norm_num
  have hperm : n.primeFactorsList.Perm [7, 631, 881, 3511, 3511, 201961] := by
    refine (Nat.primeFactorsList_unique (l := [7, 631, 881, 3511, 3511, 201961]) ?_ ?_).symm
    · dsimp only [n]; norm_num
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have han : a n = 2 := by
    change (n.primeFactorsList.map (n.primeFactorsList.count ·)).foldr max 0 = 2
    refine o51903_foldr_max_eq ?_ ?_
    · rw [List.mem_map]
      refine ⟨3511, hperm.mem_iff.mpr (by simp), ?_⟩
      rw [hperm.count_eq]
      decide
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hperm.count_eq]
      have hp' : p ∈ [7, 631, 881, 3511, 3511, 201961] := hperm.mem_iff.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨n, by dsimp only [n]; exact ⟨4843981583932172468, by norm_num⟩, by rw [han]; omega, ?_⟩
  rw [han]
  have hm7 : Nat.ModEq 7 (2 ^ n) (2 ^ 2) :=
    o51903_pow_two_modeq n 3 7 (by decide) (by decide)
  have hm631 : Nat.ModEq 631 (2 ^ n) (2 ^ 2) :=
    o51903_pow_two_modeq n 45 631 (by decide) (by decide)
  have hm881 : Nat.ModEq 881 (2 ^ n) (2 ^ 2) :=
    o51903_pow_two_modeq n 55 881 (by decide) (by decide)
  have hm3511 : Nat.ModEq (3511 ^ 2) (2 ^ n) (2 ^ 2) :=
    o51903_pow_two_modeq n 1755 (3511 ^ 2) o51903_two_pow_1755 (by decide)
  have hm201961 : Nat.ModEq 201961 (2 ^ n) (2 ^ 2) :=
    o51903_pow_two_modeq n 55 201961 (by decide) (by decide)
  have h12 := o51903_modeq_mul_of_coprime (by decide) hm7 hm631
  have h123 := o51903_modeq_mul_of_coprime (by decide) h12 hm881
  have h1234 := o51903_modeq_mul_of_coprime (by decide) h123 hm3511
  exact o51903_modeq_mul_of_coprime (by decide) h1234 hm201961

end OpenProofs.OeisA51903
