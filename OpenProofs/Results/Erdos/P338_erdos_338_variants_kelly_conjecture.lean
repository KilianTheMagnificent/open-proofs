import FormalConjectures.ErdosProblems.«338»

/-!
# `Erdos338.erdos_338.variants.kelly_conjecture`

Upstream: `Erdos338.erdos_338.variants.kelly_conjecture` (category research solved), `FormalConjectures/ErdosProblems/338.lean` line 176.
Proof idea: Following Hennecart [He05], let `D` be the set of natural numbers whose base-3 expansion
uses only digits `0` and `1`, and define `A = {2a + 1 | a ∈ D} ∪ {4a | a ∈ D}`. Since every natural
number can be written both as `a + b` and as `a + 2b` with `a, b ∈ D` (digit-by-digit in base 3),
every natural number is a sum of at most two elements of `A`, so `HasOrder A 2`. On the other hand,
for every `j`, `2 * 3 ^ j ≡ 2 (mod 4)` cannot be written as a sum of at most 3 distinct elements of
`A`: modulo 4 this forces two odd summands `2a + 1, 2b + 1` and at most one even summand `4c`,
giving `a + b + 2c + 1 = 3 ^ j`, which forces `a = b` by induction on `j` (modulo 3 there is no
carry and the last ternary digits of `a` and `b` must agree), contradicting distinctness.
-/

open Filter
open Erdos338

namespace OpenProofs.Erdos338

private inductive KellyTernary01 : ℕ → Prop
  | zero : KellyTernary01 0
  | step {n r : ℕ} (hn : KellyTernary01 n) (hr : r ≤ 1) : KellyTernary01 (3 * n + r)

private lemma kellyTernary01_mod_three_le_one {n : ℕ} (h : KellyTernary01 n) : n % 3 ≤ 1 := by
  cases h with
  | zero => omega
  | step _ hr => omega

private lemma kellyTernary01_div_three {n : ℕ} (h : KellyTernary01 n) :
    KellyTernary01 (n / 3) := by
  cases h with
  | zero => exact .zero
  | @step m r hn hr =>
    have hdiv : (3 * m + r) / 3 = m := by omega
    rw [hdiv]
    exact hn

private lemma kellyTernary01_exists_add (n : ℕ) :
    ∃ a b, KellyTernary01 a ∧ KellyTernary01 b ∧ a + b = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0, 0, .zero, .zero, by omega⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := ih (n / 3) (by omega)
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact ⟨3 * a + 0, 3 * b + 0, .step ha (by omega), .step hb (by omega), by omega⟩
      · exact ⟨3 * a + 1, 3 * b + 0, .step ha (by omega), .step hb (by omega), by omega⟩
      · exact ⟨3 * a + 1, 3 * b + 1, .step ha (by omega), .step hb (by omega), by omega⟩

private lemma kellyTernary01_exists_add_two_mul (n : ℕ) :
    ∃ a b, KellyTernary01 a ∧ KellyTernary01 b ∧ a + 2 * b = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0, 0, .zero, .zero, by omega⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := ih (n / 3) (by omega)
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact ⟨3 * a + 0, 3 * b + 0, .step ha (by omega), .step hb (by omega), by omega⟩
      · exact ⟨3 * a + 1, 3 * b + 0, .step ha (by omega), .step hb (by omega), by omega⟩
      · exact ⟨3 * a + 0, 3 * b + 1, .step ha (by omega), .step hb (by omega), by omega⟩

private lemma kellyTernary01_eq_of_sum_eq_three_pow (j : ℕ) :
    ∀ {a b c : ℕ}, KellyTernary01 a → KellyTernary01 b → KellyTernary01 c →
      a + b + 2 * c + 1 = 3 ^ j → a = b := by
  induction j with
  | zero =>
    intro a b c _ _ _ h
    simp only [pow_zero] at h
    omega
  | succ j ih =>
    intro a b c ha hb hc h
    rw [pow_succ] at h
    have hma := kellyTernary01_mod_three_le_one ha
    have hmb := kellyTernary01_mod_three_le_one hb
    have hmc := kellyTernary01_mod_three_le_one hc
    have hmod_eq : a % 3 = b % 3 := by omega
    have hdiv_sum : a / 3 + b / 3 + 2 * (c / 3) + 1 = 3 ^ j := by omega
    have hdiv_eq : a / 3 = b / 3 :=
      ih (kellyTernary01_div_three ha) (kellyTernary01_div_three hb)
        (kellyTernary01_div_three hc) hdiv_sum
    omega

private def kellyCounterexampleSet : Set ℕ :=
  {x | (∃ a, KellyTernary01 a ∧ x = 2 * a + 1) ∨ (∃ a, KellyTernary01 a ∧ x = 4 * a)}

private lemma kellyCounterexampleSet_hasOrder_two : HasOrder kellyCounterexampleSet 2 := by
  refine Eventually.of_forall fun m => ?_
  by_cases hm0 : m = 0
  · refine ⟨0, by simp, by simp, by simp [hm0]⟩
  · by_cases hodd : m % 2 = 1
    · obtain ⟨a, b, ha, hb, hab⟩ := kellyTernary01_exists_add_two_mul (m / 2)
      refine ⟨(2 * a + 1) ::ₘ (4 * b) ::ₘ 0, ?_, by simp, ?_⟩
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        omega
    · obtain ⟨a, b, ha, hb, hab⟩ := kellyTernary01_exists_add (m / 2 - 1)
      refine ⟨(2 * a + 1) ::ₘ (2 * b + 1) ::ₘ 0, ?_, by simp, ?_⟩
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inl ⟨b, hb, rfl⟩
      · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        omega

private lemma kelly_three_pow_mod_two (j : ℕ) : 3 ^ j % 2 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]
    omega

private lemma kelly_le_two_mul_three_pow (n : ℕ) : n ≤ 2 * 3 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < 3 ^ n := Nat.pow_pos (by omega)
    omega

private lemma kellyCounterexampleSet_not_hasRestrictedOrder_three :
    ¬ HasRestrictedOrder kellyCounterexampleSet 3 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨S, hSA, hcard, hsum⟩ := hN (2 * 3 ^ N) (kelly_le_two_mul_three_pow N)
  have hmod2 : 3 ^ N % 2 = 1 := kelly_three_pow_mod_two N
  have hpos : 0 < 3 ^ N := Nat.pow_pos (by omega)
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
    omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hsum
    rcases hSA x (Finset.mem_singleton_self x) with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;> omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hxy] at hsum
    have hx := hSA x (by simp)
    have hy := hSA y (by simp)
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · have hab := kellyTernary01_eq_of_sum_eq_three_pow N ha hb .zero (by omega)
      exact hxy (by omega)
    · omega
    · omega
    · omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hsum
    have hx := hSA x (by simp)
    have hy := hSA y (by simp)
    have hz := hSA z (by simp)
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      rcases hz with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · omega
    · have hab := kellyTernary01_eq_of_sum_eq_three_pow N ha hb hc (by omega)
      exact hxy (by omega)
    · have hac := kellyTernary01_eq_of_sum_eq_three_pow N ha hc hb (by omega)
      exact hxz (by omega)
    · omega
    · have hbc := kellyTernary01_eq_of_sum_eq_three_pow N hb hc ha (by omega)
      exact hyz (by omega)
    · omega
    · omega
    · omega

theorem erdos_338.variants.kelly_conjecture :
    ¬ ∀ A : Set ℕ, HasOrder A 2 → HasRestrictedOrder A 3 := by
  intro h
  exact kellyCounterexampleSet_not_hasRestrictedOrder_three
    (h kellyCounterexampleSet kellyCounterexampleSet_hasOrder_two)

end OpenProofs.Erdos338
