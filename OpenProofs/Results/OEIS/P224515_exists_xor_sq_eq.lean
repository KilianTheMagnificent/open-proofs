import FormalConjectures.OEIS.«224515»

/-!
# `OeisA224515.exists_xor_sq_eq`

Upstream: `OeisA224515.exists_xor_sq_eq` (category research solved), `FormalConjectures/OEIS/224515.lean` line 110.
Proof idea: We prove the stronger result that every natural number `t ≡ 1 [MOD 4]` equals
`Nat.xor (k ^ 2) ((k + 1) ^ 2)` for some `k : ℕ`, then apply this to `(2 * n + 1) ^ 2`.
First, by induction on `r ≥ 1`, adding `2 ^ r` to `k` preserves `k ^ 2 ^^^ (k + 1) ^ 2`
on bits `< r + 1` and flips bit `r + 1`, so there exists `k < 2 ^ r` matching `t` modulo
`2 ^ (r + 1)`. Taking `B = t + 2` (so `t < 2 ^ B`) and `r = 2 * B`, the remainders
`x = k ^ 2 % 2 ^ (2 * B + 1)` and `y = (k + 1) ^ 2 % 2 ^ (2 * B + 1)` satisfy
`x ^^^ y = t < 2 ^ B`, forcing `x / 2 ^ B = y / 2 ^ B` and `|y - x| < 2 ^ B`.
Since `y ≡ x + (2 * k + 1) [MOD 2 ^ (2 * B + 1)]`, either `2 * k + 1 < 2 ^ B`
(giving `k ^ 2, (k + 1) ^ 2 < 2 ^ (2 * B + 1)` so `k` works directly) or
`2 ^ (2 * B + 1) - (2 * k + 1) < 2 ^ B`, in which case `m = 2 ^ (2 * B) - 1 - k` satisfies
`m ^ 2 = y` and `(m + 1) ^ 2 = x`, so `m` works by commutativity of `^^^`.
-/

open Nat Set
open OeisA224515

namespace OpenProofs.OeisA224515

private lemma testBit_add_mul_two_pow_lt (a c m i : ℕ) (hi : i < m) :
    (a + 2 ^ m * c).testBit i = a.testBit i := by
  have h : (a + 2 ^ m * c) % 2 ^ m = a % 2 ^ m := Nat.add_mul_mod_self_left a (2 ^ m) c
  have h1 := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at h1
  exact h1

private lemma testBit_add_mul_two_pow_self (a c m : ℕ) :
    (a + 2 ^ m * c).testBit m = xor (a.testBit m) (decide (c % 2 = 1)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.add_mul_div_left _ _ (by positivity)]
  have h1 := Nat.mod_two_eq_zero_or_one (a / 2 ^ m)
  have h2 := Nat.mod_two_eq_zero_or_one c
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Nat.add_mod, h1, h2]

private lemma xor_sq_exists_mod_two_pow (t : ℕ) (ht : t % 4 = 1) :
    ∀ r : ℕ, 1 ≤ r →
      ∃ k < 2 ^ r, (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (r + 1) = t % 2 ^ (r + 1) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, by norm_num, ?_⟩
      simp [ht]
    · obtain ⟨k, hk_lt, hk_mod⟩ := ih (by omega)
      set m := r + 1
      have h2r : (2 ^ r) ^ 2 = 2 ^ m * 2 ^ (r - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have h2m : 2 * 2 ^ r = 2 ^ m := by
        rw [Nat.pow_succ']
      have ha : (k + 2 ^ r) ^ 2 = k ^ 2 + 2 ^ m * (k + 2 ^ (r - 1)) := by
        calc
          (k + 2 ^ r) ^ 2 = k ^ 2 + 2 * 2 ^ r * k + (2 ^ r) ^ 2 := by ring
          _ = k ^ 2 + 2 ^ m * k + 2 ^ m * 2 ^ (r - 1) := by rw [h2m, h2r]
          _ = k ^ 2 + 2 ^ m * (k + 2 ^ (r - 1)) := by ring
      have hb : (k + 2 ^ r + 1) ^ 2 = (k + 1) ^ 2 + 2 ^ m * (k + 2 ^ (r - 1) + 1) := by
        calc
          (k + 2 ^ r + 1) ^ 2 = (k + 1) ^ 2 + 2 * 2 ^ r * (k + 1) + (2 ^ r) ^ 2 := by ring
          _ = (k + 1) ^ 2 + 2 ^ m * (k + 1) + 2 ^ m * 2 ^ (r - 1) := by rw [h2m, h2r]
          _ = (k + 1) ^ 2 + 2 ^ m * (k + 2 ^ (r - 1) + 1) := by ring
      have hlt_eq : ∀ i < m, (k ^ 2 ^^^ (k + 1) ^ 2).testBit i = t.testBit i := by
        intro i hi
        have h1 := congrArg (fun x => x.testBit i) hk_mod
        simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at h1
        exact h1
      have hflip :
          ((k + 2 ^ r) ^ 2 ^^^ (k + 2 ^ r + 1) ^ 2).testBit m =
            !((k ^ 2 ^^^ (k + 1) ^ 2).testBit m) := by
        rw [Nat.testBit_xor, Nat.testBit_xor, ha, hb,
          testBit_add_mul_two_pow_self, testBit_add_mul_two_pow_self]
        have hc := Nat.mod_two_eq_zero_or_one (k + 2 ^ (r - 1))
        cases (k ^ 2).testBit m <;> cases ((k + 1) ^ 2).testBit m <;>
          rcases hc with hc | hc <;> simp [Nat.add_mod, hc]
      by_cases hbit : (k ^ 2 ^^^ (k + 1) ^ 2).testBit m = t.testBit m
      · refine ⟨k, lt_trans hk_lt (Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < m + 1
        · simp only [hi, decide_true, Bool.true_and]
          by_cases him : i < m
          · exact hlt_eq i him
          · have himeq : i = m := by omega
            subst himeq
            exact hbit
        · simp [hi]
      · refine ⟨k + 2 ^ r, by rw [← h2m]; omega, ?_⟩
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < m + 1
        · simp only [hi, decide_true, Bool.true_and]
          by_cases him : i < m
          · rw [Nat.testBit_xor, ha, hb,
              testBit_add_mul_two_pow_lt _ _ _ _ him,
              testBit_add_mul_two_pow_lt _ _ _ _ him,
              ← Nat.testBit_xor]
            exact hlt_eq i him
          · have himeq : i = m := by omega
            subst himeq
            rw [hflip]
            cases h1 : (k ^ 2 ^^^ (k + 1) ^ 2).testBit m <;>
              cases h2 : t.testBit m <;> simp_all
        · simp [hi]

private lemma xor_sq_surj_mod_four (t : ℕ) (ht : t % 4 = 1) :
    ∃ k : ℕ, k ^ 2 ^^^ (k + 1) ^ 2 = t := by
  set B := t + 2
  have ht_lt_B : t < 2 ^ B :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  set M := 2 * B + 1
  have h2M_pos : 0 < 2 ^ M := by positivity
  have ht_lt_M : t < 2 ^ M :=
    lt_of_lt_of_le ht_lt_B (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨k, hk_lt, hk_mod⟩ := xor_sq_exists_mod_two_pow t ht (2 * B) (by omega)
  change (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ M = t % 2 ^ M at hk_mod
  rw [Nat.mod_eq_of_lt ht_lt_M] at hk_mod
  set x := k ^ 2 % 2 ^ M
  set y := (k + 1) ^ 2 % 2 ^ M
  have hxy_xor : x ^^^ y = t := by
    rw [← hk_mod]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < M <;> simp [x, y, Nat.testBit_xor, Nat.testBit_mod_two_pow, hi]
  have hdiv : x / 2 ^ B = y / 2 ^ B := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have ht0 : t.testBit (i + B) = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le ht_lt_B (Nat.pow_le_pow_right (by omega) (by omega)))
    have hxor : xor (x.testBit (i + B)) (y.testBit (i + B)) = false := by
      rw [← Nat.testBit_xor, hxy_xor, ht0]
    cases hx : x.testBit (i + B) <;> cases hy : y.testBit (i + B) <;> simp_all
  have hdiff_xy : x < y + 2 ^ B ∧ y < x + 2 ^ B := by
    have hx_dm := Nat.div_add_mod x (2 ^ B)
    have hy_dm := Nat.div_add_mod y (2 ^ B)
    have hmul : 2 ^ B * (x / 2 ^ B) = 2 ^ B * (y / 2 ^ B) := congrArg (2 ^ B * ·) hdiv
    have hx_rm := Nat.mod_lt x (show 0 < 2 ^ B by positivity)
    have hy_rm := Nat.mod_lt y (show 0 < 2 ^ B by positivity)
    omega
  have hx_lt : x < 2 ^ M := Nat.mod_lt _ h2M_pos
  have h2M_eq : 2 ^ M = 2 * 2 ^ (2 * B) := by
    rw [show M = 2 * B + 1 from rfl, Nat.pow_succ']
  have hk2_lt : 2 * k + 1 < 2 ^ M := by omega
  have hy_mod : y = (x + (2 * k + 1)) % 2 ^ M := by
    have hsq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    dsimp only [x, y]
    rw [hsq, Nat.mod_add_mod]
  by_cases hwrap : x + (2 * k + 1) < 2 ^ M
  · have hy_eq : y = x + (2 * k + 1) := by
      rw [hy_mod, Nat.mod_eq_of_lt hwrap]
    have hk1_le : 2 * (k + 1) ≤ 2 ^ B := by omega
    have hk1_sq : (k + 1) ^ 2 < 2 ^ M := by
      have h4 : 4 * (k + 1) ^ 2 ≤ 2 ^ (2 * B) := by
        calc
          4 * (k + 1) ^ 2 = (2 * (k + 1)) ^ 2 := by ring
          _ ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left hk1_le 2
          _ = 2 ^ (2 * B) := by rw [← pow_mul]; congr 1; ring
      have hlt : 2 ^ (2 * B) < 2 ^ M := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hk_sq : k ^ 2 < 2 ^ M := by
      have : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    refine ⟨k, ?_⟩
    have hx_eq : x = k ^ 2 := Nat.mod_eq_of_lt hk_sq
    have hy_eq' : y = (k + 1) ^ 2 := Nat.mod_eq_of_lt hk1_sq
    rw [← hx_eq, ← hy_eq', hxy_xor]
  · have hy_eq : y = x + (2 * k + 1) - 2 ^ M := by
      rw [hy_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    set m := 2 ^ (2 * B) - 1 - k
    have hm1_le : 2 * (m + 1) ≤ 2 ^ B := by omega
    have hm1_sq : (m + 1) ^ 2 < 2 ^ M := by
      have h4 : 4 * (m + 1) ^ 2 ≤ 2 ^ (2 * B) := by
        calc
          4 * (m + 1) ^ 2 = (2 * (m + 1)) ^ 2 := by ring
          _ ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left hm1_le 2
          _ = 2 ^ (2 * B) := by rw [← pow_mul]; congr 1; ring
      have hlt : 2 ^ (2 * B) < 2 ^ M := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hm_sq : m ^ 2 < 2 ^ M := by
      have : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    set P := 2 ^ (2 * B)
    have hm1 : m + (k + 1) = P := by omega
    have hm2 : (m + 1) + k = P := by omega
    have hP2 : P ^ 2 = 2 ^ M * 2 ^ (2 * B - 1) := by
      dsimp only [P]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hid1 : m ^ 2 + 2 ^ M * (k + 1) = (k + 1) ^ 2 + 2 ^ M * 2 ^ (2 * B - 1) := by
      rw [← hP2, h2M_eq, ← hm1]
      ring
    have hid2 : (m + 1) ^ 2 + 2 ^ M * k = k ^ 2 + 2 ^ M * 2 ^ (2 * B - 1) := by
      rw [← hP2, h2M_eq, ← hm2]
      ring
    have hmy : m ^ 2 = y := by
      have h := congrArg (· % 2 ^ M) hid1
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_sq] at h
      exact h
    have hm1x : (m + 1) ^ 2 = x := by
      have h := congrArg (· % 2 ^ M) hid2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm1_sq] at h
      exact h
    refine ⟨m, ?_⟩
    rw [hmy, hm1x, Nat.xor_comm, hxy_xor]

theorem exists_xor_sq_eq (n : ℕ) : ∃ k : ℕ, Nat.xor (k ^ 2) ((k + 1) ^ 2) = (2 * n + 1) ^ 2 := by
  change ∃ k : ℕ, k ^ 2 ^^^ (k + 1) ^ 2 = (2 * n + 1) ^ 2
  apply xor_sq_surj_mod_four
  have h : (2 * n + 1) ^ 2 = 4 * (n ^ 2 + n) + 1 := by ring
  omega

end OpenProofs.OeisA224515
