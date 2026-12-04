import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzVerified

/-!
# Lower bounds for the length of a nontrivial Collatz cycle

If every positive integer below `N` reaches `1`, then a cycle other than `1 → 4 → 2 → 1` stays at
or above `N`.  Along a cycle with `e` halvings and `o` tripling steps this forces
`3 ^ o < 2 ^ e` and `2 ^ e * N ^ o ≤ (3 * N + 1) ^ o`: the power of two sits in a very short window
just above `3 ^ o`.  A kernel computation shows that the window contains no power of two for
small `o` (the classical argument of Crandall 1978 and Eliahou 1993, here with exact integer
arithmetic in place of continued fractions).
-/

namespace OpenProofs.Lib.CollatzCycles

open CollatzConjecture
open OpenProofs.Lib.CollatzVerified (collatz_iterate_pos)

lemma cc_iterate_one (d : ℕ) :
    collatzStep^[d] 1 = 1 ∨ collatzStep^[d] 1 = 4 ∨ collatzStep^[d] 1 = 2 := by
  induction d with
  | zero => left; rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h]
    · right; left
      rw [collatzStep, if_neg (by decide)]
    · right; right
      rw [collatzStep, if_pos (by decide)]
    · left
      rw [collatzStep, if_pos (by decide)]

/-- A nontrivial cycle never enters a range in which every number reaches `1`. -/
lemma cc_orbit_large (N : ℕ) (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) (hcyc : collatzStep^[p] n = n)
    (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) (t : ℕ) : N ≤ collatzStep^[t] n := by
  by_contra hlt
  obtain ⟨m, hm⟩ := hver _ (collatz_iterate_pos t n hn) (Nat.lt_of_not_le hlt)
  have h1 : collatzStep^[m + t] n = 1 := by
    rw [Function.iterate_add_apply]; exact hm
  have hK : collatzStep^[p * (m + t)] n = n := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hcyc _
  have hle : m + t ≤ p * (m + t) := Nat.le_mul_of_pos_left _ hp
  have h2 : collatzStep^[p * (m + t) - (m + t)] 1 = n := by
    rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hK]
  obtain ⟨hn1, hn2, hn4⟩ := hnt
  rcases cc_iterate_one (p * (m + t) - (m + t)) with h | h | h <;> rw [h] at h2 <;> omega

/-- Multiplicative bookkeeping along an orbit that stays at or above `N`. -/
lemma cc_invariant (N n : ℕ) (hlarge : ∀ t, N ≤ collatzStep^[t] n) : ∀ i : ℕ,
    ∃ e o, e + o = i ∧ 3 ^ o * n ≤ 2 ^ e * collatzStep^[i] n ∧
      2 ^ e * collatzStep^[i] n * N ^ o ≤ (3 * N + 1) ^ o * n := by
  intro i
  induction i with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨e, o, hi, hA, hB⟩ := ih
    have hx := hlarge i
    rw [Function.iterate_succ_apply']
    generalize collatzStep^[i] n = x at hA hB hx
    by_cases hev : Even x
    · have hstep : collatzStep x = x / 2 := by rw [collatzStep, if_pos hev]
      have h2 : 2 * (x / 2) = x := Nat.two_mul_div_two_of_even hev
      have e1 : 2 ^ (e + 1) * (x / 2) = 2 ^ e * x := by rw [pow_succ, mul_assoc, h2]
      refine ⟨e + 1, o, by omega, ?_, ?_⟩
      · rw [hstep, e1]; exact hA
      · rw [hstep, e1]; exact hB
    · have hstep : collatzStep x = 3 * x + 1 := by rw [collatzStep, if_neg hev]
      refine ⟨e, o + 1, by omega, ?_, ?_⟩
      · rw [hstep]
        calc 3 ^ (o + 1) * n = 3 * (3 ^ o * n) := by ring
          _ ≤ 3 * (2 ^ e * x) := Nat.mul_le_mul_left _ hA
          _ ≤ 2 ^ e * (3 * x + 1) := by
              have : 2 ^ e * (3 * x + 1) = 3 * (2 ^ e * x) + 2 ^ e := by ring
              rw [this]; exact Nat.le_add_right _ _
      · rw [hstep]
        have hk : (3 * x + 1) * N ≤ x * (3 * N + 1) := by
          have e1 : (3 * x + 1) * N = 3 * (x * N) + N := by ring
          have e2 : x * (3 * N + 1) = 3 * (x * N) + x := by ring
          omega
        calc 2 ^ e * (3 * x + 1) * N ^ (o + 1) = 2 ^ e * N ^ o * ((3 * x + 1) * N) := by ring
          _ ≤ 2 ^ e * N ^ o * (x * (3 * N + 1)) := Nat.mul_le_mul_left _ hk
          _ = (3 * N + 1) * (2 ^ e * x * N ^ o) := by ring
          _ ≤ (3 * N + 1) * ((3 * N + 1) ^ o * n) := Nat.mul_le_mul_left _ hB
          _ = (3 * N + 1) ^ (o + 1) * n := by ring

/-- The halving and tripling counts of a cycle that stays at or above `N`. -/
lemma cc_cycle_counts (N n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hlarge : ∀ t, N ≤ collatzStep^[t] n) (hcyc : collatzStep^[p] n = n) :
    ∃ e o, e + o = p ∧ 0 < o ∧ 3 ^ o < 2 ^ e ∧ 2 ^ e * N ^ o ≤ (3 * N + 1) ^ o := by
  obtain ⟨e, o, hi, hA, hB⟩ := cc_invariant N n hlarge p
  rw [hcyc] at hA hB
  have hA' : 3 ^ o ≤ 2 ^ e := Nat.le_of_mul_le_mul_right hA hn
  have hB' : 2 ^ e * N ^ o ≤ (3 * N + 1) ^ o := by
    have h : 2 ^ e * N ^ o * n ≤ (3 * N + 1) ^ o * n := by
      have e1 : 2 ^ e * N ^ o * n = 2 ^ e * n * N ^ o := by ring
      rw [e1]; exact hB
    exact Nat.le_of_mul_le_mul_right h hn
  have ho : 0 < o := by
    by_contra h0
    have ho0 : o = 0 := by omega
    subst ho0
    rw [pow_zero, pow_zero, mul_one] at hB'
    have he0 : e = 0 := by
      by_contra hne
      have : 1 < 2 ^ e := Nat.one_lt_two_pow hne
      omega
    omega
  refine ⟨e, o, hi, ho, lt_of_le_of_ne hA' ?_, hB'⟩
  intro heq
  rcases Nat.eq_zero_or_pos e with he | he
  · rw [he, pow_zero] at heq
    have : 1 < 3 ^ o := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  · have h2 : 2 ∣ 3 ^ o := by
      rw [heq]; exact dvd_pow_self 2 (by omega)
    have h3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega

/-- `ccGap N cnt o e`: for `cnt` consecutive values of `o`, starting from `o` with a witness
exponent `e`, we have `2 ^ e ≤ 3 ^ o` and `(3 N + 1) ^ o < 2 ^ (e + 1) * N ^ o`; the exponent is
advanced by one or two at each step. -/
def ccGap (N : ℕ) (cnt : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih o e =>
      Nat.ble (2 ^ e) (3 ^ o) && Nat.blt ((3 * N + 1) ^ o) (2 ^ (e + 1) * N ^ o) &&
        ih (o + 1) (cond (Nat.ble (2 ^ (e + 2)) (3 ^ (o + 1))) (e + 2) (e + 1))) cnt

lemma ccGap_succ (N cnt o e : ℕ) :
    ccGap N (cnt + 1) o e =
      (Nat.ble (2 ^ e) (3 ^ o) && Nat.blt ((3 * N + 1) ^ o) (2 ^ (e + 1) * N ^ o) &&
        ccGap N cnt (o + 1) (cond (Nat.ble (2 ^ (e + 2)) (3 ^ (o + 1))) (e + 2) (e + 1))) := rfl

lemma ccGap_sound (N : ℕ) : ∀ cnt o e : ℕ, ccGap N cnt o e = true →
    ∀ i < cnt, ∃ e', 2 ^ e' ≤ 3 ^ (o + i) ∧
      (3 * N + 1) ^ (o + i) < 2 ^ (e' + 1) * N ^ (o + i) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ i hi; omega
  | succ cnt ih =>
    intro o e h i hi
    rw [ccGap_succ, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨e, Nat.le_of_ble_eq_true h1, by simpa [Nat.blt_eq] using h2⟩
    · obtain ⟨e', he'⟩ := ih _ _ h3 (i - 1) (by omega)
      have e1 : o + 1 + (i - 1) = o + i := by omega
      rw [e1] at he'
      exact ⟨e', he'⟩

/-- No power of two fits in the window when the gap check holds for `o`. -/
lemma cc_no_window (N o e e' : ℕ) (hlow : 2 ^ e' ≤ 3 ^ o)
    (hgap : (3 * N + 1) ^ o < 2 ^ (e' + 1) * N ^ o)
    (h3 : 3 ^ o < 2 ^ e) (hB : 2 ^ e * N ^ o ≤ (3 * N + 1) ^ o) : False := by
  have hlt : 2 ^ e' < 2 ^ e := lt_of_le_of_lt hlow h3
  have hee : e' + 1 ≤ e := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
  have h1 : 2 ^ (e' + 1) * N ^ o ≤ 2 ^ e * N ^ o :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hee)
  exact absurd (lt_of_lt_of_le hgap (le_trans h1 hB)) (lt_irrefl _)

/- The gap checker is evaluated by the kernel only. -/
attribute [irreducible] ccGap

end OpenProofs.Lib.CollatzCycles
