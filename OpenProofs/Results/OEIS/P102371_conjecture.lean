import FormalConjectures.OEIS.«102371»

/-!
# `OeisA102371.conjecture`

Upstream: `OeisA102371.conjecture` (category research solved), `FormalConjectures/OEIS/102371.lean` line 76.
Proof idea: Let `S m = ∑_{k < m, 2^(k+1) ≤ m, m % 2^(k+1) = k} 2^(k+1)` so that
`OeisA105033.a m = m - S m`, and let `T m = ∑_{j ≤ m, testBit (m - j) j} 2^j` be the sloping
binary number. Because incrementing `x` to `x + 1` flips bit `j` if and only if `2^j ∣ x + 1`
(contributing `+2^j` when `2^j ∣ x + 1` and `-2^(j+1)` when `2^(j+1) ∣ x + 1`), summing the
per-bit change of `T(m + 1) - T(m)` over `j ≤ m` telescopes to `1 + S m - S(m + 1)`, so
`T m + S m = m` and `OeisA105033.a m = T m` by induction. Setting
`b n = 2^n - 1 - OeisA105033.a (n - 1)`, we obtain `b(m + 1) + (m + 2) = 2^(m+1) + 1 + S m`,
a sum of pairwise distinct powers of `2` whose `j`-th bit for `1 ≤ j ≤ m` is `decide (2^j ∣ m + 1 - j)`.
Comparing every bit of `b(m + 1) ^^^ (b(m + 1) + (m + 2))` against `b(m + 2)` yields the exact
recurrence of `OeisA102371.a`, completing the proof by induction on `n`.
-/

open Nat
open Int
open OeisA102371

namespace OpenProofs.OeisA102371

private def o102371_S (m : ℕ) : ℕ :=
  (Finset.range m).sum (fun k => if 2 ^ (k + 1) ≤ m ∧ m % 2 ^ (k + 1) = k then 2 ^ (k + 1) else 0)

private def o102371_T (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sum (fun j => if Nat.testBit (m - j) j then 2 ^ j else 0)

private lemma o102371_cond_iff (m k : ℕ) :
    (2 ^ (k + 1) ≤ m ∧ m % 2 ^ (k + 1) = k) ↔ (k + 1 ≤ m ∧ 2 ^ (k + 1) ∣ m - k) := by
  have hk_lt : k < 2 ^ (k + 1) := lt_trans Nat.lt_two_pow_self
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
  constructor
  · rintro ⟨hle, hmod⟩
    refine ⟨by omega, ?_⟩
    have hdiv := Nat.div_add_mod m (2 ^ (k + 1))
    exact ⟨m / 2 ^ (k + 1), by omega⟩
  · rintro ⟨hle, ⟨q, hq⟩⟩
    have hq1 : 1 ≤ q := by
      rcases q with _ | q'
      · simp at hq; omega
      · omega
    have hge : 2 ^ (k + 1) ≤ m := by
      have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * q := Nat.mul_le_mul_left _ hq1
      omega
    have hm : m = 2 ^ (k + 1) * q + k := by omega
    refine ⟨hge, ?_⟩
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]

private lemma o102371_testBit_eq_div_mod (n j : ℕ) :
    Nat.testBit n j = decide ((n / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> simp [h]

private lemma o102371_testBit_succ (x j : ℕ) :
    Nat.testBit (x + 1) j = xor (Nat.testBit x j) (decide (2 ^ j ∣ x + 1)) := by
  rw [o102371_testBit_eq_div_mod, o102371_testBit_eq_div_mod]
  set P := 2 ^ j
  have hPpos : 0 < P := pow_pos (by norm_num) j
  have hdiv := Nat.div_add_mod (x + 1) P
  have hrlt : (x + 1) % P < P := Nat.mod_lt (x + 1) hPpos
  by_cases hdvd : P ∣ x + 1
  · have hr0 : (x + 1) % P = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hqpos : 1 ≤ (x + 1) / P := by
      rcases hq : (x + 1) / P with _ | q'
      · rw [hq, mul_zero, hr0] at hdiv; omega
      · omega
    have hx_eq : x = P * ((x + 1) / P - 1) + (P - 1) := by
      have h1 : P * ((x + 1) / P) = P * ((x + 1) / P - 1) + P := by
        calc P * ((x + 1) / P) = P * (((x + 1) / P - 1) + 1) := by congr 1; omega
          _ = P * ((x + 1) / P - 1) + P := by ring
      omega
    have hx_div : x / P = (x + 1) / P - 1 := by
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega : P - 1 < P), add_zero]
    rw [hx_div, decide_eq_true hdvd]
    have : ((x + 1) / P) % 2 = 0 ∨ ((x + 1) / P) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with h0 | h1
    · have hprev : ((x + 1) / P - 1) % 2 = 1 := by omega
      simp [h0, hprev]
    · have hprev : ((x + 1) / P - 1) % 2 = 0 := by omega
      simp [h1, hprev]
  · have hrpos : 1 ≤ (x + 1) % P := by
      have hne : (x + 1) % P ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hx_eq : x = P * ((x + 1) / P) + ((x + 1) % P - 1) := by omega
    have hx_div : x / P = (x + 1) / P := by
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega : (x + 1) % P - 1 < P), add_zero]
    rw [hx_div, decide_eq_false hdvd]
    simp

private lemma o102371_testBit_succ_diff (x j : ℕ) :
    (if Nat.testBit (x + 1) j then (2 ^ j : ℤ) else 0) -
      (if Nat.testBit x j then (2 ^ j : ℤ) else 0) =
    (if 2 ^ j ∣ x + 1 then (2 ^ j : ℤ) else 0) -
      (if 2 ^ (j + 1) ∣ x + 1 then (2 ^ (j + 1) : ℤ) else 0) := by
  set P := 2 ^ j
  have hPpos : 0 < P := pow_pos (by norm_num) j
  have hP2 : 2 ^ (j + 1) = 2 * P := by rw [pow_succ, mul_comm]
  by_cases hd1 : P ∣ x + 1
  · obtain ⟨q, hq⟩ := hd1
    have hd1' : P ∣ x + 1 := ⟨q, hq⟩
    have hqpos : 1 ≤ q := by
      rcases q with _ | q'
      · simp at hq
      · omega
    have hdiv1 : (x + 1) / P = q := by rw [hq, Nat.mul_div_cancel_left q hPpos]
    have hx_eq : x = P * (q - 1) + (P - 1) := by
      have h1 : P * q = P * (q - 1) + P := by
        calc P * q = P * ((q - 1) + 1) := by congr 1; omega
          _ = P * (q - 1) + P := by ring
      omega
    have hdiv0 : x / P = q - 1 := by
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega : P - 1 < P), add_zero]
    have hd2_iff : 2 ^ (j + 1) ∣ x + 1 ↔ 2 ∣ q := by
      rw [hP2, hq, mul_comm 2 P]
      exact Nat.mul_dvd_mul_iff_left hPpos
    rw [o102371_testBit_eq_div_mod, o102371_testBit_eq_div_mod, hdiv1, hdiv0]
    rw [if_pos hd1']
    by_cases h2q : 2 ∣ q
    · have h2p : 2 ^ (j + 1) ∣ x + 1 := hd2_iff.mpr h2q
      have hqm0 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2q
      have hqm1 : (q - 1) % 2 = 1 := by omega
      rw [if_pos h2p, hqm0, hqm1]
      simp [pow_succ]
      ring
    · have h2p : ¬ 2 ^ (j + 1) ∣ x + 1 := fun h => h2q (hd2_iff.mp h)
      have hqm1 : q % 2 = 1 := by
        have := Nat.mod_two_eq_zero_or_one q
        have hne : q % 2 ≠ 0 := fun h0 => h2q (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hqm0 : (q - 1) % 2 = 0 := by omega
      rw [if_neg h2p, hqm1, hqm0]
      simp
  · have hd2 : ¬ 2 ^ (j + 1) ∣ x + 1 := fun h =>
      hd1 (dvd_trans (by rw [hP2]; exact dvd_mul_left P 2) h)
    have htb := o102371_testBit_succ x j
    rw [decide_eq_false hd1, Bool.xor_false] at htb
    rw [htb, if_neg hd1, if_neg hd2, sub_self, sub_self]

private lemma o102371_T_add_S (m : ℕ) : o102371_T m + o102371_S m = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hTsucc : o102371_T (m + 1) =
        ∑ j ∈ Finset.range (m + 1), if Nat.testBit (m + 1 - j) j then 2 ^ j else 0 := by
      dsimp only [o102371_T]
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.zero_testBit, if_neg Bool.false_ne_true, add_zero]
    have hdiff : (o102371_T (m + 1) : ℤ) - (o102371_T m : ℤ) =
        1 + (o102371_S m : ℤ) - (o102371_S (m + 1) : ℤ) := by
      rw [hTsucc]
      dsimp only [o102371_T]
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (↑(if Nat.testBit (m + 1 - j) j = true then 2 ^ j else 0) : ℤ) -
            ↑(if Nat.testBit (m - j) j = true then 2 ^ j else 0) =
          (if 2 ^ j ∣ m + 1 - j then (2 ^ j : ℤ) else 0) -
            (if 2 ^ (j + 1) ∣ m + 1 - j then (2 ^ (j + 1) : ℤ) else 0) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub]
        have hc1 : (↑(if Nat.testBit (m - j + 1) j = true then 2 ^ j else 0) : ℤ) =
            if Nat.testBit (m - j + 1) j then (2 ^ j : ℤ) else 0 := by split_ifs <;> simp
        have hc2 : (↑(if Nat.testBit (m - j) j = true then 2 ^ j else 0) : ℤ) =
            if Nat.testBit (m - j) j then (2 ^ j : ℤ) else 0 := by split_ifs <;> simp
        rw [hc1, hc2]
        exact o102371_testBit_succ_diff (m - j) j
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hA : ∑ j ∈ Finset.range (m + 1), (if 2 ^ j ∣ m + 1 - j then (2 ^ j : ℤ) else 0) =
          1 + (o102371_S m : ℤ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.sub_zero, one_dvd, ↓reduceIte, add_comm _ (1 : ℤ)]
        congr 1
        dsimp only [o102371_S]
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
        have hiff : (2 ^ (k + 1) ≤ m ∧ m % 2 ^ (k + 1) = k) ↔ 2 ^ (k + 1) ∣ m - k := by
          rw [o102371_cond_iff]
          exact ⟨fun h => h.2, fun h => ⟨hkm, h⟩⟩
        by_cases h : 2 ^ (k + 1) ∣ m - k
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mp hc))]
      have hB : ∑ j ∈ Finset.range (m + 1), (if 2 ^ (j + 1) ∣ m + 1 - j then (2 ^ (j + 1) : ℤ) else 0) =
          (o102371_S (m + 1) : ℤ) := by
        dsimp only [o102371_S]
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k + 1 ≤ m + 1 := Finset.mem_range.mp hk
        have hiff : (2 ^ (k + 1) ≤ m + 1 ∧ (m + 1) % 2 ^ (k + 1) = k) ↔ 2 ^ (k + 1) ∣ m + 1 - k := by
          rw [o102371_cond_iff]
          exact ⟨fun h => h.2, fun h => ⟨hkm, h⟩⟩
        by_cases h : 2 ^ (k + 1) ∣ m + 1 - k
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mp hc))]
      rw [hA, hB]
    omega

private lemma o102371_sum_pow2_lt (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (∑ k ∈ Finset.range N, if P k then 2 ^ k else 0) < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

private lemma o102371_testBit_sum_pow2 (P : ℕ → Prop) [DecidablePred P] (N j : ℕ) :
    Nat.testBit (∑ k ∈ Finset.range N, if P k then 2 ^ k else 0) j = decide (j < N ∧ P j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    set s := ∑ k ∈ Finset.range N, if P k then 2 ^ k else 0
    have hslt : s < 2 ^ N := o102371_sum_pow2_lt P N
    by_cases hPN : P N
    · rw [if_pos hPN]
      by_cases hjN : j < N
      · rw [o102371_testBit_eq_div_mod, add_comm]
        have hpow : 2 ^ N = 2 ^ j * 2 ^ (N - j) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hjN)]
        have h2dvd : 2 ∣ 2 ^ (N - j) := dvd_pow_self 2 (by omega)
        have hdiv : (2 ^ N + s) / 2 ^ j = 2 ^ (N - j) + s / 2 ^ j := by
          rw [hpow, Nat.mul_add_div (pow_pos (by norm_num) j)]
        rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2dvd, zero_add, Nat.mod_mod]
        rw [← o102371_testBit_eq_div_mod, ih]
        have hlt : j < N + 1 := by omega
        by_cases hPj : P j <;> simp [hjN, hlt, hPj]
      · by_cases hjeq : j = N
        · subst hjeq
          rw [o102371_testBit_eq_div_mod, add_comm]
          have hdiv : (2 ^ j + s) / 2 ^ j = 1 := by
            rw [Nat.add_div_left _ (pow_pos (by norm_num) j), Nat.div_eq_of_lt hslt]
          rw [hdiv]
          simp [hPN]
        · have hjgt : N + 1 ≤ j := by omega
          have hlt2 : s + 2 ^ N < 2 ^ j := by
            have hpow : 2 ^ (N + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjgt
            rw [pow_succ] at hpow
            omega
          rw [o102371_testBit_eq_div_mod, Nat.div_eq_of_lt hlt2]
          simp [show ¬ j < N + 1 by omega]
    · rw [if_neg hPN, add_zero, ih]
      by_cases hjN : j < N
      · have hlt : j < N + 1 := by omega
        by_cases hPj : P j <;> simp [hjN, hlt, hPj]
      · by_cases hjeq : j = N
        · subst hjeq; simp [hPN]
        · simp [show ¬ j < N + 1 by omega, show ¬ j < N by omega]

private lemma o102371_sum_pow2_eq (N : ℕ) :
    ∑ k ∈ Finset.range N, 2 ^ k = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
    omega

private lemma o102371_testBit_compl {x N : ℕ} (hx : x < 2 ^ N) (j : ℕ) :
    Nat.testBit (2 ^ N - 1 - x) j = (decide (j < N) && !Nat.testBit x j) := by
  have hx_eq : x = ∑ k ∈ Finset.range N, if Nat.testBit x k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [o102371_testBit_sum_pow2]
    by_cases hi : i < N
    · simp [hi]
    · have hle : 2 ^ N ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [o102371_testBit_eq_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
      simp [hi]
  set y := ∑ k ∈ Finset.range N, if !Nat.testBit x k then 2 ^ k else 0
  have hxy : x + y = 2 ^ N - 1 := by
    conv_lhs => rw [hx_eq]
    dsimp only [y]
    rw [← Finset.sum_add_distrib, ← o102371_sum_pow2_eq N]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases Nat.testBit x k <;> simp
  have hy_eq : 2 ^ N - 1 - x = y := by omega
  rw [hy_eq]
  dsimp only [y]
  rw [o102371_testBit_sum_pow2]
  by_cases hj : j < N <;> cases Nat.testBit x j <;> simp [hj]

private lemma o102371_step_formula (m : ℕ) :
    let b1 := 2 ^ (m + 1) - 1 - OeisA105033.a m
    let b2 := 2 ^ (m + 2) - 1 - OeisA105033.a (m + 1)
    b2 = b1 ^^^ (b1 + (m + 2)) := by
  intro b1 b2
  have ha1 : OeisA105033.a m = o102371_T m := by
    have hdef : OeisA105033.a m = m - o102371_S m := rfl
    have hts := o102371_T_add_S m
    omega
  have ha2 : OeisA105033.a (m + 1) = o102371_T (m + 1) := by
    have hdef : OeisA105033.a (m + 1) = (m + 1) - o102371_S (m + 1) := rfl
    have hts := o102371_T_add_S (m + 1)
    omega
  have hT1_lt : o102371_T m < 2 ^ (m + 1) := o102371_sum_pow2_lt _ (m + 1)
  have hT2_lt : o102371_T (m + 1) < 2 ^ (m + 2) := o102371_sum_pow2_lt _ (m + 2)
  have hSm_le : o102371_S m ≤ m := by have := o102371_T_add_S m; omega
  have hm_lt : m < 2 ^ (m + 1) := lt_trans Nat.lt_two_pow_self
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))
  have hsum_eq : b1 + (m + 2) = 2 ^ (m + 1) + 1 + o102371_S m := by
    dsimp only [b1]
    have hdef : OeisA105033.a m = m - o102371_S m := rfl
    omega
  let Q : ℕ → Prop := fun j => j = 0 ∨ j = m + 1 ∨ (1 ≤ j ∧ j ≤ m ∧ 2 ^ j ∣ m + 1 - j)
  have hsum_pow : 2 ^ (m + 1) + 1 + o102371_S m =
      ∑ j ∈ Finset.range (m + 2), if Q j then 2 ^ j else 0 := by
    rw [Finset.sum_range_succ]
    have hQm1 : Q (m + 1) := Or.inr (Or.inl rfl)
    rw [if_pos hQm1, Finset.sum_range_succ']
    have hQ0 : Q 0 := Or.inl rfl
    rw [if_pos hQ0, pow_zero]
    have hmid : ∑ k ∈ Finset.range m, (if Q (k + 1) then 2 ^ (k + 1) else 0) = o102371_S m := by
      dsimp only [o102371_S]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      have hiff : Q (k + 1) ↔ (2 ^ (k + 1) ≤ m ∧ m % 2 ^ (k + 1) = k) := by
        rw [o102371_cond_iff]
        dsimp only [Q]
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]
        constructor
        · rintro (h | h | ⟨_, _, hd⟩)
          · omega
          · omega
          · exact ⟨hkm, hd⟩
        · rintro ⟨_, hd⟩
          exact Or.inr (Or.inr ⟨by omega, hkm, hd⟩)
      by_cases h : Q (k + 1)
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
    rw [hmid]
    ring
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, hsum_eq, hsum_pow, o102371_testBit_sum_pow2]
  dsimp only [b2, b1]
  rw [ha2, ha1, o102371_testBit_compl hT2_lt, o102371_testBit_compl hT1_lt]
  dsimp only [o102371_T]
  rw [o102371_testBit_sum_pow2, o102371_testBit_sum_pow2]
  by_cases hj0 : j = 0
  · subst hj0
    have hQ0 : Q 0 := Or.inl rfl
    have htb := o102371_testBit_succ m 0
    simp only [pow_zero, one_dvd, decide_true, Bool.xor_true] at htb
    simp only [Nat.sub_zero, Nat.zero_lt_succ, true_and, hQ0, decide_true, Bool.true_and,
      Bool.xor_true, htb]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
      simp [o102371_testBit_eq_div_mod, h]
  · by_cases hjm : j ≤ m
    · have hj1 : 1 ≤ j := by omega
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have htb := o102371_testBit_succ (m - j) j
      have hQj : Q j ↔ 2 ^ j ∣ m - j + 1 := by
        dsimp only [Q]
        rw [hsub]
        constructor
        · rintro (h | h | ⟨_, _, hd⟩)
          · omega
          · omega
          · exact hd
        · intro hd
          exact Or.inr (Or.inr ⟨hj1, hjm, hd⟩)
      have hlt1 : j < m + 1 := by omega
      have hlt2 : j < m + 2 := by omega
      conv_lhs => rw [hsub, htb]
      by_cases hd : 2 ^ j ∣ m - j + 1
      · have hq : Q j := hQj.mpr hd
        cases Nat.testBit (m - j) j <;> simp [hlt1, hlt2, hd, hq]
      · have hq : ¬ Q j := fun h => hd (hQj.mp h)
        cases Nat.testBit (m - j) j <;> simp [hlt1, hlt2, hd, hq]
    · by_cases hjeq : j = m + 1
      · subst hjeq
        have hQ : Q (m + 1) := Or.inr (Or.inl rfl)
        simp [hQ]
      · have hgt : ¬ j < m + 2 := by omega
        have hgt1 : ¬ j < m + 1 := by omega
        simp [hgt, hgt1]

theorem conjecture : ∀ n : ℕ, 0 < n → a n = 2^n - 1 - OeisA105033.a (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hstep : a (m + 2) = a (m + 1) ^^^ (a (m + 1) + (m + 2)) := rfl
      rw [hstep, ih (by omega)]
      simpa using (o102371_step_formula m).symm

end OpenProofs.OeisA102371
