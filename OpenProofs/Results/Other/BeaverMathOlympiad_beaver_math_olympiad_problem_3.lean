import FormalConjectures.Other.BeaverMathOlympiad

/-!
# `BeaverMathOlympiad.beaver_math_olympiad_problem_3`

Upstream: `BeaverMathOlympiad.beaver_math_olympiad_problem_3` (category research solved), `FormalConjectures/Other/BeaverMathOlympiad.lean` line 143.
Proof idea: Define `S m = ∑ j ∈ Icc 1 m, 2 ^ padicValNat 2 j` and `B m = (m + 1) + 4 * S m`.
Splitting `Icc 1 (2 * q - 1)` into even and odd indices yields `S (2 * q - 1) = 2 * S (q - 1) + q`,
hence `B (2 * q - 1) = 2 * B (q - 1) + 4 * q`. Strong induction on `n = m + 1` then shows
`padicValNat 2 (B m) = padicValNat 2 (m + 1)` and that the odd part of `B m` is at least `3`
whenever `m ≥ 1` (so `B m` is never a power of `2` for `m ≥ 1`). Inducting on `m` gives
`a (2 * m) = 2 * B m` and `a (2 * m + 1)` odd and `≥ 9`. Thus `a 0 = 2 ≠ 4 ^ k`, odd-indexed
terms are odd and `≥ 9` (never `4 ^ k`), and even-indexed terms `2 * B m` (`m ≥ 1`) cannot equal
`4 ^ k = 2 ^ (2 * k)` since `B m` is never a power of `2`.
-/

open BeaverMathOlympiad

namespace OpenProofs.BeaverMathOlympiad

private def bmo3S (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, 2 ^ padicValNat 2 j

private def bmo3B (m : ℕ) : ℕ :=
  (m + 1) + 4 * bmo3S m

private lemma padicValNat_two_odd {n : ℕ} (h : Odd n) : padicValNat 2 n = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply padicValNat.eq_zero_of_not_dvd
  rcases h with ⟨k, rfl⟩
  omega

private lemma padicValNat_two_mul_two {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by norm_num) hn, padicValNat.self (by norm_num), add_comm]

private lemma padicValNat_two_pow_mul_odd {r u : ℕ} (hu : Odd u) :
    padicValNat 2 (2 ^ r * u) = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu0 : u ≠ 0 := by rcases hu with ⟨k, rfl⟩; omega
  rw [padicValNat.mul (pow_ne_zero r (by norm_num)) hu0,
    padicValNat.prime_pow, padicValNat_two_odd hu, add_zero]

private lemma bmo3S_two_mul_sub_one (q : ℕ) (hq : 1 ≤ q) :
    bmo3S (2 * q - 1) = 2 * bmo3S (q - 1) + q := by
  induction q with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [bmo3S]
    · have hprev := ih hk
      have h1 : Finset.Icc 1 (2 * (k + 1) - 1) =
          insert (2 * k + 1) (insert (2 * k) (Finset.Icc 1 (2 * k - 1))) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : 2 * k + 1 ∉ insert (2 * k) (Finset.Icc 1 (2 * k - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : 2 * k ∉ Finset.Icc 1 (2 * k - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hnot3 : k ∉ Finset.Icc 1 (k - 1) := by
        simp only [Finset.mem_Icc]; omega
      dsimp only [bmo3S] at hprev ⊢
      rw [h1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, hprev]
      rw [Nat.add_sub_cancel, h2, Finset.sum_insert hnot3]
      rw [padicValNat_two_odd ⟨k, rfl⟩, pow_zero, padicValNat_two_mul_two (by omega), pow_succ']
      ring

private lemma bmo3B_two_mul_sub_one (q : ℕ) (hq : 1 ≤ q) :
    bmo3B (2 * q - 1) = 2 * bmo3B (q - 1) + 4 * q := by
  dsimp only [bmo3B]
  rw [bmo3S_two_mul_sub_one q hq]
  have h1 : 2 * q - 1 + 1 = 2 * q := by omega
  have h2 : q - 1 + 1 = q := by omega
  rw [h1, h2]
  ring

private lemma bmo3B_props : ∀ n : ℕ, 1 ≤ n →
    ∃ w : ℕ, Odd w ∧ bmo3B (n - 1) = 2 ^ padicValNat 2 n * w ∧ (2 ≤ n → 3 ≤ w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq2 : n = 2 * q := by omega
      have hq1 : 1 ≤ q := by omega
      have hq_lt : q < n := by omega
      obtain ⟨w₀, hw₀_odd, hw₀_eq, _⟩ := ih q hq_lt hq1
      set r := padicValNat 2 q
      have hpow_dvd : 2 ^ r ∣ q := pow_padicValNat_dvd
      obtain ⟨u, hu_eq⟩ := hpow_dvd
      have hu_odd : Odd u := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.odd_iff]
        by_contra hne
        have h2u : 2 ∣ u := by omega
        obtain ⟨v, rfl⟩ := h2u
        have hv0 : v ≠ 0 := by intro h0; subst h0; simp at hu_eq; omega
        have hr_eq : padicValNat 2 q = r + 1 + padicValNat 2 v := by
          rw [hu_eq, show 2 ^ r * (2 * v) = 2 ^ (r + 1) * v by rw [pow_succ]; ring]
          rw [padicValNat.mul (pow_ne_zero _ (by norm_num)) hv0, padicValNat.prime_pow]
        omega
      have hu1 : 1 ≤ u := by rcases hu_odd with ⟨t, rfl⟩; omega
      have hw₀1 : 1 ≤ w₀ := by rcases hw₀_odd with ⟨t, rfl⟩; omega
      refine ⟨w₀ + 2 * u, ?_, ?_, fun _ => by omega⟩
      · rcases hw₀_odd with ⟨t, rfl⟩
        exact ⟨t + u, by ring⟩
      · rw [hq2, bmo3B_two_mul_sub_one q hq1, hw₀_eq, padicValNat_two_mul_two (by omega)]
        rw [show 4 * q = 2 ^ (r + 1) * (2 * u) by
          rw [hu_eq, pow_succ]; ring]
        rw [show 2 * (2 ^ r * w₀) = 2 ^ (r + 1) * w₀ by rw [pow_succ]; ring]
        ring
    · refine ⟨bmo3B (n - 1), ?_, ?_, ?_⟩
      · dsimp only [bmo3B]
        rw [Nat.sub_add_cancel hn, hq, Nat.add_sub_cancel]
        exact ⟨q + 2 * bmo3S (2 * q), by ring⟩
      · rw [padicValNat_two_odd ⟨q, hq⟩, pow_zero, one_mul]
      · intro hn2
        dsimp only [bmo3B]
        omega

private lemma bmo3B_padicVal (m : ℕ) :
    padicValNat 2 (bmo3B m) = padicValNat 2 (m + 1) := by
  obtain ⟨w, hw_odd, hw_eq, _⟩ := bmo3B_props (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hw_eq
  rw [hw_eq, padicValNat_two_pow_mul_odd hw_odd]

private lemma bmo3B_ne_two_pow {m t : ℕ} (hm : 1 ≤ m) : bmo3B m ≠ 2 ^ t := by
  obtain ⟨w, hw_odd, hw_eq, hw3⟩ := bmo3B_props (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hw_eq
  have hw_ge : 3 ≤ w := hw3 (by omega)
  intro heq
  rw [heq] at hw_eq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : t = padicValNat 2 (m + 1) := by
    have h1 := congrArg (padicValNat 2) hw_eq
    rw [padicValNat.prime_pow, padicValNat_two_pow_mul_odd hw_odd] at h1
    exact h1
  rw [← hval] at hw_eq
  have hpos : 0 < 2 ^ t := Nat.pow_pos (by omega)
  have : 2 ^ t * 1 = 2 ^ t * w := by simpa using hw_eq
  have hw1 : 1 = w := Nat.eq_of_mul_eq_mul_left hpos this
  omega

theorem beaver_math_olympiad_problem_3
    (a : ℕ → ℕ)
    (a_ini : a 0 = 2)
    (a_rec : ∀ n, a (n + 1) = (a n) + 2 ^ ((padicValNat 2 (a n)) + 2) - 1) :
    ¬ (∃ n k, a n = 4 ^ k) := by
  have hseq : ∀ m : ℕ,
      a (2 * m) = 2 * bmo3B m ∧
      a (2 * m + 1) = 2 * bmo3B m + 2 ^ (padicValNat 2 (m + 1) + 3) - 1 := by
    intro m
    induction m with
    | zero =>
      have hB0 : bmo3B 0 = 1 := by simp [bmo3B, bmo3S]
      have h0 : a 0 = 2 * bmo3B 0 := by rw [a_ini, hB0]
      have h1 : a 1 = 2 * bmo3B 0 + 2 ^ (padicValNat 2 1 + 3) - 1 := by
        have hr := a_rec 0
        rw [a_ini] at hr
        have hv2 : padicValNat 2 2 = 1 := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact padicValNat.self (by norm_num)
        have hv1 : padicValNat 2 1 = 0 := padicValNat_one_right 2
        rw [hv2] at hr
        rw [hr, hB0, hv1]
      exact ⟨h0, h1⟩
    | succ k ih =>
      obtain ⟨heven, hodd⟩ := ih
      have hpow_ge : 8 ≤ 2 ^ (padicValNat 2 (k + 1) + 3) := by
        have : 2 ^ 3 ≤ 2 ^ (padicValNat 2 (k + 1) + 3) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      have hodd_odd : Odd (a (2 * k + 1)) := by
        rw [hodd]
        have hev : 2 ∣ 2 ^ (padicValNat 2 (k + 1) + 3) := dvd_pow_self 2 (by omega)
        obtain ⟨c, hc⟩ := hev
        refine ⟨bmo3B k + c - 1, ?_⟩
        omega
      have hv_odd : padicValNat 2 (a (2 * k + 1)) = 0 := padicValNat_two_odd hodd_odd
      have hS_step : bmo3S (k + 1) = bmo3S k + 2 ^ padicValNat 2 (k + 1) := by
        dsimp only [bmo3S]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, add_comm]
      have hB_step : bmo3B (k + 1) = bmo3B k + 4 * 2 ^ padicValNat 2 (k + 1) + 1 := by
        dsimp only [bmo3B]
        rw [hS_step]
        ring
      have heven' : a (2 * (k + 1)) = 2 * bmo3B (k + 1) := by
        have hr := a_rec (2 * k + 1)
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hr, hv_odd, hodd, hB_step]
        have hpow_eq : 2 ^ (padicValNat 2 (k + 1) + 3) = 8 * 2 ^ padicValNat 2 (k + 1) := by
          rw [pow_add]; ring
        omega
      have hB_pos : bmo3B (k + 1) ≠ 0 := by dsimp only [bmo3B]; omega
      have hv_even' : padicValNat 2 (a (2 * (k + 1))) = padicValNat 2 (k + 1 + 1) + 1 := by
        rw [heven', padicValNat_two_mul_two hB_pos, bmo3B_padicVal]
      have hodd' : a (2 * (k + 1) + 1) =
          2 * bmo3B (k + 1) + 2 ^ (padicValNat 2 (k + 1 + 1) + 3) - 1 := by
        have hr := a_rec (2 * (k + 1))
        rw [hr, heven', ← heven', hv_even', heven']
      exact ⟨heven', hodd'⟩
  rintro ⟨n, k, hnk⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn_eq : n = 2 * m := by omega
    rw [hn_eq, (hseq m).1] at hnk
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hB0 : bmo3B 0 = 1 := by simp [bmo3B, bmo3S]
      rw [hB0] at hnk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · norm_num at hnk
      · have : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
        omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have : 1 ≤ bmo3B m := by dsimp only [bmo3B]; omega
        omega
      · have h4k : 4 ^ k = 2 * 2 ^ (2 * k - 1) := by
          have h1 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
          have h2 : 2 * k = (2 * k - 1) + 1 := by omega
          conv_lhs => rw [h1, h2, pow_succ']
        rw [h4k] at hnk
        have hBm : bmo3B m = 2 ^ (2 * k - 1) := Nat.eq_of_mul_eq_mul_left (by omega) hnk
        exact bmo3B_ne_two_pow hm_pos hBm
  · rw [hm, (hseq m).2] at hnk
    have hpow_ge : 8 ≤ 2 ^ (padicValNat 2 (m + 1) + 3) := by
      have : 2 ^ 3 ≤ 2 ^ (padicValNat 2 (m + 1) + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · omega
    · have hev4 : 2 ∣ 4 ^ k := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
      have hev2 : 2 ∣ 2 ^ (padicValNat 2 (m + 1) + 3) := dvd_pow_self 2 (by omega)
      obtain ⟨c, hc⟩ := hev2
      obtain ⟨d, hd⟩ := hev4
      omega

end OpenProofs.BeaverMathOlympiad
