import FormalConjectures.ErdosProblems.«10»

/-!
# `Erdos10.erdos_10.variants.two_pows`

Upstream: `Erdos10.erdos_10.variants.two_pows` (category research solved), `FormalConjectures/ErdosProblems/10.lean` line 105.
Proof idea: Consider the arithmetic progression `n = t₀ + 1 + (m + 1) * M` where `M = 64 * 3 * 5 * 7 * 11 * 13 * 17 * 241`
and `t₀ = 3474920317` satisfies `t₀ ≡ 61 (mod 64)`, `t₀ ≡ 0 (mod 11)`, and Erdős's 1950 six-congruence
covering system (`1 mod 3`, `2 mod 5`, `1 mod 7`, `11 mod 13`, `8 mod 17`, `121 mod 241`).
Every `n` in this infinite sequence is even (`n ≡ 62 mod 64`). If `n = p + S` with `S` a sum of at
most two powers of `2`: `p = 2` is impossible because `n - 2 ≡ 28 (mod 32)` is not a sum of at most
two elements of `{0, 1, 2, 4, 8, 16}` mod `32`; for odd prime `p`, parity rules out `0` summands,
forces `p = n - 1` (divisible by `11` and `> 11`) for `1` summand, and forces `n - 1 = p + 2^k` for
`2` summands, where the covering system gives a prime `q ∈ {3, 5, 7, 13, 17, 241}` dividing `p`,
forcing `p = q` and `2^k ≡ 61 - q (mod 64)`, which is impossible for every `q` in the covering set.
-/

open Filter
open Erdos10

namespace OpenProofs.Erdos10

private def e10TwoPows_t0 : ℕ := 3474920317
private def e10TwoPows_M : ℕ := 3937053120

private def e10TwoPows_seq (m : ℕ) : ℕ :=
  e10TwoPows_t0 + 1 + (m + 1) * e10TwoPows_M

private lemma e10TwoPows_pow_mod_64 (k : ℕ) :
    2 ^ k % 64 = 0 ∨ 2 ^ k % 64 = 1 ∨ 2 ^ k % 64 = 2 ∨ 2 ^ k % 64 = 4 ∨
      2 ^ k % 64 = 8 ∨ 2 ^ k % 64 = 16 ∨ 2 ^ k % 64 = 32 := by
  by_cases hk : 6 ≤ k
  · left
    have hpow : 2 ^ k = 64 * 2 ^ (k - 6) := by
      calc
        2 ^ k = 2 ^ (6 + (k - 6)) := by rw [Nat.add_sub_of_le hk]
        _ = 2 ^ 6 * 2 ^ (k - 6) := pow_add 2 6 (k - 6)
        _ = 64 * 2 ^ (k - 6) := by norm_num
    rw [hpow, Nat.mul_mod_right]
  · interval_cases k <;> decide

private lemma e10TwoPows_pow_mod_32 (k : ℕ) :
    2 ^ k % 32 = 0 ∨ 2 ^ k % 32 = 1 ∨ 2 ^ k % 32 = 2 ∨ 2 ^ k % 32 = 4 ∨
      2 ^ k % 32 = 8 ∨ 2 ^ k % 32 = 16 := by
  by_cases hk : 5 ≤ k
  · left
    have hpow : 2 ^ k = 32 * 2 ^ (k - 5) := by
      calc
        2 ^ k = 2 ^ (5 + (k - 5)) := by rw [Nat.add_sub_of_le hk]
        _ = 2 ^ 5 * 2 ^ (k - 5) := pow_add 2 5 (k - 5)
        _ = 32 * 2 ^ (k - 5) := by norm_num
    rw [hpow, Nat.mul_mod_right]
  · interval_cases k <;> decide

private lemma e10TwoPows_pow_even_of_pos {k : ℕ} (hk : 0 < k) : 2 ^ k % 2 = 0 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ (1 + (k - 1)) := by rw [Nat.add_sub_of_le hk]
      _ = 2 ^ 1 * 2 ^ (k - 1) := pow_add 2 1 (k - 1)
      _ = 2 * 2 ^ (k - 1) := by simp
  rw [hpow, Nat.mul_mod_right]

private lemma e10TwoPows_pow_mod_period {q d : ℕ} (hq : 1 < q) (hpow : 2 ^ d % q = 1) (k : ℕ) :
    2 ^ k % q = 2 ^ (k % d) % q := by
  conv_lhs => rw [← Nat.div_add_mod k d]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow, one_pow, Nat.mod_eq_of_lt hq, one_mul,
    Nat.mod_mod]

private lemma e10TwoPows_contra_of_dvd {t k p q : ℕ}
    (hq : q.Prime) (hp : p.Prime) (heq : t = p + 2 ^ k)
    (hmod : t % q = 2 ^ k % q) (ht64 : t % 64 = 61)
    (hbad : ∀ r, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 ∨ r = 32 →
      (q + r) % 64 ≠ 61) : False := by
  have hpmod : p % q = 0 := by
    have hmeq : p + 2 ^ k ≡ 0 + 2 ^ k [MOD q] := by
      change (p + 2 ^ k) % q = (0 + 2 ^ k) % q
      rw [← heq, zero_add]
      exact hmod
    exact Nat.ModEq.add_right_cancel' (2 ^ k) hmeq
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hpmod
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  subst hqp
  have h64 : (q + 2 ^ k % 64) % 64 = 61 := by
    have h1 : (q + 2 ^ k) % 64 = 61 := heq ▸ ht64
    simpa [Nat.add_mod] using h1
  exact hbad (2 ^ k % 64) (e10TwoPows_pow_mod_64 k) h64

private lemma e10TwoPows_mod_step {t0 M m q r : ℕ} (ht : t0 % q = r) (hM : M % q = 0) :
    (t0 + (m + 1) * M) % q = r := by
  rw [Nat.add_mod, Nat.mul_mod, hM, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, ht]

private lemma e10TwoPows_mod24 {k : ℕ}
    (h2 : k % 2 ≠ 0) (h3 : k % 3 ≠ 0) (h4 : k % 4 ≠ 1) (h8 : k % 8 ≠ 3) (h12 : k % 12 ≠ 7) :
    k % 24 = 23 := by
  omega

private lemma e10TwoPows_not_prime_add_pow {t k p : ℕ}
    (hp : p.Prime) (heq : t = p + 2 ^ k)
    (ht64 : t % 64 = 61) (ht3 : t % 3 = 1) (ht5 : t % 5 = 2)
    (ht7 : t % 7 = 1) (ht13 : t % 13 = 11) (ht17 : t % 17 = 8) (ht241 : t % 241 = 121) :
    False := by
  by_cases h2 : k % 2 = 0
  · refine e10TwoPows_contra_of_dvd (q := 3) (by norm_num) hp heq ?_ ht64
      (by rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    rw [ht3, e10TwoPows_pow_mod_period (d := 2) (by norm_num) (by norm_num) k, h2]; norm_num
  · by_cases h3 : k % 3 = 0
    · refine e10TwoPows_contra_of_dvd (q := 7) (by norm_num) hp heq ?_ ht64
        (by rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      rw [ht7, e10TwoPows_pow_mod_period (d := 3) (by norm_num) (by norm_num) k, h3]; norm_num
    · by_cases h4 : k % 4 = 1
      · refine e10TwoPows_contra_of_dvd (q := 5) (by norm_num) hp heq ?_ ht64
          (by rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
        rw [ht5, e10TwoPows_pow_mod_period (d := 4) (by norm_num) (by norm_num) k, h4]; norm_num
      · by_cases h8 : k % 8 = 3
        · refine e10TwoPows_contra_of_dvd (q := 17) (by norm_num) hp heq ?_ ht64
            (by rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
          rw [ht17, e10TwoPows_pow_mod_period (d := 8) (by norm_num) (by norm_num) k, h8]; norm_num
        · by_cases h12 : k % 12 = 7
          · refine e10TwoPows_contra_of_dvd (q := 13) (by norm_num) hp heq ?_ ht64
              (by rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
            rw [ht13, e10TwoPows_pow_mod_period (d := 12) (by norm_num) (by norm_num) k, h12]; norm_num
          · have h24 : k % 24 = 23 := e10TwoPows_mod24 h2 h3 h4 h8 h12
            refine e10TwoPows_contra_of_dvd (q := 241) (by norm_num) hp heq ?_ ht64
              (by rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
            rw [ht241, e10TwoPows_pow_mod_period (d := 24) (by norm_num) (by norm_num) k, h24]
            norm_num

private lemma e10TwoPows_not_mem (m : ℕ) :
    e10TwoPows_seq m ∉ sumPrimeAndTwoPows 2 := by
  rintro ⟨p, pows, hp, hcard, heq⟩
  set t : ℕ := e10TwoPows_t0 + (m + 1) * e10TwoPows_M with ht_def
  have hseq : e10TwoPows_seq m = t + 1 := by
    unfold e10TwoPows_seq
    omega
  rw [hseq] at heq
  have ht64 : t % 64 = 61 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht3 : t % 3 = 1 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht5 : t % 5 = 2 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht7 : t % 7 = 1 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht11 : t % 11 = 0 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht13 : t % 13 = 11 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht17 : t % 17 = 8 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht241 : t % 241 = 121 :=
    ht_def ▸ e10TwoPows_mod_step (by unfold e10TwoPows_t0; norm_num) (by unfold e10TwoPows_M; norm_num)
  have ht_gt11 : 11 < t := by
    rw [ht_def]
    unfold e10TwoPows_t0
    exact Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right _ _)
  obtain ⟨l, rfl⟩ := Quotient.exists_rep pows
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_nil, Multiset.sum_coe,
      List.sum_nil, add_zero] at heq
    clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at heq
    rcases hp.eq_two_or_odd with rfl | hodd
    · have ha32 := e10TwoPows_pow_mod_32 a
      clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11
      omega
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · have hpt : p = t := by clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11; simp at heq; omega
        subst hpt
        have h11 : 11 = t := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
          (Nat.dvd_of_mod_eq_zero ht11)
        clear ht3 ht5 ht7 ht11 ht13 ht17 ht241
        omega
      · have haeven := e10TwoPows_pow_even_of_pos hapos
        clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11
        omega
  · simp only [Multiset.quot_mk_to_coe, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at heq
    rcases hp.eq_two_or_odd with rfl | hodd
    · have ha32 := e10TwoPows_pow_mod_32 a
      have hb32 := e10TwoPows_pow_mod_32 b
      clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11
      omega
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11; simp at heq; omega
        · have heq' : t = p + 2 ^ b := by
            clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11; simp at heq; omega
          exact e10TwoPows_not_prime_add_pow hp heq' ht64 ht3 ht5 ht7 ht13 ht17 ht241
      · rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · have heq' : t = p + 2 ^ a := by
            clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11; simp at heq; omega
          exact e10TwoPows_not_prime_add_pow hp heq' ht64 ht3 ht5 ht7 ht13 ht17 ht241
        · have haeven := e10TwoPows_pow_even_of_pos hapos
          have hbeven := e10TwoPows_pow_even_of_pos hbpos
          clear ht3 ht5 ht7 ht11 ht13 ht17 ht241 ht_gt11
          omega
  · simp at hcard

theorem erdos_10.variants.two_pows :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 2 := by
  have hinj : Function.Injective e10TwoPows_seq := by
    intro m₁ m₂ h
    unfold e10TwoPows_seq e10TwoPows_M at h
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro n ⟨m, rfl⟩
  refine ⟨?_, e10TwoPows_not_mem m⟩
  change Even (e10TwoPows_seq m)
  rw [Nat.even_iff]
  unfold e10TwoPows_seq e10TwoPows_t0 e10TwoPows_M
  omega

end OpenProofs.Erdos10
