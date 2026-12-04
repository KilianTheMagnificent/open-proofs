import FormalConjectures.OEIS.«361033»

/-!
# `OeisA361033.conjecture_1`

Upstream: `OeisA361033.conjecture_1` (category research solved), `FormalConjectures/OEIS/361033.lean` line 62.
Proof idea: Let `num = 3 * (4 * n)!` and `den = n! * (n + 1)! ^ 3`. Using Legendre's formula
`v_2(m!) + s_2(m) = m` (proved by strong induction on `m`, where `s_2(m)` is the binary digit sum)
and `s_2(4 * n) = s_2(n)`, we obtain `v_2(num) = v_2(den) + 3 * (s_2(n + 1) - 1)`. For every odd
prime `p`, Legendre's formula shows `v_p(den) ≤ v_p(num)` (every prime power `q ≥ 5` satisfies
`n/q + 3*((n+1)/q) ≤ (4*n)/q`, while for `q = 3` the single possible deficit of `1` is absorbed by
the factor `3` in `num`). Hence `den ∣ num` and `v_2(a n) = 3 * (s_2(n + 1) - 1)`, so
`Odd (a n) ↔ v_2(a n) = 0 ↔ s_2(n + 1) = 1 ↔ ∃ k, n + 1 = 2 ^ k ↔ ∃ k, n = 2 ^ k - 1`.
-/

open OeisA361033

namespace OpenProofs.OeisA361033

private lemma o361033_fac_two_step (m : ℕ) :
    m.factorial.factorization 2 = m / 2 + (m / 2).factorial.factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set B : ℕ := m + 2
  have hB1 : m < 2 ^ B := lt_trans (by omega) Nat.lt_two_pow_self
  have hB2 : m / 2 < 2 ^ (m + 1) := lt_trans (by omega) Nat.lt_two_pow_self
  have h1 : m.factorial.factorization 2 = ∑ k ∈ Finset.Ico 1 B, m / 2 ^ k := by
    rw [Nat.factorization_def _ Nat.prime_two]
    refine padicValNat_factorial ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [B]
    · exact (Nat.log_lt_iff_lt_pow (by norm_num) hm0.ne').mpr hB1
  have h2 : (m / 2).factorial.factorization 2 = ∑ k ∈ Finset.Ico 1 (m + 1), (m / 2) / 2 ^ k := by
    rw [Nat.factorization_def _ Nat.prime_two]
    refine padicValNat_factorial ?_
    rcases Nat.eq_zero_or_pos (m / 2) with h0 | hpos
    · rw [h0]; simp
    · exact (Nat.log_lt_iff_lt_pow (by norm_num) hpos.ne').mpr hB2
  rw [h1, h2]
  have hsplit : Finset.Ico 1 B = insert 1 (Finset.Ico 2 B) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; simp only [Finset.mem_Ico] at hk
    rw [Nat.div_div_eq_div_mul, ← _root_.pow_succ', show k - 1 + 1 = k by omega]

private lemma o361033_legendre_two (m : ℕ) :
    m.factorial.factorization 2 + (Nat.digits 2 m).sum = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · rw [o361033_fac_two_step m, Nat.digits_def' (by norm_num) hpos, List.sum_cons]
      have hih := ih (m / 2) (Nat.div_lt_self hpos (by norm_num))
      omega

private lemma o361033_digits_two_sum_pos (m : ℕ) (hm : 0 < m) :
    1 ≤ (Nat.digits 2 m).sum := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hq : 0 < m / 2 := by omega
      have := ih (m / 2) (Nat.div_lt_self hm (by norm_num)) hq
      omega
    · omega

private lemma o361033_digits_two_sum_eq_one_iff (m : ℕ) (hm : 0 < m) :
    (Nat.digits 2 m).sum = 1 ↔ ∃ k : ℕ, m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hq : 0 < m / 2 := by omega
      rw [h0, zero_add, ih (m / 2) (Nat.div_lt_self hm (by norm_num)) hq]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [pow_succ]; omega
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k =>
          refine ⟨k, ?_⟩
          rw [pow_succ] at hk
          omega
    · rw [h1]
      constructor
      · intro hsum
        have hq0 : m / 2 = 0 := by
          by_contra hne
          have := o361033_digits_two_sum_pos (m / 2) (Nat.pos_of_ne_zero hne)
          omega
        exact ⟨0, by omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
          simp at hk
          subst hk
          simp
        | succ k =>
          rw [pow_succ] at hk
          omega

private lemma o361033_digits_two_sum_four_mul (n : ℕ) :
    (Nat.digits 2 (4 * n)).sum = (Nat.digits 2 n).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 4 * n), List.sum_cons]
    have h1 : 4 * n % 2 = 0 := by omega
    have h2 : 4 * n / 2 = 2 * n := by omega
    rw [h1, h2, zero_add, Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n), List.sum_cons]
    have h3 : 2 * n % 2 = 0 := by omega
    have h4 : 2 * n / 2 = n := by omega
    rw [h3, h4, zero_add]

private lemma o361033_step_ge5 (n q : ℕ) (hq : 5 ≤ q) :
    n / q + 3 * ((n + 1) / q) ≤ (4 * n) / q := by
  have hq0 : 0 < q := by omega
  set u := n / q
  set r := n % q
  have hnr : n = q * u + r := (Nat.div_add_mod n q).symm
  have hr : r < q := Nat.mod_lt n hq0
  have hdiv4 : (4 * n) / q = 4 * u + (4 * r) / q := by
    rw [hnr, mul_add, show 4 * (q * u) = q * (4 * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq0, add_comm]
  have hdiv1 : (n + 1) / q = u + (r + 1) / q := by
    rw [hnr, add_assoc, add_comm (q * u), Nat.add_mul_div_left _ _ hq0, add_comm]
  rw [hdiv4, hdiv1]
  by_cases htop : r + 1 = q
  · have h1 : (r + 1) / q = 1 := by rw [htop, Nat.div_self hq0]
    have h4 : 3 ≤ (4 * r) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
    omega
  · have h1 : (r + 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, add_zero]
    have h4u : u + 3 * u = 4 * u := by ring
    exact le_trans (le_of_eq h4u) (Nat.le_add_right _ _)

theorem conjecture_1 (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  let num : ℕ := 3 * (4 * n).factorial
  let den : ℕ := n.factorial * (n + 1).factorial ^ 3
  have hnum_ne : num ≠ 0 := by positivity
  have hden_pos : 0 < den := by positivity
  have hv2_num : num.factorization 2 = (4 * n).factorial.factorization 2 := by
    rw [show num = 3 * (4 * n).factorial from rfl,
      Nat.factorization_mul (by norm_num) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h32 : (3 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hv2_den : den.factorization 2 =
      n.factorial.factorization 2 + 3 * (n + 1).factorial.factorization 2 := by
    rw [show den = n.factorial * (n + 1).factorial ^ 3 from rfl,
      Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hleg4n := o361033_legendre_two (4 * n)
  have hlegn := o361033_legendre_two n
  have hlegn1 := o361033_legendre_two (n + 1)
  have hs4n := o361033_digits_two_sum_four_mul n
  have hsn1_pos := o361033_digits_two_sum_pos (n + 1) (by omega)
  have hv2_rel : num.factorization 2 =
      den.factorization 2 + 3 * ((Nat.digits 2 (n + 1)).sum - 1) := by
    omega
  have hden_dvd : den ∣ num := by
    rw [← Nat.factorization_le_iff_dvd hden_pos.ne' hnum_ne]
    intro p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2; omega
      · have : Fact p.Prime := ⟨hp⟩
        rw [show num = 3 * (4 * n).factorial from rfl,
          show den = n.factorial * (n + 1).factorial ^ 3 from rfl,
          Nat.factorization_mul (by norm_num) (Nat.factorial_ne_zero _),
          Nat.factorization_mul (Nat.factorial_ne_zero _) (pow_ne_zero 3 (Nat.factorial_ne_zero _)),
          Nat.factorization_pow]
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        set B : ℕ := 4 * n + 2
        have hB : 4 * n + 1 < p ^ B := lt_of_lt_of_le
          (lt_trans (by omega) Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le B)
        have hfac : ∀ m : ℕ, m ≤ 4 * n + 1 →
            m.factorial.factorization p = ∑ k ∈ Finset.Ico 1 B, m / p ^ k := fun m hm => by
          rw [Nat.factorization_def _ hp]
          refine padicValNat_factorial ?_
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simp [B]
          · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm0.ne').mpr (lt_of_le_of_lt hm hB)
        rw [hfac (4 * n) (by omega), hfac n (by omega), hfac (n + 1) (by omega),
          Finset.mul_sum, ← Finset.sum_add_distrib]
        by_cases hp3 : p = 3
        · subst hp3
          have h3fac : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
          rw [h3fac]
          have hsplit : Finset.Ico 1 B = insert 1 (Finset.Ico 2 B) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have h1 : n / 3 ^ 1 + 3 * ((n + 1) / 3 ^ 1) ≤ 1 + (4 * n) / 3 ^ 1 := by
            rw [pow_one]; omega
          have hrest : ∑ k ∈ Finset.Ico 2 B, (n / 3 ^ k + 3 * ((n + 1) / 3 ^ k)) ≤
              ∑ k ∈ Finset.Ico 2 B, (4 * n) / 3 ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
            have hq9 : 9 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 3) hk2
            exact o361033_step_ge5 n (3 ^ k) (by omega)
          omega
        · have hp5 : 5 ≤ p := by
            have := hp.two_le
            by_contra hlt
            interval_cases p <;> norm_num at hp <;> omega
          have hsum_le : ∑ k ∈ Finset.Ico 1 B, (n / p ^ k + 3 * ((n + 1) / p ^ k)) ≤
              ∑ k ∈ Finset.Ico 1 B, (4 * n) / p ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hq5 : 5 ≤ p ^ k := le_trans hp5 (le_self_pow₀ hp.one_lt.le (by omega))
            exact o361033_step_ge5 n (p ^ k) hq5
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have ha_mul : den * a n = num := Nat.mul_div_cancel' hden_dvd
  have ha_ne : a n ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ha_mul; exact hnum_ne ha_mul.symm
  have hv2_a : (a n).factorization 2 = 3 * ((Nat.digits 2 (n + 1)).sum - 1) := by
    have hmul := congrArg (fun x => x.factorization 2) ha_mul
    rw [Nat.factorization_mul hden_pos.ne' ha_ne] at hmul
    simp only [Finsupp.coe_add, Pi.add_apply] at hmul
    omega
  have hodd_iff : Odd (a n) ↔ (a n).factorization 2 = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd,
      Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two ha_ne]
    omega
  rw [hodd_iff, hv2_a]
  have hzero_iff : 3 * ((Nat.digits 2 (n + 1)).sum - 1) = 0 ↔ (Nat.digits 2 (n + 1)).sum = 1 := by
    omega
  rw [hzero_iff, o361033_digits_two_sum_eq_one_iff (n + 1) (by omega)]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact ⟨k, by omega⟩

end OpenProofs.OeisA361033
