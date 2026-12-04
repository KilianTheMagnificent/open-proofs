import FormalConjectures.OEIS.«108864»

/-!
# Disproof of `OeisA108864.conjecture` (variant, tier b)

Reference: `OpenProofs.Statements.OeisA108864Neg.conjecture_false`, the negation of the open
upstream statement `OeisA108864.conjecture : ∀ n > 58, Even (OeisA108864.a n)`.

Counterexample: `N = 3 * 5 * 7 * 11 * 547 * 1291 = 815634435`.
Since `N` is a squarefree product of six odd primes,
`σ(N) = 4 * 6 * 8 * 12 * 548 * 1292 = 1631268864 = 2 * N - 6`.
Because `N` is deficient (`2 ≤ N` and `∑ d ∈ N.properDivisors, d ≤ N`), the greedy subtraction
in `OeisA108864.perfectDeficiency` subtracts every proper divisor in turn and skips `N` itself,
so `perfectDeficiency N = N - ∑ d ∈ N.properDivisors, d = 6 ≤ 10`, hence `OeisA108864.A N`.
Moreover, at least 59 elements of `OeisA108864.A` lie strictly below `N` (30 powers of two
`2^0, ..., 2^29` and 29 deficient numbers of the form `p * 2^j`), so
`k = Nat.count OeisA108864.A N ≥ 59 > 58` satisfies `OeisA108864.a k = N`, which is odd.
-/

namespace OpenProofs.OeisA108864

private lemma o108864_foldl_range_of_deficient {n : ℕ}
    (hdef : ∑ d ∈ n.properDivisors, d ≤ n) :
    ∀ k ≤ n, (List.range k).foldl (fun m d => if d ∣ n ∧ d ≤ m then m - d else m) n =
      n - ∑ d ∈ (Finset.range k).filter (· ∣ n), d := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_succ_le hk)]
    have hfilt : (Finset.range (k + 1)).filter (· ∣ n) =
        if k ∣ n then insert k ((Finset.range k).filter (· ∣ n))
        else (Finset.range k).filter (· ∣ n) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : k ∉ (Finset.range k).filter (· ∣ n) := by
      simp
    by_cases hkdvd : k ∣ n
    · rw [hfilt, if_pos hkdvd, Finset.sum_insert hnotmem]
      have hsub : insert k ((Finset.range k).filter (· ∣ n)) ⊆ n.properDivisors := by
        intro x hx
        rw [Nat.mem_properDivisors]
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hx
        rcases hx with rfl | ⟨hxlt, hxdvd⟩
        · exact ⟨hkdvd, by omega⟩
        · exact ⟨hxdvd, by omega⟩
      have hsum_le : k + ∑ d ∈ (Finset.range k).filter (· ∣ n), d ≤ n := by
        calc k + ∑ d ∈ (Finset.range k).filter (· ∣ n), d
            = ∑ d ∈ insert k ((Finset.range k).filter (· ∣ n)), d :=
              (Finset.sum_insert (f := fun d => d) hnotmem).symm
          _ ≤ ∑ d ∈ n.properDivisors, d :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          _ ≤ n := hdef
      have hle : k ≤ n - ∑ d ∈ (Finset.range k).filter (· ∣ n), d := by omega
      rw [if_pos ⟨hkdvd, hle⟩]
      omega
    · rw [hfilt, if_neg hkdvd, if_neg (fun h => hkdvd h.1)]

private lemma o108864_perfectDeficiency_of_deficient {n : ℕ} (hn : 2 ≤ n)
    (hdef : ∑ d ∈ n.properDivisors, d ≤ n) :
    OeisA108864.perfectDeficiency n = n - ∑ d ∈ n.properDivisors, d := by
  have hn0 : n ≠ 0 := by omega
  unfold OeisA108864.perfectDeficiency
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    o108864_foldl_range_of_deficient hdef n le_rfl,
    Nat.filter_dvd_eq_properDivisors hn0]
  have h1mem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have h1le : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1mem
  rw [if_neg (fun h => by have := h.2; omega)]

private lemma o108864_sum_divisors_eq_add_self {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
  rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors]

private lemma o108864_mem_A_of_sum_divisors {n : ℕ} (hn : 2 ≤ n)
    (hle : ∑ d ∈ n.divisors, d ≤ 2 * n)
    (hge : 2 * n ≤ ∑ d ∈ n.divisors, d + 10) :
    OeisA108864.A n := by
  have hsum := o108864_sum_divisors_eq_add_self (by omega : n ≠ 0)
  have hdef : ∑ d ∈ n.properDivisors, d ≤ n := by omega
  refine ⟨by omega, ?_⟩
  rw [o108864_perfectDeficiency_of_deficient hn hdef]
  omega

private lemma o108864_sum_divisors_prime {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one, ArithmeticFunction.sigma_one_apply] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  omega

private lemma o108864_sum_divisors_two_pow (j : ℕ) :
    ∑ d ∈ (2 ^ j).divisors, d = 2 ^ (j + 1) - 1 := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    rw [Finset.sum_range_succ, ih, hpow]
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega

private lemma o108864_mem_A_two_pow (j : ℕ) : OeisA108864.A (2 ^ j) := by
  cases j with
  | zero => decide
  | succ j =>
    have h2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    refine o108864_mem_A_of_sum_divisors h2 ?_ ?_
    · rw [o108864_sum_divisors_two_pow, hpow]
      omega
    · rw [o108864_sum_divisors_two_pow, hpow]
      omega

private lemma o108864_mem_A_prime_mul_two_pow {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlo : 2 ^ (j + 1) ≤ p + 1) (hhi : p + 1 ≤ 2 ^ (j + 1) + 10) :
    OeisA108864.A (p * 2 ^ j) := by
  have hcop : p.Coprime (2 ^ j) :=
    (hp.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_right j
  have hsum : ∑ d ∈ (p * 2 ^ j).divisors, d = (p + 1) * (2 ^ (j + 1) - 1) := by
    rw [hcop.sum_divisors_mul, o108864_sum_divisors_prime hp, o108864_sum_divisors_two_pow]
  have h2 : 2 ≤ p * 2 ^ j := by
    have hp2le : 2 ≤ p := hp.two_le
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    nlinarith
  have hpow_ge : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have heq : (p + 1) * (2 ^ (j + 1) - 1) + (p + 1 - 2 ^ (j + 1)) = 2 * (p * 2 ^ j) := by
    zify [hpow_ge, hlo]
    ring
  exact o108864_mem_A_of_sum_divisors h2 (by omega) (by omega)

private lemma o108864_witness_pair {x p j : ℕ} (hx : x = p * 2 ^ j) (hp : p.Prime) (hp2 : p ≠ 2)
    (hlo : 2 ^ (j + 1) ≤ p + 1) (hhi : p + 1 ≤ 2 ^ (j + 1) + 10)
    (hlt : x < 815634435) :
    x < 815634435 ∧ OeisA108864.A x ∧ ∀ k, x ≠ 2 ^ k := by
  subst hx
  refine ⟨hlt, o108864_mem_A_prime_mul_two_pow hp hp2 hlo hhi, fun k hk => ?_⟩
  have hdvd : p ∣ 2 ^ k := ⟨2 ^ j, hk.symm⟩
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

private lemma o108864_mem_A_815634435 : OeisA108864.A 815634435 := by
  have hfac : (815634435 : ℕ) = 3 * (5 * (7 * (11 * (547 * 1291)))) := by norm_num
  have hsum : ∑ d ∈ (815634435 : ℕ).divisors, d = 1631268864 := by
    rw [hfac,
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      o108864_sum_divisors_prime (by norm_num),
      o108864_sum_divisors_prime (by norm_num),
      o108864_sum_divisors_prime (by norm_num),
      o108864_sum_divisors_prime (by norm_num),
      o108864_sum_divisors_prime (by norm_num),
      o108864_sum_divisors_prime (by norm_num)]
  exact o108864_mem_A_of_sum_divisors (by omega) (by omega) (by omega)

private lemma o108864_count_ge_59 : 59 ≤ Nat.count OeisA108864.A 815634435 := by
  rw [Nat.count_eq_card_filter_range]
  let S₁ : Finset ℕ := (Finset.range 30).image (2 ^ ·)
  let S₂ : Finset ℕ :=
    {3, 5, 7, 11, 6, 10, 14, 22, 26, 28, 44, 52, 68, 136, 152, 184, 496, 592, 656,
     2144, 2272, 2336, 8128, 8384, 8768, 32896, 33664, 133376, 527872}
  have hS₁_card : S₁.card = 30 := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)), Finset.card_range]
  have hS₂_card : S₂.card = 29 := by decide
  have hS₁_sub : S₁ ⊆ (Finset.range 815634435).filter OeisA108864.A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, o108864_mem_A_two_pow j⟩
    calc 2 ^ j ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
      _ < 815634435 := by norm_num
  have hS₂_prop : ∀ x ∈ S₂, x < 815634435 ∧ OeisA108864.A x ∧ ∀ k, x ≠ 2 ^ k := by
    intro x hx
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact o108864_witness_pair (p := 3) (j := 0) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 5) (j := 0) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 7) (j := 0) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 11) (j := 0) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 3) (j := 1) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 5) (j := 1) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 7) (j := 1) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 11) (j := 1) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 13) (j := 1) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 7) (j := 2) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 11) (j := 2) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 13) (j := 2) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 17) (j := 2) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 17) (j := 3) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 19) (j := 3) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 23) (j := 3) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 31) (j := 4) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 37) (j := 4) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 41) (j := 4) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 67) (j := 5) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 71) (j := 5) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 73) (j := 5) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 127) (j := 6) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 131) (j := 6) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 137) (j := 6) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 257) (j := 7) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 263) (j := 7) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 521) (j := 8) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact o108864_witness_pair (p := 1031) (j := 9) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hS₂_sub : S₂ ⊆ (Finset.range 815634435).filter OeisA108864.A := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hS₂_prop x hx).1, (hS₂_prop x hx).2.1⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_right]
    intro x hx2 hx1
    rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
    exact (hS₂_prop _ hx2).2.2 j rfl
  have hunion : S₁ ∪ S₂ ⊆ (Finset.range 815634435).filter OeisA108864.A :=
    Finset.union_subset hS₁_sub hS₂_sub
  calc 59 = S₁.card + S₂.card := by omega
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((Finset.range 815634435).filter OeisA108864.A).card := Finset.card_le_card hunion

theorem conjecture_false : ¬ ∀ n > 58, Even (OeisA108864.a n) := by
  intro h
  have hN : OeisA108864.A 815634435 := o108864_mem_A_815634435
  have hcnt : 59 ≤ Nat.count OeisA108864.A 815634435 := o108864_count_ge_59
  have heven : Even (OeisA108864.a (Nat.count OeisA108864.A 815634435)) :=
    h (Nat.count OeisA108864.A 815634435) (by omega)
  have heq : OeisA108864.a (Nat.count OeisA108864.A 815634435) = 815634435 :=
    Nat.nth_count (p := OeisA108864.A) hN
  rw [heq] at heven
  obtain ⟨k, hk⟩ := heven
  omega

end OpenProofs.OeisA108864
