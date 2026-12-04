import OpenProofs.Lib.CarmichaelCertificates

/-! Finite totient certificate: Primes. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace OpenProofs.Lib.Carmichael

theorem ctot_cert_prime_2 : Nat.Prime 2 := by norm_num

theorem ctot_cert_prime_3 : Nat.Prime 3 := by norm_num

theorem ctot_cert_prime_7 : Nat.Prime 7 := by norm_num

theorem ctot_cert_prime_13 : Nat.Prime 13 := by norm_num

theorem ctot_cert_prime_19 : Nat.Prime 19 := by norm_num

theorem ctot_cert_prime_43 : Nat.Prime 43 := by norm_num

theorem ctot_cert_prime_79 : Nat.Prime 79 := by
  apply ctot_lucas_of_factors 79 3 [2, 3, 13]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_127 : Nat.Prime 127 := by
  apply ctot_lucas_of_factors 127 3 [2, 3, 3, 7]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_157 : Nat.Prime 157 := by
  apply ctot_lucas_of_factors 157 5 [2, 3, 2, 13]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_547 : Nat.Prime 547 := by
  apply ctot_lucas_of_factors 547 2 [2, 3, 7, 13]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1093 : Nat.Prime 1093 := by
  apply ctot_lucas_of_factors 1093 5 [2, 3, 2, 7, 13]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2287 : Nat.Prime 2287 := by
  apply ctot_lucas_of_factors 2287 19 [2, 3, 3, 127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3319 : Nat.Prime 3319 := by
  apply ctot_lucas_of_factors 3319 6 [2, 3, 7, 79]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3613 : Nat.Prime 3613 := by
  apply ctot_lucas_of_factors 3613 2 [2, 3, 2, 7, 43]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4903 : Nat.Prime 4903 := by
  apply ctot_lucas_of_factors 4903 3 [2, 3, 19, 43]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5419 : Nat.Prime 5419 := by
  apply ctot_lucas_of_factors 5419 3 [2, 3, 3, 7, 43]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6163 : Nat.Prime 6163 := by
  apply ctot_lucas_of_factors 6163 3 [2, 3, 13, 79]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6637 : Nat.Prime 6637 := by
  apply ctot_lucas_of_factors 6637 2 [2, 3, 2, 7, 79]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6709 : Nat.Prime 6709 := by
  apply ctot_lucas_of_factors 6709 2 [2, 3, 2, 13, 43]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13723 : Nat.Prime 13723 := by
  apply ctot_lucas_of_factors 13723 2 [2, 3, 2287]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14479 : Nat.Prime 14479 := by
  apply ctot_lucas_of_factors 14479 3 [2, 3, 19, 127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_36979 : Nat.Prime 36979 := by
  apply ctot_lucas_of_factors 36979 3 [2, 3, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39829 : Nat.Prime 39829 := by
  apply ctot_lucas_of_factors 39829 6 [2, 3, 2, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40507 : Nat.Prime 40507 := by
  apply ctot_lucas_of_factors 40507 2 [2, 3, 43, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_42667 : Nat.Prime 42667 := by
  apply ctot_lucas_of_factors 42667 7 [2, 3, 13, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45949 : Nat.Prime 45949 := by
  apply ctot_lucas_of_factors 45949 2 [2, 3, 2, 7, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_46957 : Nat.Prime 46957 := by
  apply ctot_lucas_of_factors 46957 5 [2, 3, 2, 7, 13, 43]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_74419 : Nat.Prime 74419 := by
  apply ctot_lucas_of_factors 74419 2 [2, 3, 79, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_81013 : Nat.Prime 81013 := by
  apply ctot_lucas_of_factors 81013 6 [2, 3, 2, 43, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_82339 : Nat.Prime 82339 := by
  apply ctot_lucas_of_factors 82339 2 [2, 3, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_85333 : Nat.Prime 85333 := by
  apply ctot_lucas_of_factors 85333 5 [2, 3, 2, 13, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_86269 : Nat.Prime 86269 := by
  apply ctot_lucas_of_factors 86269 6 [2, 3, 2, 7, 13, 79]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_91813 : Nat.Prime 91813 := by
  apply ctot_lucas_of_factors 91813 2 [2, 3, 2, 7, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_98299 : Nat.Prime 98299 := by
  apply ctot_lucas_of_factors 98299 2 [2, 3, 3, 43, 127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_101347 : Nat.Prime 101347 := by
  apply ctot_lucas_of_factors 101347 2 [2, 3, 7, 19, 127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_170509 : Nat.Prime 170509 := by
  apply ctot_lucas_of_factors 170509 7 [2, 3, 2, 13, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_258847 : Nat.Prime 258847 := by
  apply ctot_lucas_of_factors 258847 3 [2, 3, 7, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_282253 : Nat.Prime 282253 := by
  apply ctot_lucas_of_factors 282253 5 [2, 3, 2, 43, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_303493 : Nat.Prime 303493 := by
  apply ctot_lucas_of_factors 303493 5 [2, 3, 2, 7, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_304039 : Nat.Prime 304039 := by
  apply ctot_lucas_of_factors 304039 3 [2, 3, 3, 7, 19, 127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_518083 : Nat.Prime 518083 := by
  apply ctot_lucas_of_factors 518083 2 [2, 3, 79, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_529933 : Nat.Prime 529933 := by
  apply ctot_lucas_of_factors 529933 2 [2, 3, 2, 13, 43, 79]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_596779 : Nat.Prime 596779 := by
  apply ctot_lucas_of_factors 596779 2 [2, 3, 7, 13, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_617767 : Nat.Prime 617767 := by
  apply ctot_lucas_of_factors 617767 3 [2, 3, 19, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_688087 : Nat.Prime 688087 := by
  apply ctot_lucas_of_factors 688087 5 [2, 3, 3, 7, 43, 127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_893029 : Nat.Prime 893029 := by
  apply ctot_lucas_of_factors 893029 2 [2, 3, 2, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1041853 : Nat.Prime 1041853 := by
  apply ctot_lucas_of_factors 1041853 6 [2, 3, 2, 7, 79, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1193557 : Nat.Prime 1193557 := by
  apply ctot_lucas_of_factors 1193557 6 [2, 3, 2, 7, 13, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1573207 : Nat.Prime 1573207 := by
  apply ctot_lucas_of_factors 1573207 5 [2, 3, 79, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1676827 : Nat.Prime 1676827 := by
  apply ctot_lucas_of_factors 1676827 3 [2, 3, 3, 19, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1834639 : Nat.Prime 1834639 := by
  apply ctot_lucas_of_factors 1834639 3 [2, 3, 13, 43, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1854763 : Nat.Prime 1854763 := by
  apply ctot_lucas_of_factors 1854763 2 [2, 3, 7, 13, 43, 79]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1934869 : Nat.Prime 1934869 := by
  apply ctot_lucas_of_factors 1934869 11 [2, 3, 2, 13, 79, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3623803 : Nat.Prime 3623803 := by
  apply ctot_lucas_of_factors 3623803 2 [2, 3, 7, 13, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3641917 : Nat.Prime 3641917 := by
  apply ctot_lucas_of_factors 3641917 2 [2, 3, 2, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3669277 : Nat.Prime 3669277 := by
  apply ctot_lucas_of_factors 3669277 5 [2, 3, 2, 13, 43, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3735583 : Nat.Prime 3735583 := by
  apply ctot_lucas_of_factors 3735583 3 [2, 3, 43, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3736087 : Nat.Prime 3736087 := by
  apply ctot_lucas_of_factors 3736087 3 [2, 3, 127, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3856147 : Nat.Prime 3856147 := by
  apply ctot_lucas_of_factors 3856147 2 [2, 3, 7, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3944389 : Nat.Prime 3944389 := by
  apply ctot_lucas_of_factors 3944389 2 [2, 3, 2, 7, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4130323 : Nat.Prime 4130323 := by
  apply ctot_lucas_of_factors 4130323 3 [2, 3, 7, 43, 2287]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4324363 : Nat.Prime 4324363 := by
  apply ctot_lucas_of_factors 4324363 5 [2, 3, 7, 19, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4693267 : Nat.Prime 4693267 := by
  apply ctot_lucas_of_factors 4693267 2 [2, 3, 3, 19, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4951819 : Nat.Prime 4951819 := by
  apply ctot_lucas_of_factors 4951819 2 [2, 3, 3, 19, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6772039 : Nat.Prime 6772039 := by
  apply ctot_lucas_of_factors 6772039 6 [2, 3, 7, 13, 79, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6806893 : Nat.Prime 6806893 := by
  apply ctot_lucas_of_factors 6806893 2 [2, 3, 2, 157, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7161379 : Nat.Prime 7161379 := by
  apply ctot_lucas_of_factors 7161379 3 [2, 3, 7, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7207243 : Nat.Prime 7207243 := by
  apply ctot_lucas_of_factors 7207243 2 [2, 3, 7, 157, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7372093 : Nat.Prime 7372093 := by
  apply ctot_lucas_of_factors 7372093 2 [2, 3, 2, 7, 13, 43, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10450807 : Nat.Prime 10450807 := by
  apply ctot_lucas_of_factors 10450807 5 [2, 3, 43, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10621603 : Nat.Prime 10621603 := by
  apply ctot_lucas_of_factors 10621603 5 [2, 3, 3, 43, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11032999 : Nat.Prime 11032999 := by
  apply ctot_lucas_of_factors 11032999 3 [2, 3, 127, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11131927 : Nat.Prime 11131927 := by
  apply ctot_lucas_of_factors 11131927 10 [2, 3, 13, 43, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11208259 : Nat.Prime 11208259 := by
  apply ctot_lucas_of_factors 11208259 2 [2, 3, 3, 127, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11554243 : Nat.Prime 11554243 := by
  apply ctot_lucas_of_factors 11554243 3 [2, 3, 7, 19, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11737783 : Nat.Prime 11737783 := by
  apply ctot_lucas_of_factors 11737783 3 [2, 3, 3, 7, 19, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12118003 : Nat.Prime 12118003 := by
  apply ctot_lucas_of_factors 12118003 5 [2, 3, 13, 43, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12198859 : Nat.Prime 12198859 := by
  apply ctot_lucas_of_factors 12198859 3 [2, 3, 7, 127, 2287]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13384879 : Nat.Prime 13384879 := by
  apply ctot_lucas_of_factors 13384879 3 [2, 3, 13, 157, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13470133 : Nat.Prime 13470133 := by
  apply ctot_lucas_of_factors 13470133 7 [2, 3, 2, 13, 79, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13544077 : Nat.Prime 13544077 := by
  apply ctot_lucas_of_factors 13544077 2 [2, 3, 2, 7, 13, 79, 157]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14322757 : Nat.Prime 14322757 := by
  apply ctot_lucas_of_factors 14322757 2 [2, 3, 2, 7, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14322829 : Nat.Prime 14322829 := by
  apply ctot_lucas_of_factors 14322829 6 [2, 3, 2, 13, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19200319 : Nat.Prime 19200319 := by
  apply ctot_lucas_of_factors 19200319 6 [2, 3, 79, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20224159 : Nat.Prime 20224159 := by
  apply ctot_lucas_of_factors 20224159 3 [2, 3, 79, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20451679 : Nat.Prime 20451679 := by
  apply ctot_lucas_of_factors 20451679 15 [2, 3, 13, 79, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21759487 : Nat.Prime 21759487 := by
  apply ctot_lucas_of_factors 21759487 3 [2, 3, 7, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21785917 : Nat.Prime 21785917 := by
  apply ctot_lucas_of_factors 21785917 2 [2, 3, 2, 547, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22018939 : Nat.Prime 22018939 := by
  apply ctot_lucas_of_factors 22018939 2 [2, 3, 547, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22021567 : Nat.Prime 22021567 := by
  apply ctot_lucas_of_factors 22021567 3 [2, 3, 7, 79, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22277527 : Nat.Prime 22277527 := by
  apply ctot_lucas_of_factors 22277527 3 [2, 3, 43, 79, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22297909 : Nat.Prime 22297909 := by
  apply ctot_lucas_of_factors 22297909 10 [2, 3, 2, 43, 79, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23709253 : Nat.Prime 23709253 := by
  apply ctot_lucas_of_factors 23709253 2 [2, 3, 2, 7, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23715733 : Nat.Prime 23715733 := by
  apply ctot_lucas_of_factors 23715733 2 [2, 3, 2, 547, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25064719 : Nat.Prime 25064719 := by
  apply ctot_lucas_of_factors 25064719 3 [2, 3, 7, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25110583 : Nat.Prime 25110583 := by
  apply ctot_lucas_of_factors 25110583 10 [2, 3, 7, 547, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26152603 : Nat.Prime 26152603 := by
  apply ctot_lucas_of_factors 26152603 17 [2, 3, 7, 127, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26563939 : Nat.Prime 26563939 := by
  apply ctot_lucas_of_factors 26563939 3 [2, 3, 19, 43, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_28159603 : Nat.Prime 28159603 := by
  apply ctot_lucas_of_factors 28159603 2 [2, 3, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_33632623 : Nat.Prime 33632623 := by
  apply ctot_lucas_of_factors 33632623 3 [2, 3, 3, 19, 43, 2287]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_34660447 : Nat.Prime 34660447 := by
  apply ctot_lucas_of_factors 34660447 3 [2, 3, 19, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40706647 : Nat.Prime 40706647 := by
  apply ctot_lucas_of_factors 40706647 7 [2, 3, 79, 157, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43518973 : Nat.Prime 43518973 := by
  apply ctot_lucas_of_factors 43518973 17 [2, 3, 2, 7, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44031469 : Nat.Prime 44031469 := by
  apply ctot_lucas_of_factors 44031469 6 [2, 3, 2, 13, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44031829 : Nat.Prime 44031829 := by
  apply ctot_lucas_of_factors 44031829 2 [2, 3, 2, 43, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44043133 : Nat.Prime 44043133 := by
  apply ctot_lucas_of_factors 44043133 5 [2, 3, 2, 7, 79, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44239147 : Nat.Prime 44239147 := by
  apply ctot_lucas_of_factors 44239147 26 [2, 3, 7, 157, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44520997 : Nat.Prime 44520997 := by
  apply ctot_lucas_of_factors 44520997 2 [2, 3, 2, 13, 43, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44555053 : Nat.Prime 44555053 := by
  apply ctot_lucas_of_factors 44555053 2 [2, 3, 2, 43, 79, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47145463 : Nat.Prime 47145463 := by
  apply ctot_lucas_of_factors 47145463 6 [2, 3, 7, 13, 79, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47344909 : Nat.Prime 47344909 := by
  apply ctot_lucas_of_factors 47344909 2 [2, 3, 2, 13, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_50129899 : Nat.Prime 50129899 := by
  apply ctot_lucas_of_factors 50129899 2 [2, 3, 7, 13, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_50176309 : Nat.Prime 50176309 := by
  apply ctot_lucas_of_factors 50176309 10 [2, 3, 2, 7, 13, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_72708019 : Nat.Prime 72708019 := by
  apply ctot_lucas_of_factors 72708019 2 [2, 3, 12118003]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_12118003
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73640167 : Nat.Prime 73640167 := by
  apply ctot_lucas_of_factors 73640167 3 [2, 3, 43, 79, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_75472099 : Nat.Prime 75472099 := by
  apply ctot_lucas_of_factors 75472099 2 [2, 3, 13, 157, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_75952813 : Nat.Prime 75952813 := by
  apply ctot_lucas_of_factors 75952813 5 [2, 3, 2, 13, 79, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_76314247 : Nat.Prime 76314247 := by
  apply ctot_lucas_of_factors 76314247 3 [2, 3, 157, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_78442579 : Nat.Prime 78442579 := by
  apply ctot_lucas_of_factors 78442579 2 [2, 3, 3, 43, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_78442603 : Nat.Prime 78442603 := by
  apply ctot_lucas_of_factors 78442603 2 [2, 3, 7, 19, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_78447223 : Nat.Prime 78447223 := by
  apply ctot_lucas_of_factors 78447223 5 [2, 3, 3, 7, 43, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_78456283 : Nat.Prime 78456283 := by
  apply ctot_lucas_of_factors 78456283 3 [2, 3, 19, 127, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_81794389 : Nat.Prime 81794389 := by
  apply ctot_lucas_of_factors 81794389 6 [2, 3, 2, 13, 79, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_82669549 : Nat.Prime 82669549 := by
  apply ctot_lucas_of_factors 82669549 2 [2, 3, 2, 13, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_86714839 : Nat.Prime 86714839 := by
  apply ctot_lucas_of_factors 86714839 3 [2, 3, 3, 7, 127, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_88478293 : Nat.Prime 88478293 := by
  apply ctot_lucas_of_factors 88478293 2 [2, 3, 2, 7, 157, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_93183637 : Nat.Prime 93183637 := by
  apply ctot_lucas_of_factors 93183637 6 [2, 3, 2, 7, 13, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_134402227 : Nat.Prime 134402227 := by
  apply ctot_lucas_of_factors 134402227 2 [2, 3, 7, 79, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_135860479 : Nat.Prime 135860479 := by
  apply ctot_lucas_of_factors 135860479 3 [2, 3, 13, 43, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_141569107 : Nat.Prime 141569107 := by
  apply ctot_lucas_of_factors 141569107 3 [2, 3, 7, 79, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_141588763 : Nat.Prime 141588763 := by
  apply ctot_lucas_of_factors 141588763 2 [2, 3, 7, 547, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_146309479 : Nat.Prime 146309479 := by
  apply ctot_lucas_of_factors 146309479 7 [2, 3, 7, 43, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_154132567 : Nat.Prime 154132567 := by
  apply ctot_lucas_of_factors 154132567 3 [2, 3, 7, 547, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_155803327 : Nat.Prime 155803327 := by
  apply ctot_lucas_of_factors 155803327 3 [2, 3, 7, 79, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_155843143 : Nat.Prime 155843143 := by
  apply ctot_lucas_of_factors 155843143 5 [2, 3, 7, 13, 79, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_157513903 : Nat.Prime 157513903 := by
  apply ctot_lucas_of_factors 157513903 6 [2, 3, 7, 13, 43, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_162528997 : Nat.Prime 162528997 := by
  apply ctot_lucas_of_factors 162528997 2 [2, 3, 2, 7, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_168241543 : Nat.Prime 168241543 := by
  apply ctot_lucas_of_factors 168241543 3 [2, 3, 7, 19, 43, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_186194893 : Nat.Prime 186194893 := by
  apply ctot_lucas_of_factors 186194893 5 [2, 3, 2, 13, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_187388293 : Nat.Prime 187388293 := by
  apply ctot_lucas_of_factors 187388293 5 [2, 3, 2, 7, 13, 157, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_201810439 : Nat.Prime 201810439 := by
  apply ctot_lucas_of_factors 201810439 3 [2, 3, 3, 19, 43, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_219595447 : Nat.Prime 219595447 := by
  apply ctot_lucas_of_factors 219595447 3 [2, 3, 3, 7, 127, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_231679243 : Nat.Prime 231679243 := by
  apply ctot_lucas_of_factors 231679243 3 [2, 3, 3, 127, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_231692959 : Nat.Prime 231692959 := by
  apply ctot_lucas_of_factors 231692959 6 [2, 3, 3, 7, 127, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_244243159 : Nat.Prime 244243159 := by
  apply ctot_lucas_of_factors 244243159 3 [2, 3, 547, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_246922243 : Nat.Prime 246922243 := by
  apply ctot_lucas_of_factors 246922243 7 [2, 3, 7, 79, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_265884667 : Nat.Prime 265884667 := by
  apply ctot_lucas_of_factors 265884667 2 [2, 3, 547, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_267330319 : Nat.Prime 267330319 := by
  apply ctot_lucas_of_factors 267330319 6 [2, 3, 44555053]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_44555053
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_270550669 : Nat.Prime 270550669 := by
  apply ctot_lucas_of_factors 270550669 2 [2, 3, 2, 43, 79, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_283137739 : Nat.Prime 283137739 := by
  apply ctot_lucas_of_factors 283137739 2 [2, 3, 13, 79, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_284425639 : Nat.Prime 284425639 := by
  apply ctot_lucas_of_factors 284425639 3 [2, 3, 7, 6772039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6772039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_284588797 : Nat.Prime 284588797 := by
  apply ctot_lucas_of_factors 284588797 7 [2, 3, 2, 23715733]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_23715733
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_284946523 : Nat.Prime 284946523 := by
  apply ctot_lucas_of_factors 284946523 3 [2, 3, 7, 79, 157, 547]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_285889507 : Nat.Prime 285889507 := by
  apply ctot_lucas_of_factors 285889507 2 [2, 3, 7, 6806893]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6806893
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_289346227 : Nat.Prime 289346227 := by
  apply ctot_lucas_of_factors 289346227 5 [2, 3, 13, 43, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_292618957 : Nat.Prime 292618957 := by
  apply ctot_lucas_of_factors 292618957 5 [2, 3, 2, 7, 43, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_301326997 : Nat.Prime 301326997 := by
  apply ctot_lucas_of_factors 301326997 19 [2, 3, 2, 25110583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_25110583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_308219269 : Nat.Prime 308219269 := by
  apply ctot_lucas_of_factors 308219269 2 [2, 3, 2, 7, 3669277]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3669277
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_308220277 : Nat.Prime 308220277 := by
  apply ctot_lucas_of_factors 308220277 6 [2, 3, 2, 7, 13, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_308222797 : Nat.Prime 308222797 := by
  apply ctot_lucas_of_factors 308222797 2 [2, 3, 2, 7, 43, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_308225893 : Nat.Prime 308225893 := by
  apply ctot_lucas_of_factors 308225893 11 [2, 3, 2, 13, 43, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_309634459 : Nat.Prime 309634459 := by
  apply ctot_lucas_of_factors 309634459 2 [2, 3, 7, 157, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_449647819 : Nat.Prime 449647819 := by
  apply ctot_lucas_of_factors 449647819 2 [2, 3, 43, 127, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_463385959 : Nat.Prime 463385959 := by
  apply ctot_lucas_of_factors 463385959 6 [2, 3, 7, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_488039803 : Nat.Prime 488039803 := by
  apply ctot_lucas_of_factors 488039803 2 [2, 3, 1093, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_492986887 : Nat.Prime 492986887 := by
  apply ctot_lucas_of_factors 492986887 3 [2, 3, 7, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_499270363 : Nat.Prime 499270363 := by
  apply ctot_lucas_of_factors 499270363 3 [2, 3, 79, 157, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_524326867 : Nat.Prime 524326867 := by
  apply ctot_lucas_of_factors 524326867 3 [2, 3, 7, 127, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_525420403 : Nat.Prime 525420403 := by
  apply ctot_lucas_of_factors 525420403 5 [2, 3, 13, 1093, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_531289813 : Nat.Prime 531289813 := by
  apply ctot_lucas_of_factors 531289813 6 [2, 3, 2, 1093, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_532676863 : Nat.Prime 532676863 := by
  apply ctot_lucas_of_factors 532676863 5 [2, 3, 3, 43, 127, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_534331597 : Nat.Prime 534331597 := by
  apply ctot_lucas_of_factors 534331597 2 [2, 3, 2, 6637, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_535032439 : Nat.Prime 535032439 := by
  apply ctot_lucas_of_factors 535032439 3 [2, 3, 19, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_537596149 : Nat.Prime 537596149 := by
  apply ctot_lucas_of_factors 537596149 6 [2, 3, 2, 43, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_537744469 : Nat.Prime 537744469 := by
  apply ctot_lucas_of_factors 537744469 2 [2, 3, 2, 79, 157, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_540584899 : Nat.Prime 540584899 := by
  apply ctot_lucas_of_factors 540584899 3 [2, 3, 7, 127, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_562685803 : Nat.Prime 562685803 := by
  apply ctot_lucas_of_factors 562685803 20 [2, 3, 7, 157, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_564507367 : Nat.Prime 564507367 := by
  apply ctot_lucas_of_factors 564507367 3 [2, 3, 19, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_565748863 : Nat.Prime 565748863 := by
  apply ctot_lucas_of_factors 565748863 6 [2, 3, 7, 79, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_565830799 : Nat.Prime 565830799 := by
  apply ctot_lucas_of_factors 565830799 3 [2, 3, 13, 1093, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_568857787 : Nat.Prime 568857787 := by
  apply ctot_lucas_of_factors 568857787 2 [2, 3, 7, 157, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_571969087 : Nat.Prime 571969087 := by
  apply ctot_lucas_of_factors 571969087 6 [2, 3, 13, 1093, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_578686837 : Nat.Prime 578686837 := by
  apply ctot_lucas_of_factors 578686837 15 [2, 3, 2, 7, 13, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_578692453 : Nat.Prime 578692453 := by
  apply ctot_lucas_of_factors 578692453 2 [2, 3, 2, 13, 43, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_578698069 : Nat.Prime 578698069 := by
  apply ctot_lucas_of_factors 578698069 6 [2, 3, 2, 13, 79, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_579215677 : Nat.Prime 579215677 := by
  apply ctot_lucas_of_factors 579215677 2 [2, 3, 2, 13, 43, 79, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_602660533 : Nat.Prime 602660533 := by
  apply ctot_lucas_of_factors 602660533 2 [2, 3, 2, 547, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_605408413 : Nat.Prime 605408413 := by
  apply ctot_lucas_of_factors 605408413 2 [2, 3, 2, 7, 7207243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_7207243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_605414923 : Nat.Prime 605414923 := by
  apply ctot_lucas_of_factors 605414923 2 [2, 3, 7, 157, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_605975413 : Nat.Prime 605975413 := by
  apply ctot_lucas_of_factors 605975413 2 [2, 3, 2, 7, 157, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_619268917 : Nat.Prime 619268917 := by
  apply ctot_lucas_of_factors 619268917 2 [2, 3, 2, 7, 157, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_628880887 : Nat.Prime 628880887 := by
  apply ctot_lucas_of_factors 628880887 3 [2, 3, 3, 19, 127, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_651682123 : Nat.Prime 651682123 := by
  apply ctot_lucas_of_factors 651682123 2 [2, 3, 7, 13, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_924935227 : Nat.Prime 924935227 := by
  apply ctot_lucas_of_factors 924935227 3 [2, 3, 3613, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_930607819 : Nat.Prime 930607819 := by
  apply ctot_lucas_of_factors 930607819 2 [2, 3, 7, 547, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_941075899 : Nat.Prime 941075899 := by
  apply ctot_lucas_of_factors 941075899 10 [2, 3, 7, 43, 157, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_947070013 : Nat.Prime 947070013 := by
  apply ctot_lucas_of_factors 947070013 2 [2, 3, 2, 7, 43, 79, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_963910447 : Nat.Prime 963910447 := by
  apply ctot_lucas_of_factors 963910447 3 [2, 3, 43, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_987824533 : Nat.Prime 987824533 := by
  apply ctot_lucas_of_factors 987824533 2 [2, 3, 2, 79, 157, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1007138203 : Nat.Prime 1007138203 := by
  apply ctot_lucas_of_factors 1007138203 11 [2, 3, 7, 3613, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1079065807 : Nat.Prime 1079065807 := by
  apply ctot_lucas_of_factors 1079065807 7 [2, 3, 7, 13, 547, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1098409327 : Nat.Prime 1098409327 := by
  apply ctot_lucas_of_factors 1098409327 3 [2, 3, 7, 26152603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_26152603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1118198023 : Nat.Prime 1118198023 := by
  apply ctot_lucas_of_factors 1118198023 3 [2, 3, 1093, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1124561887 : Nat.Prime 1124561887 := by
  apply ctot_lucas_of_factors 1124561887 5 [2, 3, 7, 43, 127, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1137703477 : Nat.Prime 1137703477 := by
  apply ctot_lucas_of_factors 1137703477 5 [2, 3, 2, 7, 13, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1137873829 : Nat.Prime 1137873829 := by
  apply ctot_lucas_of_factors 1137873829 2 [2, 3, 2, 7, 13, 157, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1204219309 : Nat.Prime 1204219309 := by
  apply ctot_lucas_of_factors 1204219309 10 [2, 3, 2, 1093, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1210862743 : Nat.Prime 1210862743 := by
  apply ctot_lucas_of_factors 1210862743 6 [2, 3, 19, 10621603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_10621603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1277741527 : Nat.Prime 1277741527 := by
  apply ctot_lucas_of_factors 1277741527 5 [2, 3, 19, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1338321979 : Nat.Prime 1338321979 := by
  apply ctot_lucas_of_factors 1338321979 3 [2, 3, 3, 7, 10621603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_10621603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1390765867 : Nat.Prime 1390765867 := by
  apply ctot_lucas_of_factors 1390765867 5 [2, 3, 7, 2287, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1455834619 : Nat.Prime 1455834619 := by
  apply ctot_lucas_of_factors 1455834619 3 [2, 3, 3, 7, 11554243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_11554243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1560867103 : Nat.Prime 1560867103 := by
  apply ctot_lucas_of_factors 1560867103 5 [2, 3, 3, 86714839]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_86714839
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1573652683 : Nat.Prime 1573652683 := by
  apply ctot_lucas_of_factors 1573652683 2 [2, 3, 3, 7, 43, 127, 2287]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1613292883 : Nat.Prime 1613292883 := by
  apply ctot_lucas_of_factors 1613292883 2 [2, 3, 3319, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1613312797 : Nat.Prime 1613312797 := by
  apply ctot_lucas_of_factors 1613312797 2 [2, 3, 2, 3319, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1651206967 : Nat.Prime 1651206967 := by
  apply ctot_lucas_of_factors 1651206967 5 [2, 3, 43, 79, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1728269503 : Nat.Prime 1728269503 := by
  apply ctot_lucas_of_factors 1728269503 5 [2, 3, 43, 157, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1736375947 : Nat.Prime 1736375947 := by
  apply ctot_lucas_of_factors 1736375947 3 [2, 3, 6163, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1736839339 : Nat.Prime 1736839339 := by
  apply ctot_lucas_of_factors 1736839339 7 [2, 3, 13, 3319, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1739519077 : Nat.Prime 1739519077 := by
  apply ctot_lucas_of_factors 1739519077 2 [2, 3, 2, 43, 547, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1758334759 : Nat.Prime 1758334759 := by
  apply ctot_lucas_of_factors 1758334759 3 [2, 3, 43, 79, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1758844309 : Nat.Prime 1758844309 := by
  apply ctot_lucas_of_factors 1758844309 2 [2, 3, 2, 13, 43, 79, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1822646599 : Nat.Prime 1822646599 := by
  apply ctot_lucas_of_factors 1822646599 3 [2, 3, 157, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1830056773 : Nat.Prime 1830056773 := by
  apply ctot_lucas_of_factors 1830056773 5 [2, 3, 2, 3319, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1840398379 : Nat.Prime 1840398379 := by
  apply ctot_lucas_of_factors 1840398379 3 [2, 3, 7, 13, 79, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1861176283 : Nat.Prime 1861176283 := by
  apply ctot_lucas_of_factors 1861176283 2 [2, 3, 7, 157, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1870123867 : Nat.Prime 1870123867 := by
  apply ctot_lucas_of_factors 1870123867 3 [2, 3, 13, 79, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1870160587 : Nat.Prime 1870160587 := by
  apply ctot_lucas_of_factors 1870160587 2 [2, 3, 7, 6637, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1871876173 : Nat.Prime 1871876173 := by
  apply ctot_lucas_of_factors 1871876173 2 [2, 3, 2, 43, 1093, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1873065037 : Nat.Prime 1873065037 := by
  apply ctot_lucas_of_factors 1873065037 5 [2, 3, 2, 43, 79, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1881586519 : Nat.Prime 1881586519 := by
  apply ctot_lucas_of_factors 1881586519 13 [2, 3, 7, 43, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1960463317 : Nat.Prime 1960463317 := by
  apply ctot_lucas_of_factors 1960463317 2 [2, 3, 2, 7, 547, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1980706183 : Nat.Prime 1980706183 := by
  apply ctot_lucas_of_factors 1980706183 3 [2, 3, 7, 13, 1093, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1982518357 : Nat.Prime 1982518357 := by
  apply ctot_lucas_of_factors 1982518357 19 [2, 3, 2, 7, 13, 547, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2035867693 : Nat.Prime 2035867693 := by
  apply ctot_lucas_of_factors 2035867693 2 [2, 3, 2, 3613, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2036127829 : Nat.Prime 2036127829 := by
  apply ctot_lucas_of_factors 2036127829 6 [2, 3, 2, 7, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2101352917 : Nat.Prime 2101352917 := by
  apply ctot_lucas_of_factors 2101352917 2 [2, 3, 2, 13, 79, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2112876949 : Nat.Prime 2112876949 := by
  apply ctot_lucas_of_factors 2112876949 14 [2, 3, 2, 7, 13, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2981397427 : Nat.Prime 2981397427 := by
  apply ctot_lucas_of_factors 2981397427 7 [2, 3, 7, 19, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3014449927 : Nat.Prime 3014449927 := by
  apply ctot_lucas_of_factors 3014449927 3 [2, 3, 79, 157, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3196870003 : Nat.Prime 3196870003 := by
  apply ctot_lucas_of_factors 3196870003 2 [2, 3, 3, 43, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3278780359 : Nat.Prime 3278780359 := by
  apply ctot_lucas_of_factors 3278780359 12 [2, 3, 7, 43, 547, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3281512579 : Nat.Prime 3281512579 := by
  apply ctot_lucas_of_factors 3281512579 2 [2, 3, 43, 157, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3295169179 : Nat.Prime 3295169179 := by
  apply ctot_lucas_of_factors 3295169179 3 [2, 3, 7, 127, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3373620127 : Nat.Prime 3373620127 := by
  apply ctot_lucas_of_factors 3373620127 3 [2, 3, 19, 43, 127, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3419358277 : Nat.Prime 3419358277 := by
  apply ctot_lucas_of_factors 3419358277 2 [2, 3, 2, 284946523]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_284946523
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3419404213 : Nat.Prime 3419404213 := by
  apply ctot_lucas_of_factors 3419404213 2 [2, 3, 2, 7, 547, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3450653467 : Nat.Prime 3450653467 := by
  apply ctot_lucas_of_factors 3450653467 2 [2, 3, 13, 44239147]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_44239147
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3475294063 : Nat.Prime 3475294063 := by
  apply ctot_lucas_of_factors 3475294063 3 [2, 3, 579215677]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_579215677
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3475294213 : Nat.Prime 3475294213 := by
  apply ctot_lucas_of_factors 3475294213 2 [2, 3, 2, 13, 22277527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_22277527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3475314439 : Nat.Prime 3475314439 := by
  apply ctot_lucas_of_factors 3475314439 7 [2, 3, 43, 79, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3494457877 : Nat.Prime 3494457877 := by
  apply ctot_lucas_of_factors 3494457877 6 [2, 3, 2, 7, 13, 79, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3516635389 : Nat.Prime 3516635389 := by
  apply ctot_lucas_of_factors 3516635389 10 [2, 3, 2, 7, 79, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3516669517 : Nat.Prime 3516669517 := by
  apply ctot_lucas_of_factors 3516669517 6 [2, 3, 2, 43, 79, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3555313789 : Nat.Prime 3555313789 := by
  apply ctot_lucas_of_factors 3555313789 6 [2, 3, 2, 13, 43, 79, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3659562157 : Nat.Prime 3659562157 := by
  apply ctot_lucas_of_factors 3659562157 2 [2, 3, 2, 6637, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3677352199 : Nat.Prime 3677352199 := by
  apply ctot_lucas_of_factors 3677352199 3 [2, 3, 13, 79, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3699654349 : Nat.Prime 3699654349 := by
  apply ctot_lucas_of_factors 3699654349 11 [2, 3, 2, 13, 23715733]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_23715733
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3716575279 : Nat.Prime 3716575279 := by
  apply ctot_lucas_of_factors 3716575279 6 [2, 3, 13, 157, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3718982779 : Nat.Prime 3718982779 := by
  apply ctot_lucas_of_factors 3718982779 2 [2, 3, 7, 1093, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3740799037 : Nat.Prime 3740799037 := by
  apply ctot_lucas_of_factors 3740799037 2 [2, 3, 2, 13, 3613, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3742624453 : Nat.Prime 3742624453 := by
  apply ctot_lucas_of_factors 3742624453 5 [2, 3, 2, 7, 44555053]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_44555053
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3833224579 : Nat.Prime 3833224579 := by
  apply ctot_lucas_of_factors 3833224579 2 [2, 3, 3, 19, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3935160727 : Nat.Prime 3935160727 := by
  apply ctot_lucas_of_factors 3935160727 5 [2, 3, 7, 157, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3951551563 : Nat.Prime 3951551563 := by
  apply ctot_lucas_of_factors 3951551563 2 [2, 3, 7, 19, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3954447127 : Nat.Prime 3954447127 := by
  apply ctot_lucas_of_factors 3954447127 5 [2, 3, 3, 7, 2287, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3960218893 : Nat.Prime 3960218893 := by
  apply ctot_lucas_of_factors 3960218893 2 [2, 3, 2, 7, 47145463]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_47145463
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4006896349 : Nat.Prime 4006896349 := by
  apply ctot_lucas_of_factors 4006896349 2 [2, 3, 2, 7, 13, 43, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4007446717 : Nat.Prime 4007446717 := by
  apply ctot_lucas_of_factors 4007446717 2 [2, 3, 2, 7, 13, 547, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4010518669 : Nat.Prime 4010518669 := by
  apply ctot_lucas_of_factors 4010518669 2 [2, 3, 2, 13, 43, 547, 1093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4269518767 : Nat.Prime 4269518767 := by
  apply ctot_lucas_of_factors 4269518767 3 [2, 3, 3, 19, 127, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4367216323 : Nat.Prime 4367216323 := by
  apply ctot_lucas_of_factors 4367216323 5 [2, 3, 3, 7, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_4865232079 : Nat.Prime 4865232079 := by
  apply ctot_lucas_of_factors 4865232079 13 [2, 3, 3, 7, 127, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5744930119 : Nat.Prime 5744930119 := by
  apply ctot_lucas_of_factors 5744930119 3 [2, 3, 43, 3319, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5752860523 : Nat.Prime 5752860523 := by
  apply ctot_lucas_of_factors 5752860523 2 [2, 3, 43, 22297909]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_22297909
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5783462683 : Nat.Prime 5783462683 := by
  apply ctot_lucas_of_factors 5783462683 3 [2, 3, 963910447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_963910447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6089163523 : Nat.Prime 6089163523 := by
  apply ctot_lucas_of_factors 6089163523 2 [2, 3, 13, 43, 547, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6185774029 : Nat.Prime 6185774029 := by
  apply ctot_lucas_of_factors 6185774029 2 [2, 3, 2, 7, 73640167]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_73640167
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6344444419 : Nat.Prime 6344444419 := by
  apply ctot_lucas_of_factors 6344444419 2 [2, 3, 13, 157, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6384843043 : Nat.Prime 6384843043 := by
  apply ctot_lucas_of_factors 6384843043 2 [2, 3, 79, 13470133]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_13470133
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6384854893 : Nat.Prime 6384854893 := by
  apply ctot_lucas_of_factors 6384854893 2 [2, 3, 2, 13, 79, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6452933629 : Nat.Prime 6452933629 := by
  apply ctot_lucas_of_factors 6452933629 10 [2, 3, 2, 537744469]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_537744469
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6484480423 : Nat.Prime 6484480423 := by
  apply ctot_lucas_of_factors 6484480423 3 [2, 3, 7, 547, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6490514707 : Nat.Prime 6490514707 := by
  apply ctot_lucas_of_factors 6490514707 12 [2, 3, 13, 79, 157, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6490600429 : Nat.Prime 6490600429 := by
  apply ctot_lucas_of_factors 6490600429 22 [2, 3, 2, 13, 43, 157, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6545412007 : Nat.Prime 6545412007 := by
  apply ctot_lucas_of_factors 6545412007 6 [2, 3, 7, 155843143]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_155843143
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6557560717 : Nat.Prime 6557560717 := by
  apply ctot_lucas_of_factors 6557560717 2 [2, 3, 2, 7, 43, 547, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6616429639 : Nat.Prime 6616429639 := by
  apply ctot_lucas_of_factors 6616429639 3 [2, 3, 7, 13, 12118003]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_12118003
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6626716069 : Nat.Prime 6626716069 := by
  apply ctot_lucas_of_factors 6626716069 2 [2, 3, 2, 7, 43, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6699403957 : Nat.Prime 6699403957 := by
  apply ctot_lucas_of_factors 6699403957 2 [2, 3, 2, 7, 43, 1854763]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1854763
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6790009399 : Nat.Prime 6790009399 := by
  apply ctot_lucas_of_factors 6790009399 3 [2, 3, 6637, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6795176629 : Nat.Prime 6795176629 := by
  apply ctot_lucas_of_factors 6795176629 2 [2, 3, 2, 1093, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6796261453 : Nat.Prime 6796261453 := by
  apply ctot_lucas_of_factors 6796261453 5 [2, 3, 2, 6637, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6834524629 : Nat.Prime 6834524629 := by
  apply ctot_lucas_of_factors 6834524629 2 [2, 3, 2, 157, 1093, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6839747077 : Nat.Prime 6839747077 := by
  apply ctot_lucas_of_factors 6839747077 2 [2, 3, 2, 157, 547, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6906682303 : Nat.Prime 6906682303 := by
  apply ctot_lucas_of_factors 6906682303 3 [2, 3, 13, 1093, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6913001317 : Nat.Prime 6913001317 := by
  apply ctot_lucas_of_factors 6913001317 2 [2, 3, 2, 13, 547, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6950628877 : Nat.Prime 6950628877 := by
  apply ctot_lucas_of_factors 6950628877 2 [2, 3, 2, 43, 79, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6988746829 : Nat.Prime 6988746829 := by
  apply ctot_lucas_of_factors 6988746829 2 [2, 3, 2, 7, 43, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6989785069 : Nat.Prime 6989785069 := by
  apply ctot_lucas_of_factors 6989785069 6 [2, 3, 2, 7, 79, 157, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7266746107 : Nat.Prime 7266746107 := by
  apply ctot_lucas_of_factors 7266746107 3 [2, 3, 3, 4903, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7354735207 : Nat.Prime 7354735207 := by
  apply ctot_lucas_of_factors 7354735207 5 [2, 3, 7, 13, 79, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7361506309 : Nat.Prime 7361506309 := by
  apply ctot_lucas_of_factors 7361506309 6 [2, 3, 2, 13, 547, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7431228877 : Nat.Prime 7431228877 := by
  apply ctot_lucas_of_factors 7431228877 2 [2, 3, 2, 157, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7433127157 : Nat.Prime 7433127157 := by
  apply ctot_lucas_of_factors 7433127157 15 [2, 3, 2, 7, 13, 6806893]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6806893
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7459363339 : Nat.Prime 7459363339 := by
  apply ctot_lucas_of_factors 7459363339 2 [2, 3, 7, 43, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7666449163 : Nat.Prime 7666449163 := by
  apply ctot_lucas_of_factors 7666449163 2 [2, 3, 1277741527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1277741527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7809799579 : Nat.Prime 7809799579 := by
  apply ctot_lucas_of_factors 7809799579 10 [2, 3, 7, 43, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7834672093 : Nat.Prime 7834672093 := by
  apply ctot_lucas_of_factors 7834672093 2 [2, 3, 2, 13, 1093, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7870321453 : Nat.Prime 7870321453 := by
  apply ctot_lucas_of_factors 7870321453 2 [2, 3, 2, 7, 157, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7877680357 : Nat.Prime 7877680357 := by
  apply ctot_lucas_of_factors 7877680357 2 [2, 3, 2, 7, 13, 157, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7920529429 : Nat.Prime 7920529429 := by
  apply ctot_lucas_of_factors 7920529429 6 [2, 3, 2, 7, 1093, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7921631173 : Nat.Prime 7921631173 := by
  apply ctot_lucas_of_factors 7921631173 2 [2, 3, 2, 7, 13, 1093, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8006544157 : Nat.Prime 8006544157 := by
  apply ctot_lucas_of_factors 8006544157 2 [2, 3, 2, 13, 1093, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8092921219 : Nat.Prime 8092921219 := by
  apply ctot_lucas_of_factors 8092921219 3 [2, 3, 19, 4903, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8093661487 : Nat.Prime 8093661487 := by
  apply ctot_lucas_of_factors 8093661487 3 [2, 3, 127, 10621603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_10621603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8429535157 : Nat.Prime 8429535157 := by
  apply ctot_lucas_of_factors 8429535157 6 [2, 3, 2, 7, 1093, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8804419279 : Nat.Prime 8804419279 := by
  apply ctot_lucas_of_factors 8804419279 3 [2, 3, 14479, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8873763967 : Nat.Prime 8873763967 := by
  apply ctot_lucas_of_factors 8873763967 3 [2, 3, 3, 492986887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_492986887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8944190683 : Nat.Prime 8944190683 := by
  apply ctot_lucas_of_factors 8944190683 3 [2, 3, 7, 19, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9084867139 : Nat.Prime 9084867139 := by
  apply ctot_lucas_of_factors 9084867139 2 [2, 3, 3, 19, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9085044043 : Nat.Prime 9085044043 := by
  apply ctot_lucas_of_factors 9085044043 2 [2, 3, 3, 43, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9730528207 : Nat.Prime 9730528207 := by
  apply ctot_lucas_of_factors 9730528207 3 [2, 3, 7, 231679243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_231679243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9883767979 : Nat.Prime 9883767979 := by
  apply ctot_lucas_of_factors 9883767979 2 [2, 3, 3, 7, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10119095659 : Nat.Prime 10119095659 := by
  apply ctot_lucas_of_factors 10119095659 7 [2, 3, 3, 7, 19, 43, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10432794247 : Nat.Prime 10432794247 := by
  apply ctot_lucas_of_factors 10432794247 3 [2, 3, 7, 19, 43, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10554519607 : Nat.Prime 10554519607 := by
  apply ctot_lucas_of_factors 10554519607 3 [2, 3, 79, 3613, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10559547799 : Nat.Prime 10559547799 := by
  apply ctot_lucas_of_factors 10559547799 3 [2, 3, 79, 22277527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_22277527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_10667672287 : Nat.Prime 10667672287 := by
  apply ctot_lucas_of_factors 10667672287 3 [2, 3, 43, 6163, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11168428363 : Nat.Prime 11168428363 := by
  apply ctot_lucas_of_factors 11168428363 2 [2, 3, 7, 13, 3319, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11185512199 : Nat.Prime 11185512199 := by
  apply ctot_lucas_of_factors 11185512199 3 [2, 3, 7, 79, 547, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11366552749 : Nat.Prime 11366552749 := by
  apply ctot_lucas_of_factors 11366552749 7 [2, 3, 2, 43, 3319, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11561506063 : Nat.Prime 11561506063 := by
  apply ctot_lucas_of_factors 11561506063 3 [2, 3, 43, 79, 157, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11763035899 : Nat.Prime 11763035899 := by
  apply ctot_lucas_of_factors 11763035899 2 [2, 3, 42667, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11893596919 : Nat.Prime 11893596919 := by
  apply ctot_lucas_of_factors 11893596919 6 [2, 3, 7, 6637, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11895388933 : Nat.Prime 11895388933 := by
  apply ctot_lucas_of_factors 11895388933 2 [2, 3, 2, 7, 3319, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_11913564823 : Nat.Prime 11913564823 := by
  apply ctot_lucas_of_factors 11913564823 3 [2, 3, 79, 547, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12031562563 : Nat.Prime 12031562563 := by
  apply ctot_lucas_of_factors 12031562563 2 [2, 3, 1093, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12154631623 : Nat.Prime 12154631623 := by
  apply ctot_lucas_of_factors 12154631623 6 [2, 3, 7, 6163, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12167195119 : Nat.Prime 12167195119 := by
  apply ctot_lucas_of_factors 12167195119 6 [2, 3, 13, 43, 1093, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12174661087 : Nat.Prime 12174661087 := by
  apply ctot_lucas_of_factors 12174661087 6 [2, 3, 7, 79, 3669277]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3669277
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12174700903 : Nat.Prime 12174700903 := by
  apply ctot_lucas_of_factors 12174700903 5 [2, 3, 7, 13, 79, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12230307223 : Nat.Prime 12230307223 := by
  apply ctot_lucas_of_factors 12230307223 3 [2, 3, 7, 157, 1854763]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1854763
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12373412197 : Nat.Prime 12373412197 := by
  apply ctot_lucas_of_factors 12373412197 2 [2, 3, 2, 43, 3613, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12758691037 : Nat.Prime 12758691037 := by
  apply ctot_lucas_of_factors 12758691037 5 [2, 3, 2, 7, 13, 157, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12824186413 : Nat.Prime 12824186413 := by
  apply ctot_lucas_of_factors 12824186413 2 [2, 3, 2, 157, 6806893]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6806893
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13158242509 : Nat.Prime 13158242509 := by
  apply ctot_lucas_of_factors 13158242509 10 [2, 3, 2, 3613, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13229480707 : Nat.Prime 13229480707 := by
  apply ctot_lucas_of_factors 13229480707 2 [2, 3, 13, 43, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13580018797 : Nat.Prime 13580018797 := by
  apply ctot_lucas_of_factors 13580018797 5 [2, 3, 2, 6637, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14616372499 : Nat.Prime 14616372499 := by
  apply ctot_lucas_of_factors 14616372499 2 [2, 3, 7, 13, 157, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14709396469 : Nat.Prime 14709396469 := by
  apply ctot_lucas_of_factors 14709396469 2 [2, 3, 2, 13, 79, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14790302437 : Nat.Prime 14790302437 := by
  apply ctot_lucas_of_factors 14790302437 2 [2, 3, 2, 7, 13, 157, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_15740629717 : Nat.Prime 15740629717 := by
  apply ctot_lucas_of_factors 15740629717 6 [2, 3, 2, 7, 157, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_18173469607 : Nat.Prime 18173469607 := by
  apply ctot_lucas_of_factors 18173469607 3 [2, 3, 4903, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19294950679 : Nat.Prime 19294950679 := by
  apply ctot_lucas_of_factors 19294950679 3 [2, 3, 79, 40706647]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_40706647
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19462210279 : Nat.Prime 19462210279 := by
  apply ctot_lucas_of_factors 19462210279 6 [2, 3, 7, 463385959]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_463385959
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19771367887 : Nat.Prime 19771367887 := by
  apply ctot_lucas_of_factors 19771367887 3 [2, 3, 3, 1098409327]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1098409327
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20241753523 : Nat.Prime 20241753523 := by
  apply ctot_lucas_of_factors 20241753523 2 [2, 3, 43, 127, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20242119367 : Nat.Prime 20242119367 := by
  apply ctot_lucas_of_factors 20242119367 5 [2, 3, 3, 7, 43, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20338885747 : Nat.Prime 20338885747 := by
  apply ctot_lucas_of_factors 20338885747 3 [2, 3, 3, 13723, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20560488787 : Nat.Prime 20560488787 := by
  apply ctot_lucas_of_factors 20560488787 2 [2, 3, 3, 43, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20966957899 : Nat.Prime 20966957899 := by
  apply ctot_lucas_of_factors 20966957899 2 [2, 3, 46957, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_46957
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20966990299 : Nat.Prime 20966990299 := by
  apply ctot_lucas_of_factors 20966990299 3 [2, 3, 40507, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20969890999 : Nat.Prime 20969890999 := by
  apply ctot_lucas_of_factors 20969890999 3 [2, 3, 7, 6163, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20969906803 : Nat.Prime 20969906803 := by
  apply ctot_lucas_of_factors 20969906803 3 [2, 3, 13, 6637, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21101149483 : Nat.Prime 21101149483 := by
  apply ctot_lucas_of_factors 21101149483 2 [2, 3, 7, 79, 157, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21109278109 : Nat.Prime 21109278109 := by
  apply ctot_lucas_of_factors 21109278109 6 [2, 3, 2, 79, 3319, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21198056839 : Nat.Prime 21198056839 := by
  apply ctot_lucas_of_factors 21198056839 3 [2, 3, 7, 19, 43, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21198436099 : Nat.Prime 21198436099 := by
  apply ctot_lucas_of_factors 21198436099 2 [2, 3, 7, 43, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21330095047 : Nat.Prime 21330095047 := by
  apply ctot_lucas_of_factors 21330095047 3 [2, 3, 13, 43, 157, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21467259403 : Nat.Prime 21467259403 := by
  apply ctot_lucas_of_factors 21467259403 2 [2, 3, 19, 2287, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21845418667 : Nat.Prime 21845418667 := by
  apply ctot_lucas_of_factors 21845418667 2 [2, 3, 42667, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21985195759 : Nat.Prime 21985195759 := by
  apply ctot_lucas_of_factors 21985195759 6 [2, 3, 157, 547, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22085036539 : Nat.Prime 22085036539 := by
  apply ctot_lucas_of_factors 22085036539 2 [2, 3, 42667, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22088108563 : Nat.Prime 22088108563 := by
  apply ctot_lucas_of_factors 22088108563 2 [2, 3, 13, 6637, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22091177707 : Nat.Prime 22091177707 := by
  apply ctot_lucas_of_factors 22091177707 3 [2, 3, 13, 3319, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22226349643 : Nat.Prime 22226349643 := by
  apply ctot_lucas_of_factors 22226349643 2 [2, 3, 7, 79, 157, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22346992123 : Nat.Prime 22346992123 := by
  apply ctot_lucas_of_factors 22346992123 2 [2, 3, 7, 13, 79, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22469625403 : Nat.Prime 22469625403 := by
  apply ctot_lucas_of_factors 22469625403 2 [2, 3, 7, 79, 6772039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6772039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22546055239 : Nat.Prime 22546055239 := by
  apply ctot_lucas_of_factors 22546055239 7 [2, 3, 7, 43, 127, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22575771583 : Nat.Prime 22575771583 := by
  apply ctot_lucas_of_factors 22575771583 3 [2, 3, 7, 13, 6163, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22610091037 : Nat.Prime 22610091037 := by
  apply ctot_lucas_of_factors 22610091037 2 [2, 3, 2, 13, 79, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22713418807 : Nat.Prime 22713418807 := by
  apply ctot_lucas_of_factors 22713418807 5 [2, 3, 13, 43, 6772039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6772039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22732547989 : Nat.Prime 22732547989 := by
  apply ctot_lucas_of_factors 22732547989 11 [2, 3, 2, 79, 3613, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22827399853 : Nat.Prime 22827399853 := by
  apply ctot_lucas_of_factors 22827399853 2 [2, 3, 2, 43, 44239147]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_44239147
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23805349819 : Nat.Prime 23805349819 := by
  apply ctot_lucas_of_factors 23805349819 2 [2, 3, 79, 1093, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23812006189 : Nat.Prime 23812006189 := by
  apply ctot_lucas_of_factors 23812006189 2 [2, 3, 2, 547, 1093, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24044680453 : Nat.Prime 24044680453 := by
  apply ctot_lucas_of_factors 24044680453 2 [2, 3, 2, 13, 154132567]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_154132567
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24044681389 : Nat.Prime 24044681389 := by
  apply ctot_lucas_of_factors 24044681389 10 [2, 3, 2, 7, 13, 22018939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_22018939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24069571639 : Nat.Prime 24069571639 := by
  apply ctot_lucas_of_factors 24069571639 6 [2, 3, 7, 79, 1093, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24173093023 : Nat.Prime 24173093023 := by
  apply ctot_lucas_of_factors 24173093023 3 [2, 3, 13, 43, 7207243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_7207243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24195219133 : Nat.Prime 24195219133 := by
  apply ctot_lucas_of_factors 24195219133 2 [2, 3, 2, 7, 157, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24277101307 : Nat.Prime 24277101307 := by
  apply ctot_lucas_of_factors 24277101307 2 [2, 3, 19, 127, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24308981503 : Nat.Prime 24308981503 := by
  apply ctot_lucas_of_factors 24308981503 3 [2, 3, 13, 6637, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24312087619 : Nat.Prime 24312087619 := by
  apply ctot_lucas_of_factors 24312087619 7 [2, 3, 7, 13, 6637, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24333793459 : Nat.Prime 24333793459 := by
  apply ctot_lucas_of_factors 24333793459 10 [2, 3, 13, 79, 1093, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24430412317 : Nat.Prime 24430412317 := by
  apply ctot_lucas_of_factors 24430412317 2 [2, 3, 2, 2035867693]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_2035867693
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24659417863 : Nat.Prime 24659417863 := by
  apply ctot_lucas_of_factors 24659417863 5 [2, 3, 3, 19, 43, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25033886179 : Nat.Prime 25033886179 := by
  apply ctot_lucas_of_factors 25033886179 2 [2, 3, 7, 127, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25035609943 : Nat.Prime 25035609943 := by
  apply ctot_lucas_of_factors 25035609943 3 [2, 3, 3, 7, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25428120607 : Nat.Prime 25428120607 := by
  apply ctot_lucas_of_factors 25428120607 6 [2, 3, 3, 7, 43, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25486023109 : Nat.Prime 25486023109 := by
  apply ctot_lucas_of_factors 25486023109 2 [2, 3, 2, 7, 13, 547, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25517052373 : Nat.Prime 25517052373 := by
  apply ctot_lucas_of_factors 25517052373 2 [2, 3, 2, 7, 157, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25873992223 : Nat.Prime 25873992223 := by
  apply ctot_lucas_of_factors 25873992223 3 [2, 3, 13, 1093, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25898142973 : Nat.Prime 25898142973 := by
  apply ctot_lucas_of_factors 25898142973 2 [2, 3, 2, 13, 3613, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26009301067 : Nat.Prime 26009301067 := by
  apply ctot_lucas_of_factors 26009301067 2 [2, 3, 7, 157, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26016026947 : Nat.Prime 26016026947 := by
  apply ctot_lucas_of_factors 26016026947 2 [2, 3, 7, 13, 157, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26032561717 : Nat.Prime 26032561717 := by
  apply ctot_lucas_of_factors 26032561717 2 [2, 3, 2, 7, 43, 7207243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_7207243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26181951349 : Nat.Prime 26181951349 := by
  apply ctot_lucas_of_factors 26181951349 2 [2, 3, 2, 7, 3613, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26412999499 : Nat.Prime 26412999499 := by
  apply ctot_lucas_of_factors 26412999499 2 [2, 3, 3, 127, 11554243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_11554243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26413002547 : Nat.Prime 26413002547 := by
  apply ctot_lucas_of_factors 26413002547 12 [2, 3, 7, 127, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26489952373 : Nat.Prime 26489952373 := by
  apply ctot_lucas_of_factors 26489952373 5 [2, 3, 2, 13, 43, 1093, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26628563389 : Nat.Prime 26628563389 := by
  apply ctot_lucas_of_factors 26628563389 2 [2, 3, 2, 7, 43, 157, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_26828955343 : Nat.Prime 26828955343 := by
  apply ctot_lucas_of_factors 26828955343 3 [2, 3, 3, 7, 43, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_27041878099 : Nat.Prime 27041878099 := by
  apply ctot_lucas_of_factors 27041878099 2 [2, 3, 3, 19, 43, 127, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_27421054207 : Nat.Prime 27421054207 := by
  apply ctot_lucas_of_factors 27421054207 5 [2, 3, 7, 13, 547, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_27864510997 : Nat.Prime 27864510997 := by
  apply ctot_lucas_of_factors 27864510997 2 [2, 3, 2, 7, 3613, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_37393612099 : Nat.Prime 37393612099 := by
  apply ctot_lucas_of_factors 37393612099 3 [2, 3, 43, 79, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_37758762079 : Nat.Prime 37758762079 := by
  apply ctot_lucas_of_factors 37758762079 3 [2, 3, 43, 3613, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_38520316267 : Nat.Prime 38520316267 := by
  apply ctot_lucas_of_factors 38520316267 3 [2, 3, 74419, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_74419
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_38531479117 : Nat.Prime 38531479117 := by
  apply ctot_lucas_of_factors 38531479117 5 [2, 3, 2, 13, 3319, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_38537214349 : Nat.Prime 38537214349 := by
  apply ctot_lucas_of_factors 38537214349 2 [2, 3, 2, 157, 3319, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_38555144359 : Nat.Prime 38555144359 := by
  apply ctot_lucas_of_factors 38555144359 3 [2, 3, 79, 1093, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39379123093 : Nat.Prime 39379123093 := by
  apply ctot_lucas_of_factors 39379123093 2 [2, 3, 2, 40507, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39437009509 : Nat.Prime 39437009509 := by
  apply ctot_lucas_of_factors 39437009509 2 [2, 3, 2, 13, 43, 79, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39772214719 : Nat.Prime 39772214719 := by
  apply ctot_lucas_of_factors 39772214719 15 [2, 3, 43, 3613, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39782934619 : Nat.Prime 39782934619 := by
  apply ctot_lucas_of_factors 39782934619 2 [2, 3, 7, 43, 3319, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39833236879 : Nat.Prime 39833236879 := by
  apply ctot_lucas_of_factors 39833236879 3 [2, 3, 43, 547, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40207531183 : Nat.Prime 40207531183 := by
  apply ctot_lucas_of_factors 40207531183 5 [2, 3, 7, 13, 73640167]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_73640167
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40233213763 : Nat.Prime 40233213763 := by
  apply ctot_lucas_of_factors 40233213763 2 [2, 3, 7, 43, 22277527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_22277527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40270164523 : Nat.Prime 40270164523 := by
  apply ctot_lucas_of_factors 40270164523 3 [2, 3, 7, 43, 79, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_41938710493 : Nat.Prime 41938710493 := by
  apply ctot_lucas_of_factors 41938710493 2 [2, 3, 2, 7, 499270363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_499270363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_42148996387 : Nat.Prime 42148996387 := by
  apply ctot_lucas_of_factors 42148996387 2 [2, 3, 7, 547, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_42470095693 : Nat.Prime 42470095693 := by
  apply ctot_lucas_of_factors 42470095693 2 [2, 3, 2, 43, 79, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44141710939 : Nat.Prime 44141710939 := by
  apply ctot_lucas_of_factors 44141710939 7 [2, 3, 13, 3319, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44176211437 : Nat.Prime 44176211437 := by
  apply ctot_lucas_of_factors 44176211437 6 [2, 3, 2, 7, 6163, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44411110927 : Nat.Prime 44411110927 := by
  apply ctot_lucas_of_factors 44411110927 3 [2, 3, 7, 13, 157, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44418232447 : Nat.Prime 44418232447 := by
  apply ctot_lucas_of_factors 44418232447 3 [2, 3, 7, 157, 1093, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44424410083 : Nat.Prime 44424410083 := by
  apply ctot_lucas_of_factors 44424410083 2 [2, 3, 13, 157, 1093, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44452178359 : Nat.Prime 44452178359 := by
  apply ctot_lucas_of_factors 44452178359 3 [2, 3, 7, 79, 157, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44452254757 : Nat.Prime 44452254757 := by
  apply ctot_lucas_of_factors 44452254757 2 [2, 3, 2, 7, 13, 547, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44666982517 : Nat.Prime 44666982517 := by
  apply ctot_lucas_of_factors 44666982517 6 [2, 3, 2, 13, 3319, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45178826083 : Nat.Prime 45178826083 := by
  apply ctot_lucas_of_factors 45178826083 3 [2, 3, 13, 43, 13470133]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13470133
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45220687357 : Nat.Prime 45220687357 := by
  apply ctot_lucas_of_factors 45220687357 2 [2, 3, 2, 13, 43, 79, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45426837613 : Nat.Prime 45426837613 := by
  apply ctot_lucas_of_factors 45426837613 2 [2, 3, 2, 13, 43, 6772039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6772039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45654799189 : Nat.Prime 45654799189 := by
  apply ctot_lucas_of_factors 45654799189 2 [2, 3, 2, 43, 88478293]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_88478293
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45716703709 : Nat.Prime 45716703709 := by
  apply ctot_lucas_of_factors 45716703709 10 [2, 3, 2, 13, 43, 79, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47388811549 : Nat.Prime 47388811549 := by
  apply ctot_lucas_of_factors 47388811549 2 [2, 3, 2, 13, 157, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47530304719 : Nat.Prime 47530304719 := by
  apply ctot_lucas_of_factors 47530304719 6 [2, 3, 13, 6637, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47536988197 : Nat.Prime 47536988197 := by
  apply ctot_lucas_of_factors 47536988197 5 [2, 3, 2, 3319, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47566662667 : Nat.Prime 47566662667 := by
  apply ctot_lucas_of_factors 47566662667 2 [2, 3, 79, 1093, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47827303819 : Nat.Prime 47827303819 := by
  apply ctot_lucas_of_factors 47827303819 7 [2, 3, 7, 1093, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48045685003 : Nat.Prime 48045685003 := by
  apply ctot_lucas_of_factors 48045685003 7 [2, 3, 7, 6709, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48089924149 : Nat.Prime 48089924149 := by
  apply ctot_lucas_of_factors 48089924149 2 [2, 3, 2, 7, 6709, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48095657653 : Nat.Prime 48095657653 := by
  apply ctot_lucas_of_factors 48095657653 2 [2, 3, 2, 7, 6637, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48302975527 : Nat.Prime 48302975527 := by
  apply ctot_lucas_of_factors 48302975527 3 [2, 3, 13, 619268917]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_619268917
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48346182949 : Nat.Prime 48346182949 := by
  apply ctot_lucas_of_factors 48346182949 2 [2, 3, 2, 7, 43, 13384879]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13384879
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48563048167 : Nat.Prime 48563048167 := by
  apply ctot_lucas_of_factors 48563048167 3 [2, 3, 82339, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_82339
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48610650037 : Nat.Prime 48610650037 := by
  apply ctot_lucas_of_factors 48610650037 2 [2, 3, 2, 13, 79, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48654157549 : Nat.Prime 48654157549 := by
  apply ctot_lucas_of_factors 48654157549 2 [2, 3, 2, 43, 79, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48921209149 : Nat.Prime 48921209149 := by
  apply ctot_lucas_of_factors 48921209149 2 [2, 3, 2, 7, 79, 7372093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_7372093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_50068863799 : Nat.Prime 50068863799 := by
  apply ctot_lucas_of_factors 50068863799 3 [2, 3, 82339, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_82339
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_50925453853 : Nat.Prime 50925453853 := by
  apply ctot_lucas_of_factors 50925453853 6 [2, 3, 2, 7, 13, 1093, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_51263391787 : Nat.Prime 51263391787 := by
  apply ctot_lucas_of_factors 51263391787 3 [2, 3, 43, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_52032053893 : Nat.Prime 52032053893 := by
  apply ctot_lucas_of_factors 52032053893 2 [2, 3, 2, 7, 13, 157, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_52067093263 : Nat.Prime 52067093263 := by
  apply ctot_lucas_of_factors 52067093263 3 [2, 3, 43, 201810439]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_201810439
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_53692527463 : Nat.Prime 53692527463 := by
  apply ctot_lucas_of_factors 53692527463 3 [2, 3, 7, 19, 4903, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_54083761099 : Nat.Prime 54083761099 := by
  apply ctot_lucas_of_factors 54083761099 2 [2, 3, 19, 43, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_54791427643 : Nat.Prime 54791427643 := by
  apply ctot_lucas_of_factors 54791427643 2 [2, 3, 7, 1093, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_54791473549 : Nat.Prime 54791473549 := by
  apply ctot_lucas_of_factors 54791473549 2 [2, 3, 2, 7, 1093, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_54842108413 : Nat.Prime 54842108413 := by
  apply ctot_lucas_of_factors 54842108413 6 [2, 3, 2, 7, 13, 547, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_56044662493 : Nat.Prime 56044662493 := by
  apply ctot_lucas_of_factors 56044662493 6 [2, 3, 2, 7, 13, 43, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_56650448527 : Nat.Prime 56650448527 := by
  apply ctot_lucas_of_factors 56650448527 3 [2, 3, 7, 19, 4903, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_56676292207 : Nat.Prime 56676292207 := by
  apply ctot_lucas_of_factors 56676292207 3 [2, 3, 2287, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_58412965003 : Nat.Prime 58412965003 := by
  apply ctot_lucas_of_factors 58412965003 2 [2, 3, 7, 13723, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_59784850459 : Nat.Prime 59784850459 := by
  apply ctot_lucas_of_factors 59784850459 2 [2, 3, 3, 127, 26152603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_26152603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_59798806819 : Nat.Prime 59798806819 := by
  apply ctot_lucas_of_factors 59798806819 2 [2, 3, 19, 43, 12198859]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_12198859
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_60725162383 : Nat.Prime 60725162383 := by
  apply ctot_lucas_of_factors 60725162383 6 [2, 3, 19, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_60725163043 : Nat.Prime 60725163043 := by
  apply ctot_lucas_of_factors 60725163043 3 [2, 3, 3, 43, 78456283]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_78456283
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_60752906299 : Nat.Prime 60752906299 := by
  apply ctot_lucas_of_factors 60752906299 7 [2, 3, 3, 7, 43, 2287, 4903]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4903
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61630332163 : Nat.Prime 61630332163 := by
  apply ctot_lucas_of_factors 61630332163 2 [2, 3, 7, 127, 11554243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_11554243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_62596767283 : Nat.Prime 62596767283 := by
  apply ctot_lucas_of_factors 62596767283 3 [2, 3, 7, 43, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_62608730803 : Nat.Prime 62608730803 := by
  apply ctot_lucas_of_factors 62608730803 2 [2, 3, 19, 5419, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_62609331583 : Nat.Prime 62609331583 := by
  apply ctot_lucas_of_factors 62609331583 3 [2, 3, 3, 7, 19, 26152603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_26152603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_62609946967 : Nat.Prime 62609946967 := by
  apply ctot_lucas_of_factors 62609946967 3 [2, 3, 3, 7, 4903, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_63725138539 : Nat.Prime 63725138539 := by
  apply ctot_lucas_of_factors 63725138539 2 [2, 3, 43, 3319, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_64353839839 : Nat.Prime 64353839839 := by
  apply ctot_lucas_of_factors 64353839839 3 [2, 3, 19, 564507367]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_564507367
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_65556418327 : Nat.Prime 65556418327 := by
  apply ctot_lucas_of_factors 65556418327 3 [2, 3, 7, 1560867103]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1560867103
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_66105611503 : Nat.Prime 66105611503 := by
  apply ctot_lucas_of_factors 66105611503 5 [2, 3, 7, 127, 2287, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_67842834019 : Nat.Prime 67842834019 := by
  apply ctot_lucas_of_factors 67842834019 2 [2, 3, 43, 6163, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_69735451843 : Nat.Prime 69735451843 := by
  apply ctot_lucas_of_factors 69735451843 2 [2, 3, 3, 7, 43, 127, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_72257332507 : Nat.Prime 72257332507 := by
  apply ctot_lucas_of_factors 72257332507 2 [2, 3, 42667, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73071674869 : Nat.Prime 73071674869 := by
  apply ctot_lucas_of_factors 73071674869 2 [2, 3, 2, 43, 3319, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73080855223 : Nat.Prime 73080855223 := by
  apply ctot_lucas_of_factors 73080855223 3 [2, 3, 547, 3319, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73516204483 : Nat.Prime 73516204483 := by
  apply ctot_lucas_of_factors 73516204483 2 [2, 3, 7, 43, 40706647]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_40706647
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73538359459 : Nat.Prime 73538359459 := by
  apply ctot_lucas_of_factors 73538359459 2 [2, 3, 43, 157, 547, 3319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73761545707 : Nat.Prime 73761545707 := by
  apply ctot_lucas_of_factors 73761545707 2 [2, 3, 40507, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73851558307 : Nat.Prime 73851558307 := by
  apply ctot_lucas_of_factors 73851558307 2 [2, 3, 6709, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_73916834587 : Nat.Prime 73916834587 := by
  apply ctot_lucas_of_factors 73916834587 3 [2, 3, 7, 79, 22277527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_22277527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_74671134487 : Nat.Prime 74671134487 := by
  apply ctot_lucas_of_factors 74671134487 3 [2, 3, 13, 79, 12118003]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_12118003
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_76134655627 : Nat.Prime 76134655627 := by
  apply ctot_lucas_of_factors 76134655627 3 [2, 3, 74419, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_74419
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_77040632533 : Nat.Prime 77040632533 := by
  apply ctot_lucas_of_factors 77040632533 2 [2, 3, 2, 74419, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_74419
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_77061962533 : Nat.Prime 77061962533 := by
  apply ctot_lucas_of_factors 77061962533 2 [2, 3, 2, 3319, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_77533583989 : Nat.Prime 77533583989 := by
  apply ctot_lucas_of_factors 77533583989 2 [2, 3, 2, 7, 79, 157, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_77815458583 : Nat.Prime 77815458583 := by
  apply ctot_lucas_of_factors 77815458583 3 [2, 3, 45949, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_45949
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_78568874827 : Nat.Prime 78568874827 := by
  apply ctot_lucas_of_factors 78568874827 2 [2, 3, 13, 3319, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_79135318159 : Nat.Prime 79135318159 := by
  apply ctot_lucas_of_factors 79135318159 3 [2, 3, 13, 547, 1854763]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1854763
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_79532404573 : Nat.Prime 79532404573 := by
  apply ctot_lucas_of_factors 79532404573 2 [2, 3, 2, 43, 154132567]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_154132567
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_79563917959 : Nat.Prime 79563917959 := by
  apply ctot_lucas_of_factors 79563917959 3 [2, 3, 7, 79, 3613, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_79959116707 : Nat.Prime 79959116707 := by
  apply ctot_lucas_of_factors 79959116707 5 [2, 3, 7, 43, 1093, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_80003347243 : Nat.Prime 80003347243 := by
  apply ctot_lucas_of_factors 80003347243 2 [2, 3, 7, 13, 79, 1854763]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1854763
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_80032272349 : Nat.Prime 80032272349 := by
  apply ctot_lucas_of_factors 80032272349 2 [2, 3, 2, 7, 43, 547, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_80052453367 : Nat.Prime 80052453367 := by
  apply ctot_lucas_of_factors 80052453367 3 [2, 3, 43, 157, 547, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_80415326239 : Nat.Prime 80415326239 := by
  apply ctot_lucas_of_factors 80415326239 6 [2, 3, 13, 43, 79, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_82341251287 : Nat.Prime 82341251287 := by
  apply ctot_lucas_of_factors 82341251287 3 [2, 3, 7, 42667, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_82555012957 : Nat.Prime 82555012957 := by
  apply ctot_lucas_of_factors 82555012957 2 [2, 3, 2, 13, 79, 157, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_82880673703 : Nat.Prime 82880673703 := by
  apply ctot_lucas_of_factors 82880673703 5 [2, 3, 81013, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_81013
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_82977340333 : Nat.Prime 82977340333 := by
  apply ctot_lucas_of_factors 82977340333 5 [2, 3, 2, 6637, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_83267583127 : Nat.Prime 83267583127 := by
  apply ctot_lucas_of_factors 83267583127 5 [2, 3, 7, 13, 3319, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_83888149333 : Nat.Prime 83888149333 := by
  apply ctot_lucas_of_factors 83888149333 2 [2, 3, 2, 13, 79, 6806893]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6806893
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_83941719853 : Nat.Prime 83941719853 := by
  apply ctot_lucas_of_factors 83941719853 5 [2, 3, 2, 157, 44555053]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_44555053
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_84220895383 : Nat.Prime 84220895383 := by
  apply ctot_lucas_of_factors 84220895383 6 [2, 3, 13, 43, 25110583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_25110583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_84297969799 : Nat.Prime 84297969799 := by
  apply ctot_lucas_of_factors 84297969799 3 [2, 3, 7, 547, 3669277]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3669277
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_84298245487 : Nat.Prime 84298245487 := by
  apply ctot_lucas_of_factors 84298245487 10 [2, 3, 7, 13, 547, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_85068616543 : Nat.Prime 85068616543 := by
  apply ctot_lucas_of_factors 85068616543 3 [2, 3, 7, 13, 155803327]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_155803327
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_85224419323 : Nat.Prime 85224419323 := by
  apply ctot_lucas_of_factors 85224419323 19 [2, 3, 7, 79, 547, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_85319327029 : Nat.Prime 85319327029 := by
  apply ctot_lucas_of_factors 85319327029 2 [2, 3, 2, 13, 43, 157, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_85661506237 : Nat.Prime 85661506237 := by
  apply ctot_lucas_of_factors 85661506237 5 [2, 3, 2, 43, 547, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_85663088293 : Nat.Prime 85663088293 := by
  apply ctot_lucas_of_factors 85663088293 2 [2, 3, 2, 43, 3613, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_86613885373 : Nat.Prime 86613885373 := by
  apply ctot_lucas_of_factors 86613885373 2 [2, 3, 2, 7, 43, 3613, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_88822057003 : Nat.Prime 88822057003 := by
  apply ctot_lucas_of_factors 88822057003 2 [2, 3, 7, 157, 13470133]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_13470133
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_88903360813 : Nat.Prime 88903360813 := by
  apply ctot_lucas_of_factors 88903360813 6 [2, 3, 2, 7, 547, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_88903400197 : Nat.Prime 88903400197 := by
  apply ctot_lucas_of_factors 88903400197 5 [2, 3, 2, 13, 547, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_89309643739 : Nat.Prime 89309643739 := by
  apply ctot_lucas_of_factors 89309643739 7 [2, 3, 7, 157, 13544077]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_13544077
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_89868960949 : Nat.Prime 89868960949 := by
  apply ctot_lucas_of_factors 89868960949 2 [2, 3, 2, 13, 43, 157, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_90371115589 : Nat.Prime 90371115589 := by
  apply ctot_lucas_of_factors 90371115589 2 [2, 3, 2, 13, 79, 1093, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_90853668517 : Nat.Prime 90853668517 := by
  apply ctot_lucas_of_factors 90853668517 5 [2, 3, 2, 13, 43, 13544077]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13544077
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_92606364943 : Nat.Prime 92606364943 := by
  apply ctot_lucas_of_factors 92606364943 3 [2, 3, 7, 13, 43, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_94016144749 : Nat.Prime 94016144749 := by
  apply ctot_lucas_of_factors 94016144749 2 [2, 3, 2, 85333, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_85333
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_94618732189 : Nat.Prime 94618732189 := by
  apply ctot_lucas_of_factors 94618732189 2 [2, 3, 2, 157, 1093, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_95060609437 : Nat.Prime 95060609437 := by
  apply ctot_lucas_of_factors 95060609437 5 [2, 3, 2, 13, 6637, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_95655557677 : Nat.Prime 95655557677 := by
  apply ctot_lucas_of_factors 95655557677 2 [2, 3, 2, 7, 79, 157, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_96692925757 : Nat.Prime 96692925757 := by
  apply ctot_lucas_of_factors 96692925757 2 [2, 3, 2, 7, 43, 157, 170509]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_170509
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_101755508479 : Nat.Prime 101755508479 := by
  apply ctot_lucas_of_factors 101755508479 7 [2, 3, 13, 1093, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_102314007979 : Nat.Prime 102314007979 := by
  apply ctot_lucas_of_factors 102314007979 3 [2, 3, 7, 13, 187388293]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_187388293
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_116009137303 : Nat.Prime 116009137303 := by
  apply ctot_lucas_of_factors 116009137303 3 [2, 3, 43, 449647819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_449647819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_118628207323 : Nat.Prime 118628207323 := by
  apply ctot_lucas_of_factors 118628207323 2 [2, 3, 19771367887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19771367887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_122400112579 : Nat.Prime 122400112579 := by
  apply ctot_lucas_of_factors 122400112579 2 [2, 3, 43, 127, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_126029916043 : Nat.Prime 126029916043 := by
  apply ctot_lucas_of_factors 126029916043 2 [2, 3, 74419, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_74419
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_127214287243 : Nat.Prime 127214287243 := by
  apply ctot_lucas_of_factors 127214287243 2 [2, 3, 7, 4903, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_128200089319 : Nat.Prime 128200089319 := by
  apply ctot_lucas_of_factors 128200089319 6 [2, 3, 7, 19, 43, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_128795976187 : Nat.Prime 128795976187 := by
  apply ctot_lucas_of_factors 128795976187 3 [2, 3, 40507, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_134143870327 : Nat.Prime 134143870327 := by
  apply ctot_lucas_of_factors 134143870327 3 [2, 3, 1093, 3319, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_134303076223 : Nat.Prime 134303076223 := by
  apply ctot_lucas_of_factors 134303076223 6 [2, 3, 7, 43, 5419, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_134808349183 : Nat.Prime 134808349183 := by
  apply ctot_lucas_of_factors 134808349183 3 [2, 3, 13, 40507, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_135663907867 : Nat.Prime 135663907867 := by
  apply ctot_lucas_of_factors 135663907867 2 [2, 3, 42667, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_135682968643 : Nat.Prime 135682968643 := by
  apply ctot_lucas_of_factors 135682968643 14 [2, 3, 13, 6163, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_135683876023 : Nat.Prime 135683876023 := by
  apply ctot_lucas_of_factors 135683876023 3 [2, 3, 79, 6709, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_136305973987 : Nat.Prime 136305973987 := by
  apply ctot_lucas_of_factors 136305973987 2 [2, 3, 7, 13, 6163, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_137432028499 : Nat.Prime 137432028499 := by
  apply ctot_lucas_of_factors 137432028499 2 [2, 3, 43, 5419, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_138722286499 : Nat.Prime 138722286499 := by
  apply ctot_lucas_of_factors 138722286499 2 [2, 3, 43, 6637, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_138738072757 : Nat.Prime 138738072757 := by
  apply ctot_lucas_of_factors 138738072757 2 [2, 3, 2, 11561506063]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_11561506063
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_138739785307 : Nat.Prime 138739785307 := by
  apply ctot_lucas_of_factors 138739785307 2 [2, 3, 79, 3613, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_141667341019 : Nat.Prime 141667341019 := by
  apply ctot_lucas_of_factors 141667341019 2 [2, 3, 7, 43, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_141701832007 : Nat.Prime 141701832007 := by
  apply ctot_lucas_of_factors 141701832007 10 [2, 3, 7, 43, 5419, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_142832374603 : Nat.Prime 142832374603 := by
  apply ctot_lucas_of_factors 142832374603 3 [2, 3, 45949, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_45949
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_144417708583 : Nat.Prime 144417708583 := by
  apply ctot_lucas_of_factors 144417708583 5 [2, 3, 7, 6637, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_144514665013 : Nat.Prime 144514665013 := by
  apply ctot_lucas_of_factors 144514665013 2 [2, 3, 2, 42667, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_145042361719 : Nat.Prime 145042361719 := by
  apply ctot_lucas_of_factors 145042361719 3 [2, 3, 40507, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_145176430183 : Nat.Prime 145176430183 := by
  apply ctot_lucas_of_factors 145176430183 13 [2, 3, 7, 42667, 81013]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_42667
    · exact ctot_cert_prime_81013
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_145176520903 : Nat.Prime 145176520903 := by
  apply ctot_lucas_of_factors 145176520903 3 [2, 3, 7, 40507, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_145192883767 : Nat.Prime 145192883767 := by
  apply ctot_lucas_of_factors 145192883767 5 [2, 3, 7, 157, 22018939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_22018939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_145253970583 : Nat.Prime 145253970583 := by
  apply ctot_lucas_of_factors 145253970583 5 [2, 3, 7, 157, 3319, 6637]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6637
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_146028107419 : Nat.Prime 146028107419 := by
  apply ctot_lucas_of_factors 146028107419 2 [2, 3, 1093, 3319, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_146122782493 : Nat.Prime 146122782493 := by
  apply ctot_lucas_of_factors 146122782493 6 [2, 3, 2, 43, 6163, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_146229687229 : Nat.Prime 146229687229 := by
  apply ctot_lucas_of_factors 146229687229 2 [2, 3, 2, 547, 22277527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_22277527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_146229962917 : Nat.Prime 146229962917 := by
  apply ctot_lucas_of_factors 146229962917 2 [2, 3, 2, 43, 547, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_146898289987 : Nat.Prime 146898289987 := by
  apply ctot_lucas_of_factors 146898289987 2 [2, 3, 7, 43, 157, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147032411947 : Nat.Prime 147032411947 := by
  apply ctot_lucas_of_factors 147032411947 2 [2, 3, 7, 157, 22297909]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_22297909
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147703076359 : Nat.Prime 147703076359 := by
  apply ctot_lucas_of_factors 147703076359 3 [2, 3, 6709, 3669277]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_3669277
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147706497949 : Nat.Prime 147706497949 := by
  apply ctot_lucas_of_factors 147706497949 2 [2, 3, 2, 43, 6709, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147720744373 : Nat.Prime 147720744373 := by
  apply ctot_lucas_of_factors 147720744373 2 [2, 3, 2, 6637, 1854763]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_1854763
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147720943483 : Nat.Prime 147720943483 := by
  apply ctot_lucas_of_factors 147720943483 2 [2, 3, 7, 6637, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147723810667 : Nat.Prime 147723810667 := by
  apply ctot_lucas_of_factors 147723810667 14 [2, 3, 79, 6637, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_147741011179 : Nat.Prime 147741011179 := by
  apply ctot_lucas_of_factors 147741011179 2 [2, 3, 79, 3613, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_148378099039 : Nat.Prime 148378099039 := by
  apply ctot_lucas_of_factors 148378099039 6 [2, 3, 13, 43, 44239147]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_44239147
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_148645334923 : Nat.Prime 148645334923 := by
  apply ctot_lucas_of_factors 148645334923 2 [2, 3, 7, 43, 79, 1041853]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1041853
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_149304101803 : Nat.Prime 149304101803 := by
  apply ctot_lucas_of_factors 149304101803 5 [2, 3, 43, 578698069]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_578698069
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_149342538463 : Nat.Prime 149342538463 := by
  apply ctot_lucas_of_factors 149342538463 5 [2, 3, 13, 3613, 529933]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_529933
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_150261179119 : Nat.Prime 150261179119 := by
  apply ctot_lucas_of_factors 150261179119 3 [2, 3, 43, 79, 157, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_153056171743 : Nat.Prime 153056171743 := by
  apply ctot_lucas_of_factors 153056171743 3 [2, 3, 547, 1093, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_153244497829 : Nat.Prime 153244497829 := by
  apply ctot_lucas_of_factors 153244497829 2 [2, 3, 2, 157, 1093, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_153790175359 : Nat.Prime 153790175359 := by
  apply ctot_lucas_of_factors 153790175359 13 [2, 3, 3, 43, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_153846823903 : Nat.Prime 153846823903 := by
  apply ctot_lucas_of_factors 153846823903 3 [2, 3, 19, 43, 2287, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_154100706637 : Nat.Prime 154100706637 := by
  apply ctot_lucas_of_factors 154100706637 2 [2, 3, 2, 6637, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_6637
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_156294085039 : Nat.Prime 156294085039 := by
  apply ctot_lucas_of_factors 156294085039 6 [2, 3, 7, 13, 6709, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_156381559783 : Nat.Prime 156381559783 := by
  apply ctot_lucas_of_factors 156381559783 6 [2, 3, 7, 547, 6806893]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6806893
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_156382052083 : Nat.Prime 156382052083 := by
  apply ctot_lucas_of_factors 156382052083 2 [2, 3, 157, 547, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_156553372483 : Nat.Prime 156553372483 := by
  apply ctot_lucas_of_factors 156553372483 2 [2, 3, 13, 547, 3669277]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3669277
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_157268924359 : Nat.Prime 157268924359 := by
  apply ctot_lucas_of_factors 157268924359 3 [2, 3, 7, 13, 157, 1834639]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1834639
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_158144521837 : Nat.Prime 158144521837 := by
  apply ctot_lucas_of_factors 158144521837 2 [2, 3, 2, 7, 157, 3319, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_158777434807 : Nat.Prime 158777434807 := by
  apply ctot_lucas_of_factors 158777434807 5 [2, 3, 6709, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_159065371669 : Nat.Prime 159065371669 := by
  apply ctot_lucas_of_factors 159065371669 2 [2, 3, 2, 7, 6709, 282253]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_282253
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_159816155773 : Nat.Prime 159816155773 := by
  apply ctot_lucas_of_factors 159816155773 11 [2, 3, 2, 7, 13, 3613, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_159836034499 : Nat.Prime 159836034499 := by
  apply ctot_lucas_of_factors 159836034499 3 [2, 3, 7, 157, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_160789073197 : Nat.Prime 160789073197 := by
  apply ctot_lucas_of_factors 160789073197 5 [2, 3, 2, 43, 79, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_160977402877 : Nat.Prime 160977402877 := by
  apply ctot_lucas_of_factors 160977402877 2 [2, 3, 2, 43, 79, 1093, 3613]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_161062976707 : Nat.Prime 161062976707 := by
  apply ctot_lucas_of_factors 161062976707 2 [2, 3, 19, 2287, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_162557808709 : Nat.Prime 162557808709 := by
  apply ctot_lucas_of_factors 162557808709 2 [2, 3, 2, 43, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_165734275183 : Nat.Prime 165734275183 := by
  apply ctot_lucas_of_factors 165734275183 6 [2, 3, 7, 157, 547, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_165860840419 : Nat.Prime 165860840419 := by
  apply ctot_lucas_of_factors 165860840419 2 [2, 3, 7, 13, 157, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_166486919803 : Nat.Prime 166486919803 := by
  apply ctot_lucas_of_factors 166486919803 3 [2, 3, 7, 45949, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_45949
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_166535166253 : Nat.Prime 166535166253 := by
  apply ctot_lucas_of_factors 166535166253 5 [2, 3, 2, 7, 13, 3319, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_166637448727 : Nat.Prime 166637448727 := by
  apply ctot_lucas_of_factors 166637448727 3 [2, 3, 7, 79, 1093, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_166693104013 : Nat.Prime 166693104013 := by
  apply ctot_lucas_of_factors 166693104013 2 [2, 3, 2, 157, 88478293]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_88478293
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_166919127493 : Nat.Prime 166919127493 := by
  apply ctot_lucas_of_factors 166919127493 2 [2, 3, 2, 13, 79, 157, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_168334265893 : Nat.Prime 168334265893 := by
  apply ctot_lucas_of_factors 168334265893 5 [2, 3, 2, 13, 1079065807]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1079065807
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_168338211133 : Nat.Prime 168338211133 := by
  apply ctot_lucas_of_factors 168338211133 2 [2, 3, 2, 7, 13, 3613, 42667]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_42667
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_168445449979 : Nat.Prime 168445449979 := by
  apply ctot_lucas_of_factors 168445449979 2 [2, 3, 13, 43, 1093, 45949]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_45949
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_169366464583 : Nat.Prime 169366464583 := by
  apply ctot_lucas_of_factors 169366464583 5 [2, 3, 7, 547, 7372093]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_7372093
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_170041226419 : Nat.Prime 170041226419 := by
  apply ctot_lucas_of_factors 170041226419 2 [2, 3, 3, 7, 43, 2287, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_170137275127 : Nat.Prime 170137275127 := by
  apply ctot_lucas_of_factors 170137275127 3 [2, 3, 7, 13, 79, 3944389]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3944389
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_170182683763 : Nat.Prime 170182683763 := by
  apply ctot_lucas_of_factors 170182683763 3 [2, 3, 7, 13, 3613, 86269]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_86269
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_171013449613 : Nat.Prime 171013449613 := by
  apply ctot_lucas_of_factors 171013449613 2 [2, 3, 2, 46957, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_46957
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_172008844099 : Nat.Prime 172008844099 := by
  apply ctot_lucas_of_factors 172008844099 7 [2, 3, 7, 13, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_177644192629 : Nat.Prime 177644192629 := by
  apply ctot_lucas_of_factors 177644192629 2 [2, 3, 2, 7, 1093, 1934869]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_1934869
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_178235209699 : Nat.Prime 178235209699 := by
  apply ctot_lucas_of_factors 178235209699 2 [2, 3, 7, 13, 547, 596779]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_596779
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_179320377967 : Nat.Prime 179320377967 := by
  apply ctot_lucas_of_factors 179320377967 5 [2, 3, 98299, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_179330350267 : Nat.Prime 179330350267 := by
  apply ctot_lucas_of_factors 179330350267 2 [2, 3, 3, 43, 231692959]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_231692959
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_179363448487 : Nat.Prime 179363448487 := by
  apply ctot_lucas_of_factors 179363448487 3 [2, 3, 3, 127, 5419, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_179396666467 : Nat.Prime 179396666467 := by
  apply ctot_lucas_of_factors 179396666467 5 [2, 3, 19, 2287, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_181283652733 : Nat.Prime 181283652733 := by
  apply ctot_lucas_of_factors 181283652733 11 [2, 3, 2, 7, 13, 547, 303493]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_303493
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_182175487147 : Nat.Prime 182175487147 := by
  apply ctot_lucas_of_factors 182175487147 3 [2, 3, 3, 19, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_184891588603 : Nat.Prime 184891588603 := by
  apply ctot_lucas_of_factors 184891588603 5 [2, 3, 7, 14479, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_187790301847 : Nat.Prime 187790301847 := by
  apply ctot_lucas_of_factors 187790301847 3 [2, 3, 3, 7, 43, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_187802651863 : Nat.Prime 187802651863 := by
  apply ctot_lucas_of_factors 187802651863 3 [2, 3, 3, 7, 19, 78447223]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_78447223
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_189062431357 : Nat.Prime 189062431357 := by
  apply ctot_lucas_of_factors 189062431357 2 [2, 3, 2, 157, 1093, 91813]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_91813
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_204628186309 : Nat.Prime 204628186309 := by
  apply ctot_lucas_of_factors 204628186309 6 [2, 3, 2, 7, 13, 157, 1193557]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_1193557
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_209204595307 : Nat.Prime 209204595307 := by
  apply ctot_lucas_of_factors 209204595307 2 [2, 3, 3, 7, 19, 127, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_217397396779 : Nat.Prime 217397396779 := by
  apply ctot_lucas_of_factors 217397396779 2 [2, 3, 79, 6163, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_242803575799 : Nat.Prime 242803575799 := by
  apply ctot_lucas_of_factors 242803575799 3 [2, 3, 7, 43, 3319, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_244338074107 : Nat.Prime 244338074107 := by
  apply ctot_lucas_of_factors 244338074107 2 [2, 3, 7, 79, 73640167]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_73640167
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_249280050247 : Nat.Prime 249280050247 := by
  apply ctot_lucas_of_factors 249280050247 3 [2, 3, 79, 6163, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_250419786163 : Nat.Prime 250419786163 := by
  apply ctot_lucas_of_factors 250419786163 2 [2, 3, 7, 13, 6163, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_252087383029 : Nat.Prime 252087383029 := by
  apply ctot_lucas_of_factors 252087383029 2 [2, 3, 2, 13, 79, 3319, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_253217196373 : Nat.Prime 253217196373 := by
  apply ctot_lucas_of_factors 253217196373 14 [2, 3, 2, 7, 40507, 74419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_40507
    · exact ctot_cert_prime_74419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_255999298147 : Nat.Prime 255999298147 := by
  apply ctot_lucas_of_factors 255999298147 2 [2, 3, 157, 6709, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_259242693637 : Nat.Prime 259242693637 := by
  apply ctot_lucas_of_factors 259242693637 5 [2, 3, 2, 43, 79, 157, 40507]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_40507
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_268207424437 : Nat.Prime 268207424437 := by
  apply ctot_lucas_of_factors 268207424437 2 [2, 3, 2, 7, 6163, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_6163
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_268287740653 : Nat.Prime 268287740653 := by
  apply ctot_lucas_of_factors 268287740653 2 [2, 3, 2, 1093, 3319, 6163]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_6163
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_268409476807 : Nat.Prime 268409476807 := by
  apply ctot_lucas_of_factors 268409476807 3 [2, 3, 79, 1093, 518083]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_518083
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_268419624667 : Nat.Prime 268419624667 := by
  apply ctot_lucas_of_factors 268419624667 2 [2, 3, 157, 284946523]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_284946523
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_268492775197 : Nat.Prime 268492775197 := by
  apply ctot_lucas_of_factors 268492775197 2 [2, 3, 2, 79, 3319, 85333]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3319
    · exact ctot_cert_prime_85333
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_298729039909 : Nat.Prime 298729039909 := by
  apply ctot_lucas_of_factors 298729039909 6 [2, 3, 2, 13, 79, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_312470082559 : Nat.Prime 312470082559 := by
  apply ctot_lucas_of_factors 312470082559 3 [2, 3, 3, 43, 4903, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_316258494163 : Nat.Prime 316258494163 := by
  apply ctot_lucas_of_factors 316258494163 3 [2, 3, 13, 79, 1093, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_316547843197 : Nat.Prime 316547843197 := by
  apply ctot_lucas_of_factors 316547843197 2 [2, 3, 2, 13, 79, 547, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_336933789277 : Nat.Prime 336933789277 := by
  apply ctot_lucas_of_factors 336933789277 5 [2, 3, 2, 7, 547, 1093, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_340586070637 : Nat.Prime 340586070637 := by
  apply ctot_lucas_of_factors 340586070637 2 [2, 3, 2, 7, 79, 1093, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_344017688197 : Nat.Prime 344017688197 := by
  apply ctot_lucas_of_factors 344017688197 2 [2, 3, 2, 7, 13, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_344281398709 : Nat.Prime 344281398709 := by
  apply ctot_lucas_of_factors 344281398709 2 [2, 3, 2, 13, 43, 1093, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_358726929487 : Nat.Prime 358726929487 := by
  apply ctot_lucas_of_factors 358726929487 3 [2, 3, 5419, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_358817680303 : Nat.Prime 358817680303 := by
  apply ctot_lucas_of_factors 358817680303 6 [2, 3, 14479, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_364544002243 : Nat.Prime 364544002243 := by
  apply ctot_lucas_of_factors 364544002243 2 [2, 3, 3, 7, 43, 4903, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_369781995283 : Nat.Prime 369781995283 := by
  apply ctot_lucas_of_factors 369781995283 2 [2, 3, 7, 19, 463385959]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_463385959
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_375649286407 : Nat.Prime 375649286407 := by
  apply ctot_lucas_of_factors 375649286407 3 [2, 3, 19, 3295169179]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_3295169179
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_384600167299 : Nat.Prime 384600167299 := by
  apply ctot_lucas_of_factors 384600167299 2 [2, 3, 3, 127, 168241543]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_168241543
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_393403535827 : Nat.Prime 393403535827 := by
  apply ctot_lucas_of_factors 393403535827 5 [2, 3, 7, 19, 492986887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_492986887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_396529664119 : Nat.Prime 396529664119 := by
  apply ctot_lucas_of_factors 396529664119 3 [2, 3, 7, 19, 4903, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_405829584079 : Nat.Prime 405829584079 := by
  apply ctot_lucas_of_factors 405829584079 6 [2, 3, 98299, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_406002982003 : Nat.Prime 406002982003 := by
  apply ctot_lucas_of_factors 406002982003 5 [2, 3, 43, 2287, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_414199744579 : Nat.Prime 414199744579 := by
  apply ctot_lucas_of_factors 414199744579 2 [2, 3, 3, 13723, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_415118255119 : Nat.Prime 415118255119 := by
  apply ctot_lucas_of_factors 415118255119 6 [2, 3, 7, 9883767979]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_9883767979
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_418412712859 : Nat.Prime 418412712859 := by
  apply ctot_lucas_of_factors 418412712859 3 [2, 3, 7, 43, 231679243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_231679243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_418438090267 : Nat.Prime 418438090267 := by
  apply ctot_lucas_of_factors 418438090267 3 [2, 3, 7, 14479, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_445158575947 : Nat.Prime 445158575947 := by
  apply ctot_lucas_of_factors 445158575947 2 [2, 3, 3, 7, 19, 43, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_450807068419 : Nat.Prime 450807068419 := by
  apply ctot_lucas_of_factors 450807068419 11 [2, 3, 7, 2287, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_454217494663 : Nat.Prime 454217494663 := by
  apply ctot_lucas_of_factors 454217494663 3 [2, 3, 3, 127, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_469821675079 : Nat.Prime 469821675079 := by
  apply ctot_lucas_of_factors 469821675079 3 [2, 3, 3, 7, 5419, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_475676588899 : Nat.Prime 475676588899 := by
  apply ctot_lucas_of_factors 475676588899 13 [2, 3, 3, 7, 19, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_483134190967 : Nat.Prime 483134190967 := by
  apply ctot_lucas_of_factors 483134190967 6 [2, 3, 3, 7, 19, 201810439]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_201810439
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_509819127427 : Nat.Prime 509819127427 := by
  apply ctot_lucas_of_factors 509819127427 11 [2, 3, 3, 7, 19, 127, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_523521432979 : Nat.Prime 523521432979 := by
  apply ctot_lucas_of_factors 523521432979 2 [2, 3, 43, 79, 547, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_659314745863 : Nat.Prime 659314745863 := by
  apply ctot_lucas_of_factors 659314745863 5 [2, 3, 19, 5783462683]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5783462683
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_728716298059 : Nat.Prime 728716298059 := by
  apply ctot_lucas_of_factors 728716298059 2 [2, 3, 3, 7, 5783462683]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5783462683
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_769200536707 : Nat.Prime 769200536707 := by
  apply ctot_lucas_of_factors 769200536707 3 [2, 3, 7, 19, 963910447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_963910447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_828409550119 : Nat.Prime 828409550119 := by
  apply ctot_lucas_of_factors 828409550119 3 [2, 3, 82339, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_82339
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_901690601407 : Nat.Prime 901690601407 := by
  apply ctot_lucas_of_factors 901690601407 3 [2, 3, 7, 19, 13723, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_922741299163 : Nat.Prime 922741299163 := by
  apply ctot_lucas_of_factors 922741299163 2 [2, 3, 3, 13723, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_974135855383 : Nat.Prime 974135855383 := by
  apply ctot_lucas_of_factors 974135855383 3 [2, 3, 19, 127, 4903, 13723]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_13723
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_989173689787 : Nat.Prime 989173689787 := by
  apply ctot_lucas_of_factors 989173689787 5 [2, 3, 3, 4903, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1019689916803 : Nat.Prime 1019689916803 := by
  apply ctot_lucas_of_factors 1019689916803 2 [2, 3, 19, 14479, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1019708160343 : Nat.Prime 1019708160343 := by
  apply ctot_lucas_of_factors 1019708160343 3 [2, 3, 14479, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1020173259727 : Nat.Prime 1020173259727 := by
  apply ctot_lucas_of_factors 1020173259727 3 [2, 3, 3, 56676292207]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_56676292207
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1034207498923 : Nat.Prime 1034207498923 := by
  apply ctot_lucas_of_factors 1034207498923 3 [2, 3, 13, 547, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1075982101603 : Nat.Prime 1075982101603 := by
  apply ctot_lucas_of_factors 1075982101603 2 [2, 3, 179330350267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_179330350267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1093409056027 : Nat.Prime 1093409056027 := by
  apply ctot_lucas_of_factors 1093409056027 5 [2, 3, 3, 7, 19, 43, 10621603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_10621603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1093532841847 : Nat.Prime 1093532841847 := by
  apply ctot_lucas_of_factors 1093532841847 3 [2, 3, 3, 43, 2287, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1101760553143 : Nat.Prime 1101760553143 := by
  apply ctot_lucas_of_factors 1101760553143 3 [2, 3, 3, 127, 4903, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1109280215599 : Nat.Prime 1109280215599 := by
  apply ctot_lucas_of_factors 1109280215599 6 [2, 3, 19, 9730528207]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_9730528207
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1109831161867 : Nat.Prime 1109831161867 := by
  apply ctot_lucas_of_factors 1109831161867 3 [2, 3, 7, 19, 1390765867]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_1390765867
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1126979045407 : Nat.Prime 1126979045407 := by
  apply ctot_lucas_of_factors 1126979045407 3 [2, 3, 3, 62609946967]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_62609946967
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1127440836943 : Nat.Prime 1127440836943 := by
  apply ctot_lucas_of_factors 1127440836943 3 [2, 3, 7, 19, 2287, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1135691649187 : Nat.Prime 1135691649187 := by
  apply ctot_lucas_of_factors 1135691649187 2 [2, 3, 19, 43, 231679243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_231679243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1135758881923 : Nat.Prime 1135758881923 := by
  apply ctot_lucas_of_factors 1135758881923 3 [2, 3, 7, 43, 628880887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_628880887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1136188447279 : Nat.Prime 1136188447279 := by
  apply ctot_lucas_of_factors 1136188447279 6 [2, 3, 19, 43, 2287, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1153800597979 : Nat.Prime 1153800597979 := by
  apply ctot_lucas_of_factors 1153800597979 2 [2, 3, 3, 7, 19, 43, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1153801183123 : Nat.Prime 1153801183123 := by
  apply ctot_lucas_of_factors 1153801183123 22 [2, 3, 3, 7, 43, 127, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1153804289959 : Nat.Prime 1153804289959 := by
  apply ctot_lucas_of_factors 1153804289959 3 [2, 3, 3, 43, 4903, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1154013451939 : Nat.Prime 1154013451939 := by
  apply ctot_lucas_of_factors 1154013451939 12 [2, 3, 3, 19, 127, 4903, 5419]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_5419
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1198611217963 : Nat.Prime 1198611217963 := by
  apply ctot_lucas_of_factors 1198611217963 2 [2, 3, 3, 127, 524326867]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_524326867
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1236317661727 : Nat.Prime 1236317661727 := by
  apply ctot_lucas_of_factors 1236317661727 5 [2, 3, 7, 127, 2287, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1246117090807 : Nat.Prime 1246117090807 := by
  apply ctot_lucas_of_factors 1246117090807 5 [2, 3, 3, 7, 2287, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1255238149159 : Nat.Prime 1255238149159 := by
  apply ctot_lucas_of_factors 1255238149159 6 [2, 3, 3, 7, 127, 78442579]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_78442579
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1255238533207 : Nat.Prime 1255238533207 := by
  apply ctot_lucas_of_factors 1255238533207 7 [2, 3, 3, 7, 127, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1255544139403 : Nat.Prime 1255544139403 := by
  apply ctot_lucas_of_factors 1255544139403 5 [2, 3, 3, 7, 127, 5419, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1255778970559 : Nat.Prime 1255778970559 := by
  apply ctot_lucas_of_factors 1255778970559 3 [2, 3, 7, 43, 2287, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1275228410023 : Nat.Prime 1275228410023 := by
  apply ctot_lucas_of_factors 1275228410023 3 [2, 3, 3, 7, 19, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1294160248207 : Nat.Prime 1294160248207 := by
  apply ctot_lucas_of_factors 1294160248207 3 [2, 3, 3, 7, 19, 540584899]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_540584899
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1311536945359 : Nat.Prime 1311536945359 := by
  apply ctot_lucas_of_factors 1311536945359 15 [2, 3, 3, 19, 2287, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1314532075123 : Nat.Prime 1314532075123 := by
  apply ctot_lucas_of_factors 1314532075123 3 [2, 3, 3, 7, 10432794247]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_10432794247
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1351430636599 : Nat.Prime 1351430636599 := by
  apply ctot_lucas_of_factors 1351430636599 7 [2, 3, 3, 7, 19, 564507367]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_564507367
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1426931512147 : Nat.Prime 1426931512147 := by
  apply ctot_lucas_of_factors 1426931512147 2 [2, 3, 3, 7, 19, 127, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1664637240043 : Nat.Prime 1664637240043 := by
  apply ctot_lucas_of_factors 1664637240043 2 [2, 3, 3, 7, 19, 2287, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_1983727244563 : Nat.Prime 1983727244563 := by
  apply ctot_lucas_of_factors 1983727244563 2 [2, 3, 7, 43, 1098409327]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1098409327
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2066524307719 : Nat.Prime 2066524307719 := by
  apply ctot_lucas_of_factors 2066524307719 11 [2, 3, 13, 1093, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2087974233187 : Nat.Prime 2087974233187 := by
  apply ctot_lucas_of_factors 2087974233187 3 [2, 3, 19, 4903, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2136382350343 : Nat.Prime 2136382350343 := by
  apply ctot_lucas_of_factors 2136382350343 3 [2, 3, 82339, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_82339
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2153088604087 : Nat.Prime 2153088604087 := by
  apply ctot_lucas_of_factors 2153088604087 3 [2, 3, 7, 43, 14479, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2187221609383 : Nat.Prime 2187221609383 := by
  apply ctot_lucas_of_factors 2187221609383 5 [2, 3, 13723, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2307716167579 : Nat.Prime 2307716167579 := by
  apply ctot_lucas_of_factors 2307716167579 2 [2, 3, 19, 5419, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2379155146747 : Nat.Prime 2379155146747 := by
  apply ctot_lucas_of_factors 2379155146747 5 [2, 3, 7, 19, 2981397427]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2981397427
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2379319044019 : Nat.Prime 2379319044019 := by
  apply ctot_lucas_of_factors 2379319044019 3 [2, 3, 7, 4903, 11554243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_11554243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2416578479647 : Nat.Prime 2416578479647 := by
  apply ctot_lucas_of_factors 2416578479647 3 [2, 3, 19, 21198056839]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_21198056839
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2417114702059 : Nat.Prime 2417114702059 := by
  apply ctot_lucas_of_factors 2417114702059 2 [2, 3, 7, 4903, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2417484732139 : Nat.Prime 2417484732139 := by
  apply ctot_lucas_of_factors 2417484732139 3 [2, 3, 3, 7, 43, 5419, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2436014942287 : Nat.Prime 2436014942287 := by
  apply ctot_lucas_of_factors 2436014942287 21 [2, 3, 127, 3196870003]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_3196870003
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2437080564859 : Nat.Prime 2437080564859 := by
  apply ctot_lucas_of_factors 2437080564859 10 [2, 3, 43, 2287, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2471700705307 : Nat.Prime 2471700705307 := by
  apply ctot_lucas_of_factors 2471700705307 3 [2, 3, 7, 127, 463385959]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_463385959
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2492415804859 : Nat.Prime 2492415804859 := by
  apply ctot_lucas_of_factors 2492415804859 2 [2, 3, 7, 13723, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2550460944547 : Nat.Prime 2550460944547 := by
  apply ctot_lucas_of_factors 2550460944547 2 [2, 3, 3, 43, 3295169179]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3295169179
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2550977201827 : Nat.Prime 2550977201827 := by
  apply ctot_lucas_of_factors 2550977201827 2 [2, 3, 3, 5419, 26152603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_26152603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2570749159483 : Nat.Prime 2570749159483 := by
  apply ctot_lucas_of_factors 2570749159483 3 [2, 3, 3, 7, 43, 127, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2611181978299 : Nat.Prime 2611181978299 := by
  apply ctot_lucas_of_factors 2611181978299 2 [2, 3, 3, 43, 3373620127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3373620127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2629545004843 : Nat.Prime 2629545004843 := by
  apply ctot_lucas_of_factors 2629545004843 3 [2, 3, 7, 19, 3295169179]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_3295169179
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2650130202679 : Nat.Prime 2650130202679 := by
  apply ctot_lucas_of_factors 2650130202679 6 [2, 3, 7, 43, 14479, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2650461703639 : Nat.Prime 2650461703639 := by
  apply ctot_lucas_of_factors 2650461703639 6 [2, 3, 7, 19, 127, 26152603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_26152603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2691838010023 : Nat.Prime 2691838010023 := by
  apply ctot_lucas_of_factors 2691838010023 5 [2, 3, 7, 19, 43, 78447223]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_78447223
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2692201157479 : Nat.Prime 2692201157479 := by
  apply ctot_lucas_of_factors 2692201157479 3 [2, 3, 3, 7, 19, 1124561887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_1124561887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2692205067679 : Nat.Prime 2692205067679 := by
  apply ctot_lucas_of_factors 2692205067679 7 [2, 3, 7, 19, 4903, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2692210009903 : Nat.Prime 2692210009903 := by
  apply ctot_lucas_of_factors 2692210009903 3 [2, 3, 7, 43, 4903, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2705071804219 : Nat.Prime 2705071804219 := by
  apply ctot_lucas_of_factors 2705071804219 2 [2, 3, 3, 7, 19, 13723, 82339]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_82339
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2734545008539 : Nat.Prime 2734545008539 := by
  apply ctot_lucas_of_factors 2734545008539 2 [2, 3, 3, 7, 19, 43, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2767779056899 : Nat.Prime 2767779056899 := by
  apply ctot_lucas_of_factors 2767779056899 3 [2, 3, 3, 19, 8092921219]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_8092921219
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2767780707163 : Nat.Prime 2767780707163 := by
  apply ctot_lucas_of_factors 2767780707163 5 [2, 3, 19, 14479, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2768060716999 : Nat.Prime 2768060716999 := by
  apply ctot_lucas_of_factors 2768060716999 3 [2, 3, 98299, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2841298387243 : Nat.Prime 2841298387243 := by
  apply ctot_lucas_of_factors 2841298387243 2 [2, 3, 7, 127, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2854059533503 : Nat.Prime 2854059533503 := by
  apply ctot_lucas_of_factors 2854059533503 3 [2, 3, 19, 25035609943]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_25035609943
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2899340781523 : Nat.Prime 2899340781523 := by
  apply ctot_lucas_of_factors 2899340781523 2 [2, 3, 19, 5419, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2920917130723 : Nat.Prime 2920917130723 := by
  apply ctot_lucas_of_factors 2920917130723 2 [2, 3, 3, 127, 1277741527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1277741527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2921118877099 : Nat.Prime 2921118877099 := by
  apply ctot_lucas_of_factors 2921118877099 3 [2, 3, 3, 14479, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2921812143919 : Nat.Prime 2921812143919 := by
  apply ctot_lucas_of_factors 2921812143919 3 [2, 3, 19, 43, 127, 4693267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4693267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2922396446143 : Nat.Prime 2922396446143 := by
  apply ctot_lucas_of_factors 2922396446143 6 [2, 3, 3, 2287, 4903, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_2928888982783 : Nat.Prime 2928888982783 := by
  apply ctot_lucas_of_factors 2928888982783 3 [2, 3, 3, 7, 43, 540584899]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_540584899
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3011091672679 : Nat.Prime 3011091672679 := by
  apply ctot_lucas_of_factors 3011091672679 6 [2, 3, 14479, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3058500914407 : Nat.Prime 3058500914407 := by
  apply ctot_lucas_of_factors 3058500914407 6 [2, 3, 3, 7, 43, 564507367]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_564507367
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3155648807347 : Nat.Prime 3155648807347 := by
  apply ctot_lucas_of_factors 3155648807347 2 [2, 3, 7, 19, 3954447127]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_3954447127
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3179290783399 : Nat.Prime 3179290783399 := by
  apply ctot_lucas_of_factors 3179290783399 3 [2, 3, 2287, 231692959]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_231692959
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3229954383367 : Nat.Prime 3229954383367 := by
  apply ctot_lucas_of_factors 3229954383367 5 [2, 3, 3, 2287, 5419, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3306053109979 : Nat.Prime 3306053109979 := by
  apply ctot_lucas_of_factors 3306053109979 7 [2, 3, 3, 19, 43, 2287, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3354450651259 : Nat.Prime 3354450651259 := by
  apply ctot_lucas_of_factors 3354450651259 2 [2, 3, 7, 127, 628880887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_628880887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3355719367543 : Nat.Prime 3355719367543 := by
  apply ctot_lucas_of_factors 3355719367543 5 [2, 3, 19, 127, 2287, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3407074947559 : Nat.Prime 3407074947559 := by
  apply ctot_lucas_of_factors 3407074947559 3 [2, 3, 3, 19, 43, 231679243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_231679243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3420840188743 : Nat.Prime 3420840188743 := by
  apply ctot_lucas_of_factors 3420840188743 3 [2, 3, 43, 547, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3462209476867 : Nat.Prime 3462209476867 := by
  apply ctot_lucas_of_factors 3462209476867 2 [2, 3, 3, 7, 19, 43, 33632623]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_33632623
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3512963291923 : Nat.Prime 3512963291923 := by
  apply ctot_lucas_of_factors 3512963291923 3 [2, 3, 3, 7, 19, 14479, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_3765689629147 : Nat.Prime 3765689629147 := by
  apply ctot_lucas_of_factors 3765689629147 5 [2, 3, 3, 43, 4865232079]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4865232079
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5101012914847 : Nat.Prime 5101012914847 := by
  apply ctot_lucas_of_factors 5101012914847 11 [2, 3, 43, 19771367887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_19771367887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5141498324299 : Nat.Prime 5141498324299 := by
  apply ctot_lucas_of_factors 5141498324299 2 [2, 3, 7, 127, 963910447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_963910447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5773040306503 : Nat.Prime 5773040306503 := by
  apply ctot_lucas_of_factors 5773040306503 6 [2, 3, 7, 19, 43, 168241543]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_168241543
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5845218835507 : Nat.Prime 5845218835507 := by
  apply ctot_lucas_of_factors 5845218835507 3 [2, 3, 4903, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5935042138723 : Nat.Prime 5935042138723 := by
  apply ctot_lucas_of_factors 5935042138723 3 [2, 3, 989173689787]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_989173689787
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5951181733687 : Nat.Prime 5951181733687 := by
  apply ctot_lucas_of_factors 5951181733687 3 [2, 3, 3, 7, 43, 1098409327]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1098409327
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_5998413105259 : Nat.Prime 5998413105259 := by
  apply ctot_lucas_of_factors 5998413105259 2 [2, 3, 7, 127, 1124561887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1124561887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6092758176919 : Nat.Prime 6092758176919 := by
  apply ctot_lucas_of_factors 6092758176919 3 [2, 3, 7, 43, 127, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6165975713299 : Nat.Prime 6165975713299 := by
  apply ctot_lucas_of_factors 6165975713299 2 [2, 3, 19, 14479, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6166806527059 : Nat.Prime 6166806527059 := by
  apply ctot_lucas_of_factors 6166806527059 2 [2, 3, 19, 4903, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6458151132079 : Nat.Prime 6458151132079 := by
  apply ctot_lucas_of_factors 6458151132079 3 [2, 3, 19, 56650448527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_56650448527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6460379536939 : Nat.Prime 6460379536939 := by
  apply ctot_lucas_of_factors 6460379536939 2 [2, 3, 5419, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6814577518423 : Nat.Prime 6814577518423 := by
  apply ctot_lucas_of_factors 6814577518423 3 [2, 3, 304039, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_304039
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6814622693023 : Nat.Prime 6814622693023 := by
  apply ctot_lucas_of_factors 6814622693023 3 [2, 3, 14479, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6815474518123 : Nat.Prime 6815474518123 := by
  apply ctot_lucas_of_factors 6815474518123 3 [2, 3, 3, 127, 2981397427]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2981397427
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6815811129343 : Nat.Prime 6815811129343 := by
  apply ctot_lucas_of_factors 6815811129343 5 [2, 3, 14479, 78456283]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_78456283
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6815822075467 : Nat.Prime 6815822075467 := by
  apply ctot_lucas_of_factors 6815822075467 2 [2, 3, 127, 14479, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6817536100159 : Nat.Prime 6817536100159 := by
  apply ctot_lucas_of_factors 6817536100159 3 [2, 3, 7, 19, 2287, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6818925040999 : Nat.Prime 6818925040999 := by
  apply ctot_lucas_of_factors 6818925040999 3 [2, 3, 7, 2287, 4903, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6868637659447 : Nat.Prime 6868637659447 := by
  apply ctot_lucas_of_factors 6868637659447 3 [2, 3, 19, 43, 127, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6922679704867 : Nat.Prime 6922679704867 := by
  apply ctot_lucas_of_factors 6922679704867 5 [2, 3, 3, 19, 20241753523]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_20241753523
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6922803560767 : Nat.Prime 6922803560767 := by
  apply ctot_lucas_of_factors 6922803560767 5 [2, 3, 127, 9085044043]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_9085044043
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6924091919887 : Nat.Prime 6924091919887 := by
  apply ctot_lucas_of_factors 6924091919887 3 [2, 3, 3, 127, 4903, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_6925832994799 : Nat.Prime 6925832994799 := by
  apply ctot_lucas_of_factors 6925832994799 3 [2, 3, 3, 19, 4903, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7137465440239 : Nat.Prime 7137465440239 := by
  apply ctot_lucas_of_factors 7137465440239 6 [2, 3, 3, 7, 19, 2981397427]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2981397427
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7137487208923 : Nat.Prime 7137487208923 := by
  apply ctot_lucas_of_factors 7137487208923 2 [2, 3, 7, 4903, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7139926413583 : Nat.Prime 7139926413583 := by
  apply ctot_lucas_of_factors 7139926413583 5 [2, 3, 13723, 86714839]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_86714839
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7251203252779 : Nat.Prime 7251203252779 := by
  apply ctot_lucas_of_factors 7251203252779 2 [2, 3, 19, 5419, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7418345134579 : Nat.Prime 7418345134579 := by
  apply ctot_lucas_of_factors 7418345134579 11 [2, 3, 7, 127, 1390765867]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1390765867
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7533264923287 : Nat.Prime 7533264923287 := by
  apply ctot_lucas_of_factors 7533264923287 3 [2, 3, 14479, 86714839]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_86714839
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7533265519207 : Nat.Prime 7533265519207 := by
  apply ctot_lucas_of_factors 7533265519207 3 [2, 3, 3, 7, 5419, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7534723483267 : Nat.Prime 7534723483267 := by
  apply ctot_lucas_of_factors 7534723483267 2 [2, 3, 7, 2287, 78442579]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_78442579
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7591204380427 : Nat.Prime 7591204380427 := by
  apply ctot_lucas_of_factors 7591204380427 2 [2, 3, 19, 127, 524326867]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_524326867
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7652931995647 : Nat.Prime 7652931995647 := by
  apply ctot_lucas_of_factors 7652931995647 3 [2, 3, 3, 7, 5419, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7710750893203 : Nat.Prime 7710750893203 := by
  apply ctot_lucas_of_factors 7710750893203 3 [2, 3, 7, 43, 4269518767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4269518767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7712174064319 : Nat.Prime 7712174064319 := by
  apply ctot_lucas_of_factors 7712174064319 6 [2, 3, 19, 127, 5419, 98299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_98299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7715825292397 : Nat.Prime 7715825292397 := by
  apply ctot_lucas_of_factors 7715825292397 5 [2, 3, 2, 13, 157, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7788211855747 : Nat.Prime 7788211855747 := by
  apply ctot_lucas_of_factors 7788211855747 2 [2, 3, 7, 1093, 3613, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7832180040067 : Nat.Prime 7832180040067 := by
  apply ctot_lucas_of_factors 7832180040067 2 [2, 3, 3, 43, 10119095659]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_10119095659
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7949841510103 : Nat.Prime 7949841510103 := by
  apply ctot_lucas_of_factors 7949841510103 3 [2, 3, 19, 69735451843]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_69735451843
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_7950338309887 : Nat.Prime 7950338309887 := by
  apply ctot_lucas_of_factors 7950338309887 3 [2, 3, 7, 43, 14479, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8329307732047 : Nat.Prime 8329307732047 := by
  apply ctot_lucas_of_factors 8329307732047 3 [2, 3, 3, 7, 5419, 12198859]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_12198859
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8393863411123 : Nat.Prime 8393863411123 := by
  apply ctot_lucas_of_factors 8393863411123 5 [2, 3, 7, 127, 1573652683]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1573652683
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_8630132398579 : Nat.Prime 8630132398579 := by
  apply ctot_lucas_of_factors 8630132398579 2 [2, 3, 3, 19, 127, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9180758617507 : Nat.Prime 9180758617507 := by
  apply ctot_lucas_of_factors 9180758617507 2 [2, 3, 3, 7, 19, 2287, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9248322309859 : Nat.Prime 9248322309859 := by
  apply ctot_lucas_of_factors 9248322309859 2 [2, 3, 3, 19, 27041878099]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_27041878099
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9248324177179 : Nat.Prime 9248324177179 := by
  apply ctot_lucas_of_factors 9248324177179 3 [2, 3, 3, 19, 43, 127, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_9988551309619 : Nat.Prime 9988551309619 := by
  apply ctot_lucas_of_factors 9988551309619 7 [2, 3, 3, 7, 19, 13723, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_12569598833053 : Nat.Prime 12569598833053 := by
  apply ctot_lucas_of_factors 12569598833053 2 [2, 3, 2, 79, 547, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_13441262531659 : Nat.Prime 13441262531659 := by
  apply ctot_lucas_of_factors 13441262531659 3 [2, 3, 13, 547, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14175267033583 : Nat.Prime 14175267033583 := by
  apply ctot_lucas_of_factors 14175267033583 5 [2, 3, 3, 19, 43, 963910447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_963910447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14614810182367 : Nat.Prime 14614810182367 := by
  apply ctot_lucas_of_factors 14614810182367 3 [2, 3, 19, 128200089319]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_128200089319
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14847701192539 : Nat.Prime 14847701192539 := by
  apply ctot_lucas_of_factors 14847701192539 2 [2, 3, 19, 4903, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_14847990312643 : Nat.Prime 14847990312643 := by
  apply ctot_lucas_of_factors 14847990312643 2 [2, 3, 43, 4903, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_15310554229843 : Nat.Prime 15310554229843 := by
  apply ctot_lucas_of_factors 15310554229843 2 [2, 3, 43, 13723, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_15900785472643 : Nat.Prime 15900785472643 := by
  apply ctot_lucas_of_factors 15900785472643 2 [2, 3, 7, 101347, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_101347
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_15902770236307 : Nat.Prime 15902770236307 := by
  apply ctot_lucas_of_factors 15902770236307 2 [2, 3, 19, 127, 1098409327]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1098409327
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_16153211254867 : Nat.Prime 16153211254867 := by
  apply ctot_lucas_of_factors 16153211254867 11 [2, 3, 7, 19, 20242119367]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_20242119367
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_16154034997759 : Nat.Prime 16154034997759 := by
  apply ctot_lucas_of_factors 16154034997759 6 [2, 3, 7, 43, 14479, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_16407270052027 : Nat.Prime 16407270052027 := by
  apply ctot_lucas_of_factors 16407270052027 2 [2, 3, 7, 19, 20560488787]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_20560488787
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_17044842531319 : Nat.Prime 17044842531319 := by
  apply ctot_lucas_of_factors 17044842531319 3 [2, 3, 7, 405829584079]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_405829584079
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_17053367929207 : Nat.Prime 17053367929207 := by
  apply ctot_lucas_of_factors 17053367929207 3 [2, 3, 7, 43, 13723, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_17450646754987 : Nat.Prime 17450646754987 := by
  apply ctot_lucas_of_factors 17450646754987 2 [2, 3, 3, 43, 22546055239]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_22546055239
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_17535656506519 : Nat.Prime 17535656506519 := by
  apply ctot_lucas_of_factors 17535656506519 6 [2, 3, 3, 4903, 13723, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_17805126416167 : Nat.Prime 17805126416167 := by
  apply ctot_lucas_of_factors 17805126416167 5 [2, 3, 3, 989173689787]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_989173689787
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_17991752114239 : Nat.Prime 17991752114239 := by
  apply ctot_lucas_of_factors 17991752114239 3 [2, 3, 7, 19, 43, 524326867]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_524326867
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_18278300406607 : Nat.Prime 18278300406607 := by
  apply ctot_lucas_of_factors 18278300406607 3 [2, 3, 19, 43, 5419, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_18798696216799 : Nat.Prime 18798696216799 := by
  apply ctot_lucas_of_factors 18798696216799 3 [2, 3, 19, 43, 2287, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19227141159307 : Nat.Prime 19227141159307 := by
  apply ctot_lucas_of_factors 19227141159307 3 [2, 3, 127, 2287, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19376421137443 : Nat.Prime 19376421137443 := by
  apply ctot_lucas_of_factors 19376421137443 22 [2, 3, 3, 13723, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19529930783863 : Nat.Prime 19529930783863 := by
  apply ctot_lucas_of_factors 19529930783863 5 [2, 3, 3, 43, 2287, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_19840165169743 : Nat.Prime 19840165169743 := by
  apply ctot_lucas_of_factors 19840165169743 5 [2, 3, 3, 43, 2287, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20446619911723 : Nat.Prime 20446619911723 := by
  apply ctot_lucas_of_factors 20446619911723 2 [2, 3, 3, 4903, 231679243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_231679243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20447434980703 : Nat.Prime 20447434980703 := by
  apply ctot_lucas_of_factors 20447434980703 5 [2, 3, 3, 19, 5419, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20451219977239 : Nat.Prime 20451219977239 := by
  apply ctot_lucas_of_factors 20451219977239 3 [2, 3, 19, 179396666467]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_179396666467
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20455363046863 : Nat.Prime 20455363046863 := by
  apply ctot_lucas_of_factors 20455363046863 21 [2, 3, 3, 19, 2287, 26152603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_26152603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20768410769023 : Nat.Prime 20768410769023 := by
  apply ctot_lucas_of_factors 20768410769023 6 [2, 3, 3, 7, 43, 3833224579]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_3833224579
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_20768632576399 : Nat.Prime 20768632576399 := by
  apply ctot_lucas_of_factors 20768632576399 3 [2, 3, 3, 7, 98299, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21077641100743 : Nat.Prime 21077641100743 := by
  apply ctot_lucas_of_factors 21077641100743 5 [2, 3, 19, 184891588603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_184891588603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21579418723003 : Nat.Prime 21579418723003 := by
  apply ctot_lucas_of_factors 21579418723003 2 [2, 3, 7, 19, 27041878099]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_27041878099
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21593662116127 : Nat.Prime 21593662116127 := by
  apply ctot_lucas_of_factors 21593662116127 6 [2, 3, 2287, 1573652683]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_1573652683
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_21928175742259 : Nat.Prime 21928175742259 := by
  apply ctot_lucas_of_factors 21928175742259 10 [2, 3, 3, 2287, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22594367623843 : Nat.Prime 22594367623843 := by
  apply ctot_lucas_of_factors 22594367623843 2 [2, 3, 3, 7, 179320377967]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_179320377967
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22604177365687 : Nat.Prime 22604177365687 := by
  apply ctot_lucas_of_factors 22604177365687 7 [2, 3, 3, 7, 2287, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_22783376641183 : Nat.Prime 22783376641183 := by
  apply ctot_lucas_of_factors 22783376641183 5 [2, 3, 19, 127, 2287, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23132286292447 : Nat.Prime 23132286292447 := by
  apply ctot_lucas_of_factors 23132286292447 3 [2, 3, 3, 19, 98299, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23136286867543 : Nat.Prime 23136286867543 := by
  apply ctot_lucas_of_factors 23136286867543 3 [2, 3, 3, 19, 127, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23296340163979 : Nat.Prime 23296340163979 := by
  apply ctot_lucas_of_factors 23296340163979 2 [2, 3, 3, 7, 184891588603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_184891588603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23481386214427 : Nat.Prime 23481386214427 := by
  apply ctot_lucas_of_factors 23481386214427 5 [2, 3, 3, 7, 127, 14479, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_23849767154683 : Nat.Prime 23849767154683 := by
  apply ctot_lucas_of_factors 23849767154683 5 [2, 3, 3, 7, 19, 98299, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24225115007647 : Nat.Prime 24225115007647 := by
  apply ctot_lucas_of_factors 24225115007647 6 [2, 3, 3, 7, 19, 10119095659]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_10119095659
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_24980088820117 : Nat.Prime 24980088820117 := by
  apply ctot_lucas_of_factors 24980088820117 5 [2, 3, 2, 157, 547, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_25521575967157 : Nat.Prime 25521575967157 := by
  apply ctot_lucas_of_factors 25521575967157 2 [2, 3, 2, 43, 157, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_157
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_36557267576803 : Nat.Prime 36557267576803 := by
  apply ctot_lucas_of_factors 36557267576803 5 [2, 3, 7, 43, 20242119367]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_20242119367
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_38588216590519 : Nat.Prime 38588216590519 := by
  apply ctot_lucas_of_factors 38588216590519 3 [2, 3, 7, 19, 43, 1124561887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1124561887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_38588216785567 : Nat.Prime 38588216785567 := by
  apply ctot_lucas_of_factors 38588216785567 3 [2, 3, 7, 43, 127, 168241543]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_168241543
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_39683222070307 : Nat.Prime 39683222070307 := by
  apply ctot_lucas_of_factors 39683222070307 3 [2, 3, 43, 13723, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40422289928623 : Nat.Prime 40422289928623 := by
  apply ctot_lucas_of_factors 40422289928623 3 [2, 3, 7, 43, 5419, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_40913550275407 : Nat.Prime 40913550275407 := by
  apply ctot_lucas_of_factors 40913550275407 3 [2, 3, 4903, 1390765867]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_1390765867
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_41544551519323 : Nat.Prime 41544551519323 := by
  apply ctot_lucas_of_factors 41544551519323 2 [2, 3, 6924091919887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_6924091919887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_41555022750727 : Nat.Prime 41555022750727 := by
  apply ctot_lucas_of_factors 41555022750727 3 [2, 3, 1676827, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_1676827
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_41866912225483 : Nat.Prime 41866912225483 := by
  apply ctot_lucas_of_factors 41866912225483 3 [2, 3, 19, 98299, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_41887682394703 : Nat.Prime 41887682394703 := by
  apply ctot_lucas_of_factors 41887682394703 3 [2, 3, 43, 2287, 4903, 14479]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_14479
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_42544393646803 : Nat.Prime 42544393646803 := by
  apply ctot_lucas_of_factors 42544393646803 2 [2, 3, 43, 4903, 33632623]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_33632623
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43507289943367 : Nat.Prime 43507289943367 := by
  apply ctot_lucas_of_factors 43507289943367 3 [2, 3, 617767, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_617767
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43508064725299 : Nat.Prime 43508064725299 := by
  apply ctot_lucas_of_factors 43508064725299 2 [2, 3, 3, 4903, 492986887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_492986887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43844444960443 : Nat.Prime 43844444960443 := by
  apply ctot_lucas_of_factors 43844444960443 5 [2, 3, 7, 43, 24277101307]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_24277101307
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43844564283379 : Nat.Prime 43844564283379 := by
  apply ctot_lucas_of_factors 43844564283379 3 [2, 3, 43, 4903, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43852511732587 : Nat.Prime 43852511732587 := by
  apply ctot_lucas_of_factors 43852511732587 3 [2, 3, 19, 4903, 78456283]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_78456283
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43853366737339 : Nat.Prime 43853366737339 := by
  apply ctot_lucas_of_factors 43853366737339 11 [2, 3, 127, 4903, 11737783]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_11737783
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_43870647037447 : Nat.Prime 43870647037447 := by
  apply ctot_lucas_of_factors 43870647037447 3 [2, 3, 3, 43, 13723, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_44534018715379 : Nat.Prime 44534018715379 := by
  apply ctot_lucas_of_factors 44534018715379 3 [2, 3, 19, 43, 9084867139]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_9084867139
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45216315167119 : Nat.Prime 45216315167119 := by
  apply ctot_lucas_of_factors 45216315167119 13 [2, 3, 617767, 12198859]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_617767
    · exact ctot_cert_prime_12198859
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45569838100939 : Nat.Prime 45569838100939 := by
  apply ctot_lucas_of_factors 45569838100939 2 [2, 3, 43, 14479, 12198859]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_12198859
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45569838495679 : Nat.Prime 45569838495679 := by
  apply ctot_lucas_of_factors 45569838495679 3 [2, 3, 7, 43, 2287, 11032999]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_11032999
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45575994788647 : Nat.Prime 45575994788647 := by
  apply ctot_lucas_of_factors 45575994788647 6 [2, 3, 7, 127, 2287, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_45931662689527 : Nat.Prime 45931662689527 := by
  apply ctot_lucas_of_factors 45931662689527 3 [2, 3, 3, 43, 13723, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_46272574238767 : Nat.Prime 46272574238767 := by
  apply ctot_lucas_of_factors 46272574238767 3 [2, 3, 127, 60725163043]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_60725163043
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_46273484872963 : Nat.Prime 46273484872963 := by
  apply ctot_lucas_of_factors 46273484872963 2 [2, 3, 3, 127, 20242119367]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_20242119367
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_46273947360523 : Nat.Prime 46273947360523 := by
  apply ctot_lucas_of_factors 46273947360523 2 [2, 3, 7, 98299, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47001275684443 : Nat.Prime 47001275684443 := by
  apply ctot_lucas_of_factors 47001275684443 2 [2, 3, 3, 43, 60725162383]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_60725162383
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47001829829743 : Nat.Prime 47001829829743 := by
  apply ctot_lucas_of_factors 47001829829743 3 [2, 3, 3, 43, 98299, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47010863867203 : Nat.Prime 47010863867203 := by
  apply ctot_lucas_of_factors 47010863867203 3 [2, 3, 3, 4903, 532676863]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_532676863
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47021837853583 : Nat.Prime 47021837853583 := by
  apply ctot_lucas_of_factors 47021837853583 3 [2, 3, 3, 43, 2287, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47355900292303 : Nat.Prime 47355900292303 := by
  apply ctot_lucas_of_factors 47355900292303 3 [2, 3, 7, 19, 13723, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47702356417927 : Nat.Prime 47702356417927 := by
  apply ctot_lucas_of_factors 47702356417927 3 [2, 3, 3, 7, 101347, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_101347
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47710754528263 : Nat.Prime 47710754528263 := by
  apply ctot_lucas_of_factors 47710754528263 3 [2, 3, 7, 127, 14479, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47722751480167 : Nat.Prime 47722751480167 := by
  apply ctot_lucas_of_factors 47722751480167 3 [2, 3, 7, 19, 14479, 4130323]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_4130323
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_47729182530247 : Nat.Prime 47729182530247 := by
  apply ctot_lucas_of_factors 47729182530247 3 [2, 3, 7, 19, 4903, 12198859]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_12198859
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48458757934063 : Nat.Prime 48458757934063 := by
  apply ctot_lucas_of_factors 48458757934063 10 [2, 3, 3, 7, 19, 20241753523]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_20241753523
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48459624925363 : Nat.Prime 48459624925363 := by
  apply ctot_lucas_of_factors 48459624925363 3 [2, 3, 7, 127, 9085044043]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_9085044043
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48459720117859 : Nat.Prime 48459720117859 := by
  apply ctot_lucas_of_factors 48459720117859 3 [2, 3, 7, 688087, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_688087
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48462036332767 : Nat.Prime 48462036332767 := by
  apply ctot_lucas_of_factors 48462036332767 3 [2, 3, 7, 43, 5419, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48462039519139 : Nat.Prime 48462039519139 := by
  apply ctot_lucas_of_factors 48462039519139 3 [2, 3, 3, 7, 19, 5419, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48480819226603 : Nat.Prime 48480819226603 := by
  apply ctot_lucas_of_factors 48480819226603 2 [2, 3, 7, 19, 60752906299]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_60752906299
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48480819513967 : Nat.Prime 48480819513967 := by
  apply ctot_lucas_of_factors 48480819513967 3 [2, 3, 3, 7, 2287, 168241543]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_168241543
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_48844381608223 : Nat.Prime 48844381608223 := by
  apply ctot_lucas_of_factors 48844381608223 5 [2, 3, 43, 127, 4903, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_51156375732379 : Nat.Prime 51156375732379 := by
  apply ctot_lucas_of_factors 51156375732379 2 [2, 3, 3, 7, 406002982003]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_406002982003
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_52580139787783 : Nat.Prime 52580139787783 := by
  apply ctot_lucas_of_factors 52580139787783 3 [2, 3, 3, 2921118877099]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_2921118877099
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_52723199373643 : Nat.Prime 52723199373643 := by
  apply ctot_lucas_of_factors 52723199373643 3 [2, 3, 3, 7, 418438090267]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_418438090267
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_52752798495223 : Nat.Prime 52752798495223 := by
  apply ctot_lucas_of_factors 52752798495223 5 [2, 3, 7, 2287, 5419, 101347]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_101347
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_53560122285727 : Nat.Prime 53560122285727 := by
  apply ctot_lucas_of_factors 53560122285727 3 [2, 3, 3, 7, 5419, 78442579]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_78442579
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_53560150375663 : Nat.Prime 53560150375663 := by
  apply ctot_lucas_of_factors 53560150375663 5 [2, 3, 3, 7, 98299, 4324363]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_4324363
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_53563293181063 : Nat.Prime 53563293181063 := by
  apply ctot_lucas_of_factors 53563293181063 3 [2, 3, 3, 7, 5419, 78447223]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_5419
    · exact ctot_cert_prime_78447223
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_53570519807743 : Nat.Prime 53570519807743 := by
  apply ctot_lucas_of_factors 53570519807743 5 [2, 3, 3, 7, 4903, 86714839]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_86714839
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_53975256245107 : Nat.Prime 53975256245107 := by
  apply ctot_lucas_of_factors 53975256245107 5 [2, 3, 7, 127, 10119095659]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_10119095659
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_55497425483719 : Nat.Prime 55497425483719 := by
  apply ctot_lucas_of_factors 55497425483719 3 [2, 3, 3, 19, 127, 1277741527]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_1277741527
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_55497453587803 : Nat.Prime 55497453587803 := by
  apply ctot_lucas_of_factors 55497453587803 5 [2, 3, 3, 127, 24277101307]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_24277101307
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_55514218879807 : Nat.Prime 55514218879807 := by
  apply ctot_lucas_of_factors 55514218879807 6 [2, 3, 19, 43, 2287, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_55649073602599 : Nat.Prime 55649073602599 := by
  apply ctot_lucas_of_factors 55649073602599 3 [2, 3, 7, 43, 101347, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_101347
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_56524879230247 : Nat.Prime 56524879230247 := by
  apply ctot_lucas_of_factors 56524879230247 3 [2, 3, 3, 7, 43, 10432794247]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_10432794247
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_58597697129239 : Nat.Prime 58597697129239 := by
  apply ctot_lucas_of_factors 58597697129239 3 [2, 3, 3, 127, 2287, 11208259]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_11208259
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_59931309586807 : Nat.Prime 59931309586807 := by
  apply ctot_lucas_of_factors 59931309586807 3 [2, 3, 3, 7, 13723, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_60380707669147 : Nat.Prime 60380707669147 := by
  apply ctot_lucas_of_factors 60380707669147 2 [2, 3, 3, 14479, 231679243]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_231679243
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61331615841007 : Nat.Prime 61331615841007 := by
  apply ctot_lucas_of_factors 61331615841007 3 [2, 3, 3, 7, 98299, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_98299
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61354176935167 : Nat.Prime 61354176935167 := by
  apply ctot_lucas_of_factors 61354176935167 3 [2, 3, 3, 19, 2287, 78442579]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_78442579
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61354195706863 : Nat.Prime 61354195706863 := by
  apply ctot_lucas_of_factors 61354195706863 6 [2, 3, 3, 19, 2287, 78442603]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_78442603
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61357810300543 : Nat.Prime 61357810300543 := by
  apply ctot_lucas_of_factors 61357810300543 6 [2, 3, 3, 7, 14479, 33632623]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_14479
    · exact ctot_cert_prime_33632623
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61358243759083 : Nat.Prime 61358243759083 := by
  apply ctot_lucas_of_factors 61358243759083 2 [2, 3, 3, 19, 43, 13723, 304039]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_304039
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_61366123390699 : Nat.Prime 61366123390699 := by
  apply ctot_lucas_of_factors 61366123390699 2 [2, 3, 3, 7, 127, 2287, 1676827]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_1676827
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_63228765872599 : Nat.Prime 63228765872599 := by
  apply ctot_lucas_of_factors 63228765872599 3 [2, 3, 304039, 34660447]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_304039
    · exact ctot_cert_prime_34660447
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_63232936071523 : Nat.Prime 63232936071523 := by
  apply ctot_lucas_of_factors 63232936071523 2 [2, 3, 7, 304039, 4951819]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_304039
    · exact ctot_cert_prime_4951819
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_66789704536003 : Nat.Prime 66789704536003 := by
  apply ctot_lucas_of_factors 66789704536003 3 [2, 3, 3, 7, 19, 2287, 12198859]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_12198859
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_67824358183207 : Nat.Prime 67824358183207 := by
  apply ctot_lucas_of_factors 67824358183207 3 [2, 3, 3, 19, 2287, 86714839]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_86714839
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_68350129923547 : Nat.Prime 68350129923547 := by
  apply ctot_lucas_of_factors 68350129923547 2 [2, 3, 3, 19, 127, 2287, 688087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_19
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_2287
    · exact ctot_cert_prime_688087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_69914764081807 : Nat.Prime 69914764081807 := by
  apply ctot_lucas_of_factors 69914764081807 3 [2, 3, 7, 1664637240043]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_1664637240043
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_86952984332443 : Nat.Prime 86952984332443 := by
  apply ctot_lucas_of_factors 86952984332443 2 [2, 3, 547, 1093, 3613, 6709]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_547
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_6709
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_87895533800563 : Nat.Prime 87895533800563 := by
  apply ctot_lucas_of_factors 87895533800563 2 [2, 3, 79, 1093, 3613, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_79
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_3613
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_88837842458923 : Nat.Prime 88837842458923 := by
  apply ctot_lucas_of_factors 88837842458923 5 [2, 3, 43, 1093, 6709, 46957]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_1093
    · exact ctot_cert_prime_6709
    · exact ctot_cert_prime_46957
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_92594176651807 : Nat.Prime 92594176651807 := by
  apply ctot_lucas_of_factors 92594176651807 3 [2, 3, 13723, 1124561887]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_1124561887
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_94050529203427 : Nat.Prime 94050529203427 := by
  apply ctot_lucas_of_factors 94050529203427 3 [2, 3, 43, 13723, 26563939]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_26563939
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_96924235932763 : Nat.Prime 96924235932763 := by
  apply ctot_lucas_of_factors 96924235932763 2 [2, 3, 7, 617767, 3735583]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_617767
    · exact ctot_cert_prime_3735583
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_96939016745059 : Nat.Prime 96939016745059 := by
  apply ctot_lucas_of_factors 96939016745059 3 [2, 3, 3, 4903, 1098409327]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_1098409327
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_96968705172739 : Nat.Prime 96968705172739 := by
  apply ctot_lucas_of_factors 96968705172739 7 [2, 3, 7, 13723, 168241543]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_13723
    · exact ctot_cert_prime_168241543
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_99245158131643 : Nat.Prime 99245158131643 := by
  apply ctot_lucas_of_factors 99245158131643 2 [2, 3, 43, 4903, 78456283]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_78456283
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_99245317518367 : Nat.Prime 99245317518367 := by
  apply ctot_lucas_of_factors 99245317518367 3 [2, 3, 43, 127, 4903, 617767]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_127
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_617767
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem ctot_cert_prime_99247111251499 : Nat.Prime 99247111251499 := by
  apply ctot_lucas_of_factors 99247111251499 2 [2, 3, 3, 7, 43, 4903, 3736087]
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ctot_cert_prime_2
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_3
    · exact ctot_cert_prime_7
    · exact ctot_cert_prime_43
    · exact ctot_cert_prime_4903
    · exact ctot_cert_prime_3736087
  · exact ctot_pow_eq_one (by decide +kernel) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ctot_pow_ne_one (by decide) (by decide +kernel) (by decide)

end OpenProofs.Lib.Carmichael
