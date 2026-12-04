import OpenProofs.Lib.P394Imported.HierarchyBundle03
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds

/-! MIT-licensed consecutive-product hierarchy; dependency-ordered source sections.
See the import provenance and license. -/

/- Source unit: CardMediumDecomposition.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/CardMediumDecomposition.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Cardinality-truncated medium-prime decomposition

The root-box hypotheses depend on the number of selected primes, so this
version truncates that cardinality directly instead of only truncating their
product.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Prime subsets of cardinality at most `S`. -/
def boundedPrimeSubsets (P : Finset ℕ) (S : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun T ↦ T.card ≤ S)

/-- Good integers have no squared selected prime and at most `S` distinct
selected prime divisors. -/
noncomputable def cardGoodMediumNumbers
    (P : Finset ℕ) (X S : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (fun n ↦
    n ≠ 0 ∧ noSquaredPrime P n ∧ (badPrimeSet P n).card ≤ S)

/-- Fiber of cardinality-truncated good integers with selected-prime set `T`. -/
noncomputable def cardGoodMediumFiber
    (P : Finset ℕ) (X S : ℕ) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact (cardGoodMediumNumbers P X S).filter (fun n ↦ badPrimeSet P n = T)

/-- Quotients from a fixed cardinality-truncated fiber are admissible starts. -/
theorem div_primeProduct_image_cardGoodFiber_subset
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {X S : ℕ} {T : Finset ℕ} :
    (cardGoodMediumFiber P X S T).image (fun n ↦ n / primeProduct T) ⊆
      admissibleMediumStarts P X T := by
  classical
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  have hnf := Finset.mem_filter.mp hn
  have hng : n ∈ Finset.range (X + 1) ∧
      (n ≠ 0 ∧ noSquaredPrime P n ∧ (badPrimeSet P n).card ≤ S) := by
    simpa [cardGoodMediumNumbers] using hnf.1
  have hnpos : 0 < n := Nat.pos_of_ne_zero hng.2.1
  have hT : badPrimeSet P n = T := hnf.2
  have hdecomp := mediumPrime_decomposition P hprime hnpos hng.2.2.1
  dsimp at hdecomp
  have hqeq : primePart P n = primeProduct T := by
    rw [primePart_eq_primeProduct, hT]
  unfold admissibleMediumStarts
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · apply Nat.lt_succ_iff.mpr
    apply Nat.div_le_div_right
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hng.1)
  rw [← hqeq]
  exact ⟨hdecomp.2.2.1, hdecomp.2.2.2.2.1,
    by simpa [hT] using hdecomp.2.2.2.2.2⟩

/-- Quotienting is injective on a fixed cardinality-truncated fiber. -/
theorem div_primeProduct_injective_cardGoodFiber
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {X S : ℕ} {T : Finset ℕ} :
    Set.InjOn (fun n ↦ n / primeProduct T)
      (↑(cardGoodMediumFiber P X S T)) := by
  classical
  intro n hn r hr heq
  have hn' := Finset.mem_filter.mp hn
  have hr' := Finset.mem_filter.mp hr
  have hTn : badPrimeSet P n = T := hn'.2
  have hTr : badPrimeSet P r = T := hr'.2
  have hqn : primePart P n = primeProduct T := by
    rw [primePart_eq_primeProduct, hTn]
  have hqr : primePart P r = primeProduct T := by
    rw [primePart_eq_primeProduct, hTr]
  have hnrec := div_primePart_mul_primePart P hprime n
  have hrrec := div_primePart_mul_primePart P hprime r
  rw [hqn] at hnrec
  rw [hqr] at hrrec
  change n / primeProduct T = r / primeProduct T at heq
  calc
    n = (n / primeProduct T) * primeProduct T := hnrec.symm
    _ = (r / primeProduct T) * primeProduct T := by rw [heq]
    _ = r := hrrec

/-- A fixed good fiber is bounded by the corresponding general-`K` mass. -/
theorem sum_tK_cardGoodMediumFiber_le_tKMul
    (K : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {X S : ℕ} {T : Finset ℕ} :
    (∑ n ∈ cardGoodMediumFiber P X S T, (t K n : ℝ)) ≤
      tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
        (primeProduct T) := by
  classical
  rw [tKMulCoprimeSiftedMass_eq_sum_admissible]
  let f : ℕ → ℕ := fun n ↦ n / primeProduct T
  have hinj : Set.InjOn f (↑(cardGoodMediumFiber P X S T)) :=
    div_primeProduct_injective_cardGoodFiber P hprime
  have hsub : (cardGoodMediumFiber P X S T).image f ⊆
      admissibleMediumStarts P X T :=
    div_primeProduct_image_cardGoodFiber_subset P hprime
  calc
    (∑ n ∈ cardGoodMediumFiber P X S T, (t K n : ℝ)) =
        ∑ m ∈ (cardGoodMediumFiber P X S T).image f,
          (t K (m * primeProduct T) : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hT : badPrimeSet P n = T := hn'.2
      have hrec := div_primePart_mul_primePart P hprime n
      rw [primePart_eq_primeProduct, hT] at hrec
      rw [hrec]
    _ ≤ ∑ m ∈ admissibleMediumStarts P X T,
          (t K (m * primeProduct T) : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro m hm hnot
      positivity

/-- Exact partition of the cardinality-truncated good set. -/
theorem sum_tK_cardGoodMediumNumbers_eq_sum_fibers
    (K : ℕ) (P : Finset ℕ) (X S : ℕ) :
    (∑ n ∈ cardGoodMediumNumbers P X S, (t K n : ℝ)) =
      ∑ T ∈ boundedPrimeSubsets P S,
        ∑ n ∈ cardGoodMediumFiber P X S T, (t K n : ℝ) := by
  classical
  symm
  calc
    (∑ T ∈ boundedPrimeSubsets P S,
        ∑ n ∈ cardGoodMediumFiber P X S T, (t K n : ℝ)) =
      ∑ T ∈ boundedPrimeSubsets P S,
        ∑ n ∈ cardGoodMediumNumbers P X S,
          if badPrimeSet P n = T then (t K n : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      unfold cardGoodMediumFiber
      rw [Finset.sum_filter]
    _ = ∑ n ∈ cardGoodMediumNumbers P X S,
        ∑ T ∈ boundedPrimeSubsets P S,
          if badPrimeSet P n = T then (t K n : ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ cardGoodMediumNumbers P X S, (t K n : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ∈ Finset.range (X + 1) ∧
          (n ≠ 0 ∧ noSquaredPrime P n ∧ (badPrimeSet P n).card ≤ S) := by
        simpa [cardGoodMediumNumbers] using hn
      have hbadBounded : badPrimeSet P n ∈ boundedPrimeSubsets P S := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_powerset.mpr (badPrimeSet_subset P n), hn'.2.2.2⟩
      rw [Finset.sum_eq_single (badPrimeSet P n)]
      · simp
      · intro T hT hTne
        rw [if_neg]
        exact fun h ↦ hTne h.symm
      · exact fun hnot ↦ (hnot hbadBounded).elim

/-- Total cardinality-truncated good contribution is bounded by fixed-subset
masses. -/
theorem sum_tK_cardGoodMediumNumbers_le_sum_tKMul
    (K : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) {X S : ℕ} :
    (∑ n ∈ cardGoodMediumNumbers P X S, (t K n : ℝ)) ≤
      ∑ T ∈ boundedPrimeSubsets P S,
        tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
          (primeProduct T) := by
  rw [sum_tK_cardGoodMediumNumbers_eq_sum_fibers]
  apply Finset.sum_le_sum
  intro T hT
  exact sum_tK_cardGoodMediumFiber_le_tKMul K P hprime

/-- The `t_K` mass of integers with at least `r` selected prime divisors is
bounded by the same factorial tail as their census. -/
theorem sum_tK_manyPrimeDivisors_le_factorial_tail
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (r X : ℕ) :
    (∑ n ∈ manyPrimeDivisors P r X, (t K n : ℝ)) ≤
      (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ r /
          (r.factorial : ℝ)) := by
  have hpoint : ∀ n ∈ manyPrimeDivisors P r X,
      (t K n : ℝ) ≤ (X : ℝ) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn'.2.1
    have hnX : n ≤ X := by
      have := Finset.mem_range.mp hn'.1
      omega
    exact_mod_cast (t_le_self hK hnpos).trans hnX
  have hcard := card_manyPrimeDivisors_le_factorial_tail P hprime r X
  calc
    (∑ n ∈ manyPrimeDivisors P r X, (t K n : ℝ)) ≤
        ∑ _n ∈ manyPrimeDivisors P r X, (X : ℝ) :=
      Finset.sum_le_sum hpoint
    _ = (X : ℝ) * (manyPrimeDivisors P r X).card := by simp [mul_comm]
    _ ≤ (X : ℝ) * ((X : ℝ) *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ r /
          (r.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ r /
          (r.factorial : ℝ)) := by ring

/-- Every positive integer is squared-exceptional, has at least `S+1`
selected prime divisors, or belongs to the cardinality-truncated good set. -/
theorem positiveNumbersUpTo_subset_square_union_many_union_cardGood
    (P : Finset ℕ) (S X : ℕ) :
    positiveNumbersUpTo X ⊆
      squaredPrimeException P X ∪
        (manyPrimeDivisors P (S + 1) X ∪ cardGoodMediumNumbers P X S) := by
  classical
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  by_cases hsq : ∃ p ∈ P, p * p ∣ n
  · apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨hn'.1, hn'.2, hsq⟩
  · apply Finset.mem_union_right
    by_cases hmany : S < (badPrimeSet P n).card
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hn'.1, hn'.2, by omega⟩
    · apply Finset.mem_union_right
      have hno : noSquaredPrime P n := by
        intro p hp hdiv
        exact hsq ⟨p, hp, hdiv⟩
      exact Finset.mem_filter.mpr
        ⟨hn'.1, hn'.2, hno, Nat.le_of_not_gt hmany⟩

/-- Cardinality-truncated three-piece bound. -/
theorem sum_tK_le_card_three_pieces
    (K : ℕ) (P : Finset ℕ) (S X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) ≤
      (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) +
      (∑ n ∈ manyPrimeDivisors P (S + 1) X, (t K n : ℝ)) +
      (∑ n ∈ cardGoodMediumNumbers P X S, (t K n : ℝ)) := by
  classical
  rw [← positiveNumbersUpTo_eq_Icc]
  have hcover := positiveNumbersUpTo_subset_square_union_many_union_cardGood P S X
  calc
    (∑ n ∈ positiveNumbersUpTo X, (t K n : ℝ)) ≤
        ∑ n ∈ squaredPrimeException P X ∪
          (manyPrimeDivisors P (S + 1) X ∪ cardGoodMediumNumbers P X S),
            (t K n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hcover
      intro n hn hnot
      positivity
    _ ≤ (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) +
        ∑ n ∈ manyPrimeDivisors P (S + 1) X ∪
          cardGoodMediumNumbers P X S, (t K n : ℝ) := by
      apply sum_union_le_add
      intro n hn
      positivity
    _ ≤ (∑ n ∈ squaredPrimeException P X, (t K n : ℝ)) +
        ((∑ n ∈ manyPrimeDivisors P (S + 1) X, (t K n : ℝ)) +
          ∑ n ∈ cardGoodMediumNumbers P X S, (t K n : ℝ)) := by
      apply _root_.add_le_add_right
      apply sum_union_le_add
      intro n hn
      positivity
    _ = _ := by ring

/-- Finite reduction with a direct selected-prime-cardinality cutoff. -/
theorem finite_general_card_medium_decomposition
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    {X S y z : ℕ} (hz : z ≠ 0) (hzy : z ≤ y)
    (hPinterval : ∀ p ∈ P, z < p ∧ p ≤ y) :
    (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) ≤
      (X : ℝ) ^ 2 / (z : ℝ) +
      (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ (S + 1) /
          ((S + 1).factorial : ℝ)) +
      ∑ T ∈ boundedPrimeSubsets P S,
        tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
          (primeProduct T) := by
  have hpieces := sum_tK_le_card_three_pieces K P S X
  have hsquare := sum_tK_squaredPrimeException_le K hK P
    (X := X) hz hzy hPinterval
  have hmany := sum_tK_manyPrimeDivisors_le_factorial_tail
    K hK P hprime (S + 1) X
  have hgood := sum_tK_cardGoodMediumNumbers_le_sum_tKMul K P hprime
    (X := X) (S := S)
  linarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: GeneralGlobalMediumSieve.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GeneralGlobalMediumSieve.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Global finite medium-prime sieve for a general block length
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Explicit polynomial factor in the root-box least-hit mean. -/
def generalRootMeanFactor (K r : ℕ) : ℝ :=
  2 + (r : ℝ) *
    (2 + ((((80 : ℝ) * ((K * K - 1 : ℕ) : ℝ) +
      160 * (K : ℝ)) + 2) + 88) * ((K : ℝ) + 1))

lemma generalRootMeanFactor_nonneg (K r : ℕ) :
    0 ≤ generalRootMeanFactor K r := by
  unfold generalRootMeanFactor
  positivity

lemma generalRootMeanFactor_mono {K r s : ℕ} (hrs : r ≤ s) :
    generalRootMeanFactor K r ≤ generalRootMeanFactor K s := by
  unfold generalRootMeanFactor
  have hrsR : (r : ℝ) ≤ s := by exact_mod_cast hrs
  gcongr

/-- Product form of the general root weight. -/
theorem prod_inv_K_prime_eq (K : ℕ) (T : Finset ℕ)
    (hK : 0 < K) (hprime : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) =
      1 / ((primeProduct T : ℝ) * ((K ^ T.card : ℕ) : ℝ)) := by
  induction T using Finset.induction_on with
  | empty => simp [primeProduct]
  | @insert p T hpT ih =>
      have hp : p.Prime := hprime p (Finset.mem_insert_self p T)
      have hTprime : ∀ z ∈ T, z.Prime := by
        intro z hz
        exact hprime z (Finset.mem_insert_of_mem hz)
      rw [Finset.prod_insert hpT, ih hTprime, primeProduct_insert hpT,
        Finset.card_insert_of_notMem hpT, pow_succ]
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      have hqR : (primeProduct T : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.prod_ne_zero_iff.mpr
          (fun z hz ↦ (hTprime z hz).ne_zero))
      push_cast
      field_simp

/-- If every selected prime exceeds `K`, the root count `K^|T|` does not
exceed their product. -/
theorem pow_card_le_primeProduct_of_le
    (K : ℕ) (T : Finset ℕ) (hKp : ∀ p ∈ T, K ≤ p) :
    K ^ T.card ≤ primeProduct T := by
  unfold primeProduct
  calc
    K ^ T.card = ∏ _p ∈ T, K := by simp
    _ ≤ ∏ p ∈ T, p := by
      apply Finset.prod_le_prod
      · intro p hp
        omega
      · exact hKp

/-- For the empty selected subset, the universal bound `t_K(m)≤m` and the
ordinary Brun progression estimate replace the nonempty root-box theorem. -/
theorem tKMul_emptySelected_le_brun
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (M R : ℕ) (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ))) :
    tKMulCoprimeSiftedMass K P M 1 ≤
      (M : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
        (truncatedSubsets P R).card * (2 * (M : ℝ)) := by
  have hsieve := primeSiftedMass_le_two_product_add_error
    P hprime (M := M) (q := 1) (h := 0) (R := R)
    (by omega) (by omega) (fun p hp ↦ Nat.coprime_one_left p) hR htail
  have hmass : tKMulCoprimeSiftedMass K P M 1 ≤
      siftedMass (residueClassUpTo M 1 0)
        (fun m : ℕ ↦ (m : ℝ)) (badPrimeSet P) := by
    unfold tKMulCoprimeSiftedMass siftedMass residueClassUpTo
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m hm
    by_cases hmpos : 0 < m
    · rw [dif_pos hmpos]
      have hcop : m.Coprime 1 := Nat.coprime_one_right m
      rw [dif_pos hcop]
      by_cases hsift : badPrimeSet P m = ∅
      · rw [if_pos hsift, if_pos hsift]
        simp only [Nat.mod_one, if_pos rfl, Nat.mul_one]
        exact_mod_cast t_le_self hK hmpos
      · rw [if_neg hsift, if_neg hsift]
        simp
    · rw [dif_neg hmpos]
      have hmzero : m = 0 := Nat.eq_zero_of_not_pos hmpos
      subst m
      simp
  apply hmass.trans
  exact hsieve.trans_eq (by ring)

/-- Fixed selected-subset estimate in the form needed for Euler summation.
The hypotheses are bounded globally by a cardinality cutoff `S`. -/
theorem tKMul_boundedPrimeSubset_le_main_add_error
    (K Z : ℕ) (P T : Finset ℕ) (S X R y : ℕ)
    (hK : 1 < K) (hZ : 1 ≤ Z) (hTP : T ⊆ P)
    (hTcard : T.card ≤ S)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P, 2 * S * K ^ S ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * S * K ≤ p - 1)
    (hZsize : 8 * S * (K * K - 1) ≤ Z)
    (hy : 1 ≤ y) (hPy : P.card ≤ y) (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ))) :
    tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
        (primeProduct T) ≤
      (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
        (generalRootMeanFactor K T.card *
          ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) +
      2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
        (generalRootMeanFactor K T.card *
          (((primeProduct T).totient : ℝ) /
            ((K ^ T.card : ℕ) : ℝ))) := by
  let q := primeProduct T
  let M := X / q
  let Vc := localEulerProduct (P \ T) (fun p ↦ 1 / (p : ℝ))
  let Vt := localEulerProduct T (fun p ↦ 1 / (p : ℝ))
  let V := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let d : ℝ := ((K ^ T.card : ℕ) : ℝ)
  let W : ℝ := generalRootMeanFactor K T.card
  let N : ℝ := ((truncatedSubsets (P \ T) R).card : ℝ)
  let Nmax : ℝ := (((R + 1) * y ^ R : ℕ) : ℝ)
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (hTP hp)
  have hcompPrime : ∀ p ∈ P \ T, p.Prime := by
    intro p hp
    exact hprime p (Finset.mem_sdiff.mp hp).1
  have htailComp := factorial_tail_le_localEulerProduct_sdiff
    P T hTP R htail hprime
  have hNnat : (truncatedSubsets (P \ T) R).card ≤ (R + 1) * y ^ R := by
    apply card_truncatedSubsets_le (P \ T) R y hy
    exact (Finset.card_le_card Finset.sdiff_subset).trans hPy
  have hN : N ≤ Nmax := by
    dsimp [N, Nmax]
    exact_mod_cast hNnat
  have hW0 : 0 ≤ W := generalRootMeanFactor_nonneg K T.card
  have hV0 : 0 ≤ V := by
    apply localEulerProduct_nonneg P (fun p ↦ 1 / (p : ℝ))
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
      exact (div_le_one hp0).2 (by exact_mod_cast (hprime p hp).one_le)
  by_cases hTempty : T = ∅
  · subst T
    have hs := tKMul_emptySelected_le_brun K (by omega) P hprime X R hR htail
    have hNfull : ((truncatedSubsets P R).card : ℝ) ≤ Nmax := by
      dsimp [Nmax]
      exact_mod_cast card_truncatedSubsets_le P R y hy hPy
    calc
      tKMulCoprimeSiftedMass K (P \ ∅) (X / primeProduct ∅)
          (primeProduct ∅) = tKMulCoprimeSiftedMass K P X 1 := by simp
      _ ≤ (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
          (truncatedSubsets P R).card * (2 * (X : ℝ)) := hs
      _ ≤ (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
          (generalRootMeanFactor K (∅ : Finset ℕ).card *
            ∏ p ∈ (∅ : Finset ℕ), (1 / ((K : ℝ) * (p : ℝ)))) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (generalRootMeanFactor K (∅ : Finset ℕ).card *
            (((primeProduct (∅ : Finset ℕ)).totient : ℝ) /
              ((K ^ (∅ : Finset ℕ).card : ℕ) : ℝ))) := by
        simp only [Finset.card_empty, Finset.prod_empty, primeProduct_empty,
          Nat.totient_one, pow_zero, Nat.cast_one, div_one, mul_one]
        unfold generalRootMeanFactor
        norm_num
        dsimp [Nmax] at hNfull
        dsimp [V] at hV0
        have hA0 : 0 ≤ (X : ℝ) ^ 2 *
            localEulerProduct P (fun p ↦ 1 / (p : ℝ)) := by positivity
        have hE : ((truncatedSubsets P R).card : ℝ) * (2 * (X : ℝ)) ≤
            (((R + 1) * y ^ R : ℕ) : ℝ) * (2 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hNfull (by positivity)
        have hE0 : 0 ≤ (((R + 1) * y ^ R : ℕ) : ℝ) *
            (2 * (X : ℝ)) := by positivity
        have hAle : (X : ℝ) ^ 2 *
            localEulerProduct P (fun p ↦ 1 / (p : ℝ)) ≤
          ((X : ℝ) ^ 2 *
            localEulerProduct P (fun p ↦ 1 / (p : ℝ))) * 2 := by
          nlinarith
        have hEle : (((R + 1) * y ^ R : ℕ) : ℝ) * (2 * (X : ℝ)) ≤
            2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) * 2 := by
          nlinarith
        simpa [one_div] using (_root_.add_le_add hAle (hE.trans hEle))
  · have hTpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTempty)
    have hqpos : 0 < q := by
      dsimp [q, primeProduct]
      exact Finset.prod_pos fun p hp ↦ (hTprime p hp).pos
    have hTarea : ∀ p ∈ T, 2 * T.card * K ^ T.card ≤ p - 1 := by
      intro p hp
      have hpow : K ^ T.card ≤ K ^ S := Nat.pow_le_pow_right (by omega) hTcard
      have hmul : 2 * T.card * K ^ T.card ≤ 2 * S * K ^ S := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hTcard) hpow
      exact hmul.trans (hareaSize p (hTP hp))
    have hTrat : ∀ p ∈ T, 4 * T.card * K ≤ p - 1 := by
      intro p hp
      exact (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 4 hTcard)).trans
        (hratSize p (hTP hp))
    have hTZ : 8 * T.card * (K * K - 1) ≤ Z :=
      (Nat.mul_le_mul_right (K * K - 1)
        (Nat.mul_le_mul_left 8 hTcard)).trans hZsize
    have hRq : K ^ T.card ≤ primeProduct T :=
      pow_card_le_primeProduct_of_le K T
        (fun p hp ↦ (hKp p (hTP hp)).le)
    have hcopComp : ∀ p ∈ P \ T, q.Coprime p := by
      intro p hp
      exact primeProduct_coprime_of_not_mem hTP hprime
        (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    have hsieve := tKMulCoprimeSiftedMass_le_brun K Z (P \ T) T M R
      hK hZ hTpos hTprime
      (fun p hp ↦ hKp p (hTP hp))
      (fun p hp ↦ hK2p p (hTP hp))
      (fun p hp ↦ hlarge p (hTP hp))
      (fun p hp ↦ hZp p (hTP hp))
      (fun p hp ↦ hZ2p p (hTP hp))
      hTarea hTrat hTZ hRq hcompPrime hcopComp hR htailComp
    have htot : ((q.totient : ℕ) : ℝ) = (q : ℝ) * Vt := by
      dsimp [q, Vt]
      exact totient_primeProduct_real T hTprime
    have hprod : (∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) =
        1 / ((q : ℝ) * d) := by
      dsimp [q, d]
      exact prod_inv_K_prime_eq K T (by omega) hTprime
    have hM : (M : ℝ) ≤ (X : ℝ) / (q : ℝ) := by
      dsimp [M]
      exact Nat.cast_div_le
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have hM2 : (M : ℝ) ^ 2 ≤ ((X : ℝ) / (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hM0 hM 2
    have hMq : (M : ℝ) * (q : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self X q)
    have hVsplit : Vt * Vc = V :=
      localEulerProduct_mul_sdiff P T hTP _
    have hdpos : 0 < d := by dsimp [d]; positivity
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hmain :
        (((M : ℝ) ^ 2 / (q : ℝ)) * Vc) * (q.totient : ℝ) *
            (W * ((q : ℝ) / d)) ≤
          (X : ℝ) ^ 2 * V *
            (W * ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) := by
      have hscale : 0 ≤ V * W * (q : ℝ) / d := by positivity
      calc
        (((M : ℝ) ^ 2 / (q : ℝ)) * Vc) * (q.totient : ℝ) *
            (W * ((q : ℝ) / d)) =
            (M : ℝ) ^ 2 * (V * W * (q : ℝ) / d) := by
          rw [htot, ← hVsplit]
          field_simp
        _ ≤ ((X : ℝ) / (q : ℝ)) ^ 2 *
            (V * W * (q : ℝ) / d) :=
          mul_le_mul_of_nonneg_right hM2 hscale
        _ = (X : ℝ) ^ 2 * V *
            (W * ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) := by
          rw [hprod]
          field_simp
    have herr :
        (N * (2 * (M : ℝ))) * (q.totient : ℝ) *
            (W * ((q : ℝ) / d)) ≤
          2 * (X : ℝ) * Nmax *
            (W * ((q.totient : ℝ) / d)) := by
      have hNM : N * ((M : ℝ) * (q : ℝ)) ≤ Nmax * (X : ℝ) :=
        mul_le_mul hN hMq (by positivity) (by positivity)
      have hscale : 0 ≤ 2 * ((q.totient : ℝ) * W / d) := by positivity
      calc
        (N * (2 * (M : ℝ))) * (q.totient : ℝ) *
            (W * ((q : ℝ) / d)) =
          (N * ((M : ℝ) * (q : ℝ))) *
            (2 * ((q.totient : ℝ) * W / d)) := by ring
        _ ≤ (Nmax * (X : ℝ)) *
            (2 * ((q.totient : ℝ) * W / d)) :=
          mul_le_mul_of_nonneg_right hNM hscale
        _ = 2 * (X : ℝ) * Nmax *
            (W * ((q.totient : ℝ) / d)) := by ring
    rw [← totient_primeProduct_eq_primeUnitCount T hTprime] at hsieve
    dsimp [q, M, Vc, Vt, V, d, W, N, Nmax] at hsieve ⊢
    calc
      tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
          (primeProduct T) ≤
        (((((X / primeProduct T : ℕ) : ℝ) ^ 2 /
            (primeProduct T : ℝ)) *
              localEulerProduct (P \ T) (fun p ↦ 1 / (p : ℝ)) +
            ((truncatedSubsets (P \ T) R).card : ℝ) *
              (2 * ((X / primeProduct T : ℕ) : ℝ))) *
            ((primeProduct T).totient : ℝ)) *
          (generalRootMeanFactor K T.card *
            ((primeProduct T : ℝ) / ((K ^ T.card : ℕ) : ℝ))) := hsieve
      _ = (((((X / primeProduct T : ℕ) : ℝ) ^ 2 /
            (primeProduct T : ℝ)) *
              localEulerProduct (P \ T) (fun p ↦ 1 / (p : ℝ))) *
            ((primeProduct T).totient : ℝ) *
              (generalRootMeanFactor K T.card *
                ((primeProduct T : ℝ) / ((K ^ T.card : ℕ) : ℝ)))) +
          ((((truncatedSubsets (P \ T) R).card : ℝ) *
              (2 * ((X / primeProduct T : ℕ) : ℝ))) *
            ((primeProduct T).totient : ℝ) *
              (generalRootMeanFactor K T.card *
                ((primeProduct T : ℝ) / ((K ^ T.card : ℕ) : ℝ)))) := by ring
      _ ≤ (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
          (generalRootMeanFactor K T.card *
            ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (generalRootMeanFactor K T.card *
            (((primeProduct T).totient : ℝ) /
              ((K ^ T.card : ℕ) : ℝ))) :=
        add_le_add hmain herr

/-- Exact powerset expansion for the `1/(Kp)` root weights. -/
theorem sum_powerset_inv_K_prime_products (K : ℕ) (P : Finset ℕ) :
    (∑ T ∈ P.powerset,
      ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) =
      ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ))) :=
  sum_powerset_prod_eq_prod_one_add P
    (fun p ↦ 1 / ((K : ℝ) * (p : ℝ)))

/-- Summing the polynomial root factor over bounded-cardinality subsets costs
only its value at the cutoff. -/
theorem sum_bounded_root_main_weights_le
    (K : ℕ) (P : Finset ℕ) (S : ℕ) :
    (∑ T ∈ boundedPrimeSubsets P S,
      generalRootMeanFactor K T.card *
        ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) ≤
      generalRootMeanFactor K S *
        ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ))) := by
  have hterm : ∀ T ∈ boundedPrimeSubsets P S,
      generalRootMeanFactor K T.card *
          ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ))) ≤
        generalRootMeanFactor K S *
          ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ))) := by
    intro T hT
    apply mul_le_mul_of_nonneg_right
      (generalRootMeanFactor_mono (Finset.mem_filter.mp hT).2)
    positivity
  calc
    (∑ T ∈ boundedPrimeSubsets P S,
      generalRootMeanFactor K T.card *
        ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) ≤
      ∑ T ∈ boundedPrimeSubsets P S,
        generalRootMeanFactor K S *
          ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ))) :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ T ∈ P.powerset,
        generalRootMeanFactor K S *
          ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro T hT hnot
      exact mul_nonneg (generalRootMeanFactor_nonneg K S) (by positivity)
    _ = generalRootMeanFactor K S *
        ∑ T ∈ P.powerset,
          ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ))) := by
      rw [Finset.mul_sum]
    _ = generalRootMeanFactor K S *
        ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ))) := by
      rw [sum_powerset_inv_K_prime_products]

/-- A bounded-cardinality prime subset has product at most `y^S`. -/
theorem boundedPrimeSubsets_subset_smallPrimeSubsets
    (P : Finset ℕ) (S y : ℕ) (hy : 1 ≤ y)
    (hPy : ∀ p ∈ P, p ≤ y) :
    boundedPrimeSubsets P S ⊆ smallPrimeSubsets P (y ^ S) := by
  intro T hT
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hcard := (Finset.mem_filter.mp hT).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr hTP, ?_⟩
  exact (primeProduct_le_pow_card T (fun p hp ↦ hPy p (hTP hp))).trans
    (Nat.pow_le_pow_right (by omega) hcard)

/-- Crude but uniform sum of the root-weighted totients over all selected
subsets of cardinality at most `S`. -/
theorem sum_bounded_root_error_weights_le
    (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (S y : ℕ) (hy : 1 ≤ y)
    (hPy : ∀ p ∈ P, p ≤ y) :
    (∑ T ∈ boundedPrimeSubsets P S,
      generalRootMeanFactor K T.card *
        (((primeProduct T).totient : ℝ) /
          ((K ^ T.card : ℕ) : ℝ))) ≤
      generalRootMeanFactor K S *
        ((y ^ S : ℕ) : ℝ) * ((y ^ S + 1 : ℕ) : ℝ) := by
  let Q := y ^ S
  have hsub : boundedPrimeSubsets P S ⊆ smallPrimeSubsets P Q :=
    boundedPrimeSubsets_subset_smallPrimeSubsets P S y hy hPy
  have hcardNat : (boundedPrimeSubsets P S).card ≤ Q + 1 :=
    (Finset.card_le_card hsub).trans (card_smallPrimeSubsets_le P hprime Q)
  have hterm : ∀ T ∈ boundedPrimeSubsets P S,
      generalRootMeanFactor K T.card *
          (((primeProduct T).totient : ℝ) /
            ((K ^ T.card : ℕ) : ℝ)) ≤
        generalRootMeanFactor K S * (Q : ℝ) := by
    intro T hT
    have hWS := generalRootMeanFactor_mono (K := K)
      (Finset.mem_filter.mp hT).2
    have hqQ : primeProduct T ≤ Q :=
      (Finset.mem_filter.mp (hsub hT)).2
    have hphi : (primeProduct T).totient ≤ primeProduct T := Nat.totient_le _
    have hden : (1 : ℝ) ≤ ((K ^ T.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow T.card K hK
    have hfrac : (((primeProduct T).totient : ℝ) /
        ((K ^ T.card : ℕ) : ℝ)) ≤ (Q : ℝ) := by
      have hdenpos : (0 : ℝ) < ((K ^ T.card : ℕ) : ℝ) := by positivity
      have hphiQ : ((primeProduct T).totient : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast hphi.trans hqQ
      have hphi0 : (0 : ℝ) ≤ (primeProduct T).totient := by positivity
      calc
        ((primeProduct T).totient : ℝ) /
            ((K ^ T.card : ℕ) : ℝ) ≤
          ((primeProduct T).totient : ℝ) := by
            apply (div_le_iff₀ hdenpos).2
            nlinarith
        _ ≤ (Q : ℝ) := hphiQ
    exact mul_le_mul hWS hfrac (by positivity)
      (generalRootMeanFactor_nonneg K S)
  calc
    (∑ T ∈ boundedPrimeSubsets P S,
      generalRootMeanFactor K T.card *
        (((primeProduct T).totient : ℝ) /
          ((K ^ T.card : ℕ) : ℝ))) ≤
      ∑ _T ∈ boundedPrimeSubsets P S,
        generalRootMeanFactor K S * (Q : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (generalRootMeanFactor K S * (Q : ℝ)) *
        (boundedPrimeSubsets P S).card := by simp [mul_comm]
    _ ≤ (generalRootMeanFactor K S * (Q : ℝ)) * (Q + 1 : ℕ) := by
      apply mul_le_mul_of_nonneg_left
      · exact_mod_cast hcardNat
      · exact mul_nonneg (generalRootMeanFactor_nonneg K S) (by positivity)
    _ = generalRootMeanFactor K S *
        ((y ^ S : ℕ) : ℝ) * ((y ^ S + 1 : ℕ) : ℝ) := by
      rfl

/-- Sum the fixed-subset root-box/Brun estimate over all selected subsets with
cardinality at most `S`. -/
theorem sum_boundedPrimeSubsets_tKMul_le
    (K Z : ℕ) (P : Finset ℕ) (S X R y : ℕ)
    (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P, 2 * S * K ^ S ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * S * K ≤ p - 1)
    (hZsize : 8 * S * (K * K - 1) ≤ Z)
    (hy : 1 ≤ y) (hPy : P.card ≤ y) (hPupper : ∀ p ∈ P, p ≤ y)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ))) :
    (∑ T ∈ boundedPrimeSubsets P S,
      tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
        (primeProduct T)) ≤
      (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
        (generalRootMeanFactor K S *
          ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))) +
      2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
        (generalRootMeanFactor K S * ((y ^ S : ℕ) : ℝ) *
          ((y ^ S + 1 : ℕ) : ℝ)) := by
  have hterm : ∀ T ∈ boundedPrimeSubsets P S,
      tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
          (primeProduct T) ≤
        (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
          (generalRootMeanFactor K T.card *
            ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (generalRootMeanFactor K T.card *
            (((primeProduct T).totient : ℝ) /
              ((K ^ T.card : ℕ) : ℝ))) := by
    intro T hT
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTcard := (Finset.mem_filter.mp hT).2
    exact tKMul_boundedPrimeSubset_le_main_add_error K Z P T S X R y
      hK hZ hTP hTcard hprime hKp hK2p hlarge hZp hZ2p
      hareaSize hratSize hZsize hy hPy hR htail
  calc
    (∑ T ∈ boundedPrimeSubsets P S,
      tKMulCoprimeSiftedMass K (P \ T) (X / primeProduct T)
        (primeProduct T)) ≤
      ∑ T ∈ boundedPrimeSubsets P S,
        ((X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
          (generalRootMeanFactor K T.card *
            ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) +
        2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
          (generalRootMeanFactor K T.card *
            (((primeProduct T).totient : ℝ) /
              ((K ^ T.card : ℕ) : ℝ)))) := Finset.sum_le_sum hterm
    _ = (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
        (∑ T ∈ boundedPrimeSubsets P S,
          generalRootMeanFactor K T.card *
            ∏ p ∈ T, (1 / ((K : ℝ) * (p : ℝ)))) +
      2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
        (∑ T ∈ boundedPrimeSubsets P S,
          generalRootMeanFactor K T.card *
            (((primeProduct T).totient : ℝ) /
              ((K ^ T.card : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
        (generalRootMeanFactor K S *
          ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))) +
      2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
        (generalRootMeanFactor K S * ((y ^ S : ℕ) : ℝ) *
          ((y ^ S + 1 : ℕ) : ℝ)) := by
      apply _root_.add_le_add
      · apply mul_le_mul_of_nonneg_left
          (sum_bounded_root_main_weights_le K P S)
        have hV0 : 0 ≤ localEulerProduct P (fun p ↦ 1 / (p : ℝ)) := by
          apply localEulerProduct_nonneg P (fun p ↦ 1 / (p : ℝ))
          · intro p hp; positivity
          · intro p hp
            have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
            exact (div_le_one hp0).2 (by exact_mod_cast (hprime p hp).one_le)
        positivity
      · apply mul_le_mul_of_nonneg_left
          (sum_bounded_root_error_weights_le K (by omega) P hprime S y hy hPupper)
        positivity

/-- Fully finite cardinality-truncated medium-prime sieve for a general block
length. -/
theorem finite_general_card_medium_sieve_bound
    (K Z : ℕ) (P : Finset ℕ) (S X R y z : ℕ)
    (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hz : z ≠ 0) (hzy : z ≤ y)
    (hPinterval : ∀ p ∈ P, z < p ∧ p ≤ y)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p)
    (hareaSize : ∀ p ∈ P, 2 * S * K ^ S ≤ p - 1)
    (hratSize : ∀ p ∈ P, 4 * S * K ≤ p - 1)
    (hZsize : 8 * S * (K * K - 1) ≤ Z)
    (hy : 1 ≤ y) (hPy : P.card ≤ y) (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ))) :
    (∑ n ∈ Finset.Icc 1 X, (t K n : ℝ)) ≤
      (X : ℝ) ^ 2 / (z : ℝ) +
      (X : ℝ) ^ 2 *
        ((∑ p ∈ P, (1 / (p : ℝ))) ^ (S + 1) /
          ((S + 1).factorial : ℝ)) +
      ((X : ℝ) ^ 2 * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) *
        (generalRootMeanFactor K S *
          ∏ p ∈ P, (1 + 1 / ((K : ℝ) * (p : ℝ)))) +
      2 * (X : ℝ) * (((R + 1) * y ^ R : ℕ) : ℝ) *
        (generalRootMeanFactor K S * ((y ^ S : ℕ) : ℝ) *
          ((y ^ S + 1 : ℕ) : ℝ))) := by
  have hdecomp := finite_general_card_medium_decomposition
    K (by omega) P hprime (X := X) (S := S) (y := y) (z := z)
      hz hzy hPinterval
  have hfixed := sum_boundedPrimeSubsets_tKMul_le K Z P S X R y
    hK hZ hprime hKp hK2p hlarge hZp hZ2p hareaSize hratSize hZsize
    hy hPy (fun p hp ↦ (hPinterval p hp).2) hR htail
  linarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: ShiftedRootBad.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ShiftedRootBad.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Shifted root boxes for denominator lower bounds
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance shiftedRootUnitsFintype (p : ℕ) [NeZero p] :
    Fintype (ZMod p)ˣ := Fintype.ofFinite _

/-- A local multiplier hits the block shifted so that label `a` is the term
absorbing a future large prime. -/
def localShiftedBlockHit (p K j a : ℕ) (h : (ZMod p)ˣ) : Prop :=
  ∃ b ∈ Finset.range K,
    ((h : ZMod p) * (j : ZMod p) + (b : ZMod p)) = (a : ZMod p)

noncomputable def localShiftedBlockHitSet
    (p K j a : ℕ) [NeZero p] : Finset (ZMod p)ˣ := by
  classical
  exact Finset.univ.filter (localShiftedBlockHit p K j a)

/-- If `p|j`, every shifted local hit set is at most the whole unit group. -/
theorem card_localShiftedBlockHitSet_of_dvd_le
    {p K j a : ℕ} [NeZero p] (hp : p.Prime) (hpj : p ∣ j) :
    (localShiftedBlockHitSet p K j a).card ≤ p - 1 := by
  classical
  calc
    (localShiftedBlockHitSet p K j a).card ≤
        (Finset.univ : Finset (ZMod p)ˣ).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = p - 1 := by
      rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- If `p∤j`, deleting the distinguished label `a` leaves at most `K-1`
possible unit multipliers. -/
theorem card_localShiftedBlockHitSet_of_not_dvd_le
    {p K j a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : a < K) (hKp : K < p) (hpj : ¬p ∣ j) :
    (localShiftedBlockHitSet p K j a).card ≤ K - 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let s := localShiftedBlockHitSet p K j a
  let u := (Finset.range K).erase a
  have hjz : (j : ZMod p) ≠ 0 := by
    intro hz
    exact hpj ((ZMod.natCast_eq_zero_iff j p).mp hz)
  let label : (ZMod p)ˣ → ℕ := fun h ↦
    ((a : ZMod p) - (h : ZMod p) * (j : ZMod p)).val
  have hmaps : Set.MapsTo label (↑s) (↑u) := by
    intro h hh
    have hh' : h ∈ localShiftedBlockHitSet p K j a := by simpa [s] using hh
    obtain ⟨b, hbK, hbeq⟩ := (Finset.mem_filter.mp hh').2
    have hb_ltK : b < K := Finset.mem_range.mp hbK
    have hb_ltp : b < p := hb_ltK.trans hKp
    have hlabel : label h = b := by
      unfold label
      have hz : (a : ZMod p) - (h : ZMod p) * (j : ZMod p) =
          (b : ZMod p) := by
        rw [← hbeq]
        ring
      rw [hz, ZMod.val_natCast_of_lt hb_ltp]
    have hba : b ≠ a := by
      intro hba
      have hz : (h : ZMod p) * (j : ZMod p) = 0 := by
        calc
          (h : ZMod p) * (j : ZMod p) =
              ((h : ZMod p) * (j : ZMod p) + (b : ZMod p)) -
                (b : ZMod p) := by ring
          _ = (a : ZMod p) - (b : ZMod p) := by rw [hbeq]
          _ = 0 := by rw [hba]; ring
      exact (mul_ne_zero h.ne_zero hjz) hz
    rw [hlabel]
    exact Finset.mem_erase.mpr ⟨hba, hbK⟩
  have hinj : Set.InjOn label (↑s) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hz : (a : ZMod p) - (h₁ : ZMod p) * (j : ZMod p) =
        (a : ZMod p) - (h₂ : ZMod p) * (j : ZMod p) :=
      ZMod.val_injective p heq
    have hmul : (h₁ : ZMod p) * (j : ZMod p) =
        (h₂ : ZMod p) * (j : ZMod p) := by
      calc
        (h₁ : ZMod p) * (j : ZMod p) =
            (a : ZMod p) - ((a : ZMod p) -
              (h₁ : ZMod p) * (j : ZMod p)) := by ring
        _ = (a : ZMod p) - ((a : ZMod p) -
              (h₂ : ZMod p) * (j : ZMod p)) := by rw [hz]
        _ = (h₂ : ZMod p) * (j : ZMod p) := by ring
    apply Units.ext
    exact mul_right_cancel₀ hjz hmul
  have hcard := Finset.card_le_card_of_injOn label hmaps hinj
  have hau : a ∈ Finset.range K := Finset.mem_range.mpr ha
  have hcardu : u.card = K - 1 := by
    dsimp [u]
    rw [Finset.card_erase_of_mem hau, Finset.card_range]
  exact hcard.trans_eq hcardu

/-- Uniform shifted local count is bounded by the same arithmetic weight as
the unshifted root box. -/
theorem card_localShiftedBlockHitSet_le
    {p K j a : ℕ} [NeZero p]
    (hp : p.Prime) (ha : a < K) (hKp : K < p) :
    (localShiftedBlockHitSet p K j a).card ≤
      if p ∣ j then p - 1 else K - 1 := by
  by_cases hpj : p ∣ j
  · rw [if_pos hpj]
    exact card_localShiftedBlockHitSet_of_dvd_le hp hpj
  · rw [if_neg hpj]
    exact card_localShiftedBlockHitSet_of_not_dvd_le hp ha hKp hpj

/-- Independent local tuples producing a shifted hit. -/
noncomputable def shiftedRootBoxHitTupleSet
    (P : Finset ℕ) (K j a : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (RootBoxMultiplierTuple P) := by
  classical
  letI (p : ↥P) : NeZero p.1 := ⟨(hprime p.1 p.2).ne_zero⟩
  exact Fintype.piFinset
    (fun p : ↥P ↦ localShiftedBlockHitSet p.1 K j a)

/-- A shifted tuple set has at most the standard root-box local weight. -/
theorem card_shiftedRootBoxHitTupleSet_le
    (P : Finset ℕ) (K j a : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (ha : a < K) (hlarge : ∀ p ∈ P, K < p) :
    (shiftedRootBoxHitTupleSet P K j a hprime).card ≤
      rootBoxLocalWeight P K j := by
  classical
  letI (p : ↥P) : NeZero p.1 := ⟨(hprime p.1 p.2).ne_zero⟩
  unfold shiftedRootBoxHitTupleSet rootBoxLocalWeight
  rw [Fintype.card_piFinset]
  calc
    (∏ p : ↥P, (localShiftedBlockHitSet p.1 K j a).card) ≤
      ∏ p : ↥P, (if p.1 ∣ j then p.1 - 1 else K - 1) := by
      apply Finset.prod_le_prod
      · intro p hp
        omega
      · intro p hp
        exact card_localShiftedBlockHitSet_le (hprime p.1 p.2) ha
          (hlarge p.1 p.2)
    _ = ∏ p ∈ P, (if p ∣ j then p - 1 else K - 1) := by
      rw [← Finset.attach_eq_univ]
      simpa using Finset.prod_attach P
        (fun p ↦ if p ∣ j then p - 1 else K - 1)

/-- Tuples with at least one shifted hit, over all absorbed labels and times
`1≤j≤Y`. -/
noncomputable def shiftedRootBadTupleSet
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (RootBoxMultiplierTuple P) := by
  classical
  exact (Finset.range K).biUnion (fun a ↦
    (Finset.Icc 1 Y).biUnion (fun j ↦
      shiftedRootBoxHitTupleSet P K j a hprime))

/-- Union bound: all `K` shifts cost at most `K` copies of the ordinary first
moment. -/
theorem card_shiftedRootBadTupleSet_le
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, K < p) :
    (shiftedRootBadTupleSet P K Y hprime).card ≤
      K * rootBoxFirstMoment P K Y := by
  classical
  unfold shiftedRootBadTupleSet
  calc
    ((Finset.range K).biUnion (fun a ↦
      (Finset.Icc 1 Y).biUnion (fun j ↦
        shiftedRootBoxHitTupleSet P K j a hprime))).card ≤
      ∑ a ∈ Finset.range K,
        ((Finset.Icc 1 Y).biUnion (fun j ↦
          shiftedRootBoxHitTupleSet P K j a hprime)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range K,
        ∑ j ∈ Finset.Icc 1 Y,
          (shiftedRootBoxHitTupleSet P K j a hprime).card := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Finset.range K,
        rootBoxFirstMoment P K Y := by
      apply Finset.sum_le_sum
      intro a ha
      unfold rootBoxFirstMoment
      apply Finset.sum_le_sum
      intro j hj
      exact card_shiftedRootBoxHitTupleSet_le P K j a hprime
        (Finset.mem_range.mp ha) hlarge
    _ = K * rootBoxFirstMoment P K Y := by simp

/-- Normalized shifted-bad proportion has the sharp first-moment scale
`K^(|P|+1)Y/q`. -/
theorem normalized_card_shiftedRootBadTupleSet_le
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hK : 1 ≤ K) (hlarge : ∀ p ∈ P, K < p) :
    ((shiftedRootBadTupleSet P K Y hprime).card : ℝ) /
        (rootBoxTupleUniverseCount P hprime : ℝ) ≤
      ((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
        (primeProduct P : ℝ) := by
  have hcard := card_shiftedRootBadTupleSet_le P K Y hprime hlarge
  have hfirst := (normalized_rootBoxTupleFirstMoment_bounds P K Y hprime
    hK hlarge).2
  rw [rootBoxTupleFirstMoment_eq P K Y hprime hK hlarge] at hfirst
  have hUposNat : 0 < rootBoxTupleUniverseCount P hprime := by
    rw [rootBoxTupleUniverseCount_eq_primeUnitCount P hprime]
    unfold primeUnitCount
    exact Finset.prod_pos fun p hp ↦ by
      have := (hprime p hp).two_le
      omega
  have hUpos : (0 : ℝ) < rootBoxTupleUniverseCount P hprime := by
    exact_mod_cast hUposNat
  have hdiv : ((shiftedRootBadTupleSet P K Y hprime).card : ℝ) /
      (rootBoxTupleUniverseCount P hprime : ℝ) ≤
      (K : ℝ) * ((rootBoxFirstMoment P K Y : ℝ) /
        (rootBoxTupleUniverseCount P hprime : ℝ)) := by
    rw [div_le_iff₀ hUpos]
    have hc : ((shiftedRootBadTupleSet P K Y hprime).card : ℝ) ≤
        (K : ℝ) * (rootBoxFirstMoment P K Y : ℝ) := by
      exact_mod_cast hcard
    calc
      ((shiftedRootBadTupleSet P K Y hprime).card : ℝ) ≤
          (K : ℝ) * (rootBoxFirstMoment P K Y : ℝ) := hc
      _ = (K : ℝ) * ((rootBoxFirstMoment P K Y : ℝ) /
          (rootBoxTupleUniverseCount P hprime : ℝ)) *
            (rootBoxTupleUniverseCount P hprime : ℝ) := by field_simp
  apply hdiv.trans
  calc
    (K : ℝ) * ((rootBoxFirstMoment P K Y : ℝ) /
        (rootBoxTupleUniverseCount P hprime : ℝ)) ≤
      (K : ℝ) * (((K ^ P.card : ℕ) : ℝ) * (Y : ℝ) /
        (primeProduct P : ℝ)) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [Nat.cast_pow] using hfirst) (by positivity)
    _ = ((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
        (primeProduct P : ℝ) := by
      rw [pow_succ]
      push_cast
      ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: Prime.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/Prime.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- For a prime modulus, divisibility of the block product comes from one factor. -/
theorem prime_dvd_consecutiveProduct_iff {p k m : ℕ} (hp : p.Prime) :
    p ∣ consecutiveProduct k m ↔ ∃ i < k, p ∣ m + i := by
  rw [consecutiveProduct]
  simpa only [Finset.mem_range] using
    (Prime.dvd_finsetProd_iff (S := Finset.range k)
      (Nat.prime_iff.mp hp) (fun i : ℕ ↦ m + i))

/-- Exact value at primes longer than the block: `t_k(p)=p+1-k`. -/
theorem t_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k ≤ p) :
    t k p = p + 1 - k := by
  have hcand_pos : 0 < p + 1 - k := by omega
  have hi_mem : k - 1 ∈ Finset.range k := by simp [hk]
  have hfactor : (p + 1 - k) + (k - 1) = p := by omega
  have hcand_div : p ∣ consecutiveProduct k (p + 1 - k) := by
    unfold consecutiveProduct
    simpa [hfactor] using
      (Finset.dvd_prod_of_mem (fun i : ℕ ↦ (p + 1 - k) + i) hi_mem)
  apply Nat.le_antisymm
  · exact t_min hcand_pos hcand_div
  · have htpos : 0 < t k p := t_pos hk hp.pos
    have hpdiv : p ∣ consecutiveProduct k (t k p) := t_dvd hk hp.pos
    obtain ⟨i, hi, hpi⟩ := (prime_dvd_consecutiveProduct_iff hp).mp hpdiv
    have hsum_pos : 0 < t k p + i := by omega
    have hple : p ≤ t k p + i := Nat.le_of_dvd hsum_pos hpi
    omega

/-- In particular, the familiar two-term value is `t₂(p)=p-1`. -/
theorem t_two_prime {p : ℕ} (hp : p.Prime) : t 2 p = p - 1 := by
  have h2p : 2 ≤ p := hp.two_le
  rw [t_prime hp (by omega) h2p]
  omega

end OpenProofs.Lib.P394Imported
end

/- Source unit: ShiftedRootLower.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ShiftedRootLower.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Shifted-good global residue classes force large values of `t_K(pq)`
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance shiftedGlobalUnitsFintype (q : ℕ) :
    Fintype (ZMod q)ˣ := Fintype.ofFinite _

/-- Membership in a shifted product set is exactly coordinatewise shifted
root incidence. -/
theorem mem_shiftedRootBoxHitTupleSet_iff
    (P : Finset ℕ) (K j a : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (h : RootBoxMultiplierTuple P) :
    h ∈ shiftedRootBoxHitTupleSet P K j a hprime ↔
      ∀ p : ↥P, localShiftedBlockHit p.val K j a (h p) := by
  classical
  letI (p : ↥P) : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  unfold shiftedRootBoxHitTupleSet
  rw [Fintype.mem_piFinset]
  constructor
  · intro hh p
    exact (Finset.mem_filter.mp (hh p)).2
  · intro hh p
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh p⟩

/-- Membership in the shifted-bad set has the expected existential form. -/
theorem mem_shiftedRootBadTupleSet_iff
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (h : RootBoxMultiplierTuple P) :
    h ∈ shiftedRootBadTupleSet P K Y hprime ↔
      ∃ a < K, ∃ j, 1 ≤ j ∧ j ≤ Y ∧
        ∀ p : ↥P, localShiftedBlockHit p.val K j a (h p) := by
  classical
  unfold shiftedRootBadTupleSet
  constructor
  · intro hh
    obtain ⟨a, haK, hahit⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨j, hjI, hjhit⟩ := Finset.mem_biUnion.mp hahit
    have ha := Finset.mem_range.mp haK
    have hj := Finset.mem_Icc.mp hjI
    exact ⟨a, ha, j, hj.1, hj.2,
      (mem_shiftedRootBoxHitTupleSet_iff P K j a hprime h).mp hjhit⟩
  · rintro ⟨a, ha, j, hj1, hjY, hjhit⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨a, Finset.mem_range.mpr ha, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjY⟩, ?_⟩
    exact (mem_shiftedRootBoxHitTupleSet_iff P K j a hprime h).mpr hjhit

/-- Global unit classes whose natural local CRT tuple is shifted-bad. -/
noncomputable def globalShiftedRootBadUnitSet
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    Finset (ZMod (primeProduct P))ˣ := by
  classical
  exact Finset.univ.filter (fun u ↦
    globalUnitsRootBoxEquiv P hprime u ∈
      shiftedRootBadTupleSet P K Y hprime)

@[simp] theorem mem_globalShiftedRootBadUnitSet
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (u : (ZMod (primeProduct P))ˣ) :
    u ∈ globalShiftedRootBadUnitSet P K Y hprime ↔
      globalUnitsRootBoxEquiv P hprime u ∈
        shiftedRootBadTupleSet P K Y hprime := by
  classical
  simp only [globalShiftedRootBadUnitSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The global CRT preimage of the shifted-bad tuple set has no greater
cardinality. -/
theorem card_globalShiftedRootBadUnitSet_le
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    (globalShiftedRootBadUnitSet P K Y hprime).card ≤
      (shiftedRootBadTupleSet P K Y hprime).card := by
  classical
  apply Finset.card_le_card_of_injOn (globalUnitsRootBoxEquiv P hprime)
  · intro u hu
    exact (mem_globalShiftedRootBadUnitSet P K Y hprime u).mp hu
  · intro u hu v hv huv
    exact (globalUnitsRootBoxEquiv P hprime).injective huv

/-- The same sharp first-moment density bound holds for ordinary global unit
classes modulo `q=∏P`. -/
theorem normalized_card_globalShiftedRootBadUnitSet_le
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hK : 1 ≤ K) (hlarge : ∀ p ∈ P, K < p) :
    ((globalShiftedRootBadUnitSet P K Y hprime).card : ℝ) /
        (primeUnitCount P : ℝ) ≤
      ((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
        (primeProduct P : ℝ) := by
  have hcard := card_globalShiftedRootBadUnitSet_le P K Y hprime
  have htuple := normalized_card_shiftedRootBadTupleSet_le
    P K Y hprime hK hlarge
  rw [rootBoxTupleUniverseCount_eq_primeUnitCount P hprime] at htuple
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have := (hprime p hp).two_le
        omega)
  have hcardR : ((globalShiftedRootBadUnitSet P K Y hprime).card : ℝ) ≤
      ((shiftedRootBadTupleSet P K Y hprime).card : ℝ) := by
    exact_mod_cast hcard
  apply (div_le_div_of_nonneg_right hcardR hphi.le).trans
  exact htuple

/-- If a large-prime residue class avoids every shifted root through `Y`, then
no admissible `K`-block can start so early: `Yp < t_K(pq)+K`. -/
theorem shifted_good_unit_forces_t_add_large
    (P : Finset ℕ) (K Y ell : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) (hell : ell.Prime)
    (hcop : ell.Coprime (primeProduct P))
    (hgood : ZMod.unitOfCoprime ell hcop ∉
      globalShiftedRootBadUnitSet P K Y hprime) :
    Y * ell < t K (ell * primeProduct P) + K := by
  classical
  have hqpos : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hnpos : 0 < ell * primeProduct P := mul_pos hell.pos hqpos
  let s := t K (ell * primeProduct P)
  have hspos : 0 < s := t_pos hK hnpos
  by_contra hnot
  have hsK : s + K ≤ Y * ell := Nat.le_of_not_gt hnot
  have hnprod : ell * primeProduct P ∣ consecutiveProduct K s := by
    exact t_dvd hK hnpos
  have hellprod : ell ∣ consecutiveProduct K s :=
    dvd_trans (dvd_mul_right ell (primeProduct P)) hnprod
  obtain ⟨a, haK, hella⟩ :=
    (prime_dvd_consecutiveProduct_iff hell).mp hellprod
  let j := (s + a) / ell
  have hjmul : j * ell = s + a := by
    dsimp [j]
    exact Nat.div_mul_cancel hella
  have hell_le : ell ≤ s + a := Nat.le_of_dvd (by omega) hella
  have hjpos : 0 < j := by
    dsimp [j]
    exact Nat.div_pos hell_le hell.pos
  have hjY : j ≤ Y := by
    have hlt : j * ell < Y * ell := by
      rw [hjmul]
      omega
    exact (Nat.mul_lt_mul_right hell.pos).mp hlt |>.le
  have hqprod : primeProduct P ∣ consecutiveProduct K s :=
    dvd_trans (dvd_mul_left (primeProduct P) ell) (by
      simpa [mul_comm] using hnprod)
  have hlocal : ∀ p : ↥P,
      localShiftedBlockHit p.val K j a
        (globalUnitsRootBoxEquiv P hprime
          (ZMod.unitOfCoprime ell hcop) p) := by
    intro p
    have hpq : p.val ∣ primeProduct P :=
      (primeProduct_dvd_iff_all_dvd P hprime (primeProduct P)).mp
        (dvd_refl (primeProduct P)) p.val p.property
    have hpprod : p.val ∣ consecutiveProduct K s :=
      dvd_trans hpq hqprod
    obtain ⟨b, hbK, hpbs⟩ :=
      (prime_dvd_consecutiveProduct_iff (hprime p.val p.property)).mp hpprod
    refine ⟨b, Finset.mem_range.mpr hbK, ?_⟩
    have hcompat := globalUnitToRootBoxTuple_unitOfCoprime
      P hprime ell hcop p
    rw [globalUnitsRootBoxEquiv_apply, hcompat]
    have hzero : ((s + b : ℕ) : ZMod p.val) = 0 :=
      (ZMod.natCast_eq_zero_iff (s + b) p.val).mpr hpbs
    calc
      (ell : ZMod p.val) * (j : ZMod p.val) + (b : ZMod p.val) =
          ((j * ell + b : ℕ) : ZMod p.val) := by push_cast; ring
      _ = ((s + a + b : ℕ) : ZMod p.val) := by rw [hjmul]
      _ = (a : ZMod p.val) + ((s + b : ℕ) : ZMod p.val) := by
        push_cast
        ring
      _ = (a : ZMod p.val) := by rw [hzero]; ring
  have hbadTuple : globalUnitsRootBoxEquiv P hprime
      (ZMod.unitOfCoprime ell hcop) ∈
        shiftedRootBadTupleSet P K Y hprime :=
    (mem_shiftedRootBadTupleSet_iff P K Y hprime _).mpr
      ⟨a, haK, j, hjpos, hjY, hlocal⟩
  exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadTuple⟩)

end OpenProofs.Lib.P394Imported
end

/- Source unit: BadUnitPrimeSieve.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/BadUnitPrimeSieve.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Sieve upper bound for primes in a finite set of bad unit classes
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance badPrimeSieveUnitsFintype (q : ℕ) :
    Fintype (ZMod q)ˣ := Fintype.ofFinite _

/-- Primes in the half-open block `(A,U]`. -/
def largePrimeInterval (A U : ℕ) : Finset ℕ := U.primesLE \ A.primesLE

lemma mem_largePrimeInterval_iff {A U ell : ℕ} :
    ell ∈ largePrimeInterval A U ↔ A < ell ∧ ell ≤ U ∧ ell.Prime := by
  unfold largePrimeInterval
  simp only [Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hle, hp⟩, hnot⟩
    exact ⟨by
      by_contra h
      exact hnot ⟨Nat.le_of_not_gt h, hp⟩, hle, hp⟩
  · rintro ⟨hA, hU, hp⟩
    exact ⟨⟨hU, hp⟩, fun h ↦ (not_le_of_gt hA) h.1⟩

/-- Weighted prime mass in a prescribed finite set of global unit classes. -/
noncomputable def primeBadUnitWeightedMass
    (A U q : ℕ) (B : Finset (ZMod q)ˣ) : ℝ :=
  ∑ ell ∈ largePrimeInterval A U,
    if hcop : ell.Coprime q then
      if ZMod.unitOfCoprime ell hcop ∈ B then (ell : ℝ) else 0
    else 0

/-- The bad-class prime mass is dominated by the generic weighted sifted mass
with the indicator of `B` as its unit-class weight. -/
theorem primeBadUnitWeightedMass_le_unitWeightedSiftedMass
    (A U q : ℕ) (S : Finset ℕ) (B : Finset (ZMod q)ˣ)
    (hfree : ∀ ell ∈ largePrimeInterval A U, badPrimeSet S ell = ∅) :
    primeBadUnitWeightedMass A U q B ≤
      unitWeightedSiftedMass S U q
        (fun u ↦ if u ∈ B then (1 : ℝ) else 0) := by
  classical
  let f : ℕ → ℝ := fun ell ↦
    if hellpos : 0 < ell then
      if hcop : ell.Coprime q then
        if badPrimeSet S ell = ∅ then
          (ell : ℝ) * (if ZMod.unitOfCoprime ell hcop ∈ B then 1 else 0)
        else 0
      else 0
    else 0
  have hsub : largePrimeInterval A U ⊆ Finset.range (U + 1) := by
    intro ell hell
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_largePrimeInterval_iff.mp hell).2.1)
  have heq : primeBadUnitWeightedMass A U q B =
      ∑ ell ∈ largePrimeInterval A U, f ell := by
    unfold primeBadUnitWeightedMass
    apply Finset.sum_congr rfl
    intro ell hell
    have hp := (mem_largePrimeInterval_iff.mp hell).2.2
    have hellpos := hp.pos
    dsimp [f]
    rw [if_pos hellpos]
    by_cases hcop : ell.Coprime q
    · simp only [dif_pos hcop, if_pos (hfree ell hell)]
      by_cases hB : ZMod.unitOfCoprime ell hcop ∈ B
      · simp [hB]
      · simp [hB]
    · simp only [dif_neg hcop]
  rw [heq]
  calc
    (∑ ell ∈ largePrimeInterval A U, f ell) ≤
        ∑ ell ∈ Finset.range (U + 1), f ell := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro ell hell hnot
      dsimp [f]
      split_ifs <;> positivity
    _ = unitWeightedSiftedMass S U q
        (fun u ↦ if u ∈ B then (1 : ℝ) else 0) := by
      unfold unitWeightedSiftedMass
      apply Finset.sum_congr rfl
      intro ell hell
      rfl

/-- Applying the uniform Brun progression bound to every bad unit class costs
exactly their cardinality. -/
theorem primeBadUnitWeightedMass_le_card_mul_brun
    (A U q : ℕ) (S : Finset ℕ) (B : Finset (ZMod q)ˣ)
    (hq : 0 < q) (hSprime : ∀ p ∈ S, p.Prime)
    (hcopS : ∀ p ∈ S, q.Coprime p)
    (hfree : ∀ ell ∈ largePrimeInterval A U, badPrimeSet S ell = ∅)
    (R : ℕ) (hR : Even R)
    (htail :
      (∑ p ∈ S, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct S (fun p ↦ 1 / (p : ℝ))) :
    primeBadUnitWeightedMass A U q B ≤
      (B.card : ℝ) *
        (((U : ℝ) ^ 2 / (q : ℝ)) *
          localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
        (truncatedSubsets S R).card * (2 * (U : ℝ))) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let L : (ZMod q)ˣ → ℝ := fun u ↦ if u ∈ B then 1 else 0
  let Xmain : ℝ := ((U : ℝ) ^ 2 / (q : ℝ)) *
    localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
      (truncatedSubsets S R).card * (2 * (U : ℝ))
  have hmass := primeBadUnitWeightedMass_le_unitWeightedSiftedMass
    A U q S B hfree
  apply hmass.trans
  rw [unitWeightedSiftedMass_eq_sum_units S U q hq L]
  have hclass : ∀ a : (ZMod q)ˣ,
      siftedMass (residueClassUpTo U q (unitResidue q a))
          (fun m : ℕ ↦ (m : ℝ)) (badPrimeSet S) ≤ Xmain := by
    intro a
    have hsieve := primeSiftedMass_le_two_product_add_error
      S hSprime (M := U) (q := q) (h := unitResidue q a) (R := R)
      hq (ZMod.val_lt (a : ZMod q)) hcopS hR htail
    dsimp [Xmain]
    convert hsieve using 1 <;> ring
  have hX0 : 0 ≤ Xmain := by
    have hEuler0 : 0 ≤ localEulerProduct S (fun p ↦ 1 / (p : ℝ)) := by
      apply localEulerProduct_nonneg S (fun p ↦ 1 / (p : ℝ))
      · intro p hp; positivity
      · intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hSprime p hp).pos
        exact (div_le_one hp0).2 (by exact_mod_cast (hSprime p hp).one_le)
    dsimp [Xmain]
    positivity
  calc
    (∑ a : (ZMod q)ˣ,
      L a * siftedMass (residueClassUpTo U q (unitResidue q a))
        (fun m : ℕ ↦ (m : ℝ)) (badPrimeSet S)) ≤
      ∑ a : (ZMod q)ˣ, L a * Xmain := by
        apply Finset.sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left (hclass a)
        dsimp [L]
        split_ifs <;> positivity
    _ = ∑ a : (ZMod q)ˣ, if a ∈ B then Xmain else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [L]
      split_ifs <;> ring
    _ = (B.card : ℝ) * Xmain := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter (fun a : (ZMod q)ˣ ↦ a ∈ B)) = B := by
        ext a
        simp
      rw [hfilter]
      simp
    _ = (B.card : ℝ) *
        (((U : ℝ) ^ 2 / (q : ℝ)) *
          localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
        (truncatedSubsets S R).card * (2 * (U : ℝ))) := by rfl

end OpenProofs.Lib.P394Imported
end

/- Source unit: GoodPrimeMass.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GoodPrimeMass.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Good prime mass and its contribution to denominator lower bounds
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Total weighted prime mass in `(A,U]`. -/
def primeIntervalWeightedMass (A U : ℕ) : ℝ :=
  ∑ ell ∈ largePrimeInterval A U, (ell : ℝ)

/-- Weighted prime mass in unit classes outside `B`. -/
noncomputable def primeGoodUnitWeightedMass
    (A U q : ℕ) (B : Finset (ZMod q)ˣ) : ℝ :=
  ∑ ell ∈ largePrimeInterval A U,
    if hcop : ell.Coprime q then
      if ZMod.unitOfCoprime ell hcop ∉ B then (ell : ℝ) else 0
    else 0

/-- A prime larger than every selected prime is coprime to their product. -/
theorem primeInterval_coprime_primeProduct
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    {A U ell : ℕ} (hupper : ∀ p ∈ P, p ≤ A)
    (hell : ell ∈ largePrimeInterval A U) :
    ell.Coprime (primeProduct P) := by
  have hellp := (mem_largePrimeInterval_iff.mp hell).2.2
  rw [hellp.coprime_iff_not_dvd]
  intro hdiv
  rw [primeProduct] at hdiv
  obtain ⟨p, hpP, hellpdiv⟩ :=
    (_root_.Prime.dvd_finsetProd_iff hellp.prime (fun p : ℕ ↦ p)).mp hdiv
  have heq : ell = p :=
    (Nat.prime_dvd_prime_iff_eq hellp (hprime p hpP)).mp hellpdiv
  have hAell := (mem_largePrimeInterval_iff.mp hell).1
  have hpA := hupper p hpP
  omega

/-- A prime larger than every sieve prime is free of that sieve set. -/
theorem badPrimeSet_primeInterval_eq_empty
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    {A U ell : ℕ} (hupper : ∀ p ∈ S, p ≤ A)
    (hell : ell ∈ largePrimeInterval A U) :
    badPrimeSet S ell = ∅ := by
  ext p
  simp only [badPrimeSet, Finset.mem_filter]
  constructor
  · intro hp
    have hpprime := hprime p hp.1
    have hellprime := (mem_largePrimeInterval_iff.mp hell).2.2
    have heq : p = ell :=
      (Nat.dvd_prime hellprime).mp hp.2 |>.resolve_left hpprime.ne_one
    have hAell := (mem_largePrimeInterval_iff.mp hell).1
    have hpA := hupper p hp.1
    exfalso
    omega
  · intro hp
    simp at hp

/-- If every block prime is coprime to `q`, total mass partitions exactly into
bad and good unit classes. -/
theorem primeIntervalWeightedMass_eq_bad_add_good
    (A U q : ℕ) (B : Finset (ZMod q)ˣ)
    (hcop : ∀ ell ∈ largePrimeInterval A U, ell.Coprime q) :
    primeIntervalWeightedMass A U =
      primeBadUnitWeightedMass A U q B +
        primeGoodUnitWeightedMass A U q B := by
  unfold primeIntervalWeightedMass primeBadUnitWeightedMass
    primeGoodUnitWeightedMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ell hell
  rw [dif_pos (hcop ell hell), dif_pos (hcop ell hell)]
  by_cases hB : ZMod.unitOfCoprime ell (hcop ell hell) ∈ B
  · simp [hB]
  · simp [hB]

/-- Subtracting any valid bad-mass upper bound gives a good-mass lower bound. -/
theorem lower_sub_bad_le_primeGoodUnitWeightedMass
    (A U q : ℕ) (B : Finset (ZMod q)ˣ)
    (hcop : ∀ ell ∈ largePrimeInterval A U, ell.Coprime q)
    {L E : ℝ} (htotal : L ≤ primeIntervalWeightedMass A U)
    (hbad : primeBadUnitWeightedMass A U q B ≤ E) :
    L - E ≤ primeGoodUnitWeightedMass A U q B := by
  rw [primeIntervalWeightedMass_eq_bad_add_good A U q B hcop] at htotal
  linarith

/-- `t_K(ell q)` mass contributed by primes in shifted-good classes. -/
noncomputable def shiftedGoodPrimeTMass
    (P : Finset ℕ) (K Y A U : ℕ) (hprime : ∀ p ∈ P, p.Prime) : ℝ :=
  ∑ ell ∈ largePrimeInterval A U,
    if hcop : ell.Coprime (primeProduct P) then
      if ZMod.unitOfCoprime ell hcop ∉
          globalShiftedRootBadUnitSet P K Y hprime then
        (t K (ell * primeProduct P) : ℝ)
      else 0
    else 0

/-- On a sufficiently high prime interval, F-076 turns weighted good-prime
mass into at least `Y/2` times that mass in `t_K`. -/
theorem mul_primeGoodMass_le_two_shiftedGoodPrimeTMass
    (P : Finset ℕ) (K Y A U : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime)
    (hheight : 2 * K ≤ Y * A) :
    (Y : ℝ) * primeGoodUnitWeightedMass A U (primeProduct P)
        (globalShiftedRootBadUnitSet P K Y hprime) ≤
      2 * shiftedGoodPrimeTMass P K Y A U hprime := by
  unfold primeGoodUnitWeightedMass shiftedGoodPrimeTMass
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ell hell
  by_cases hcop : ell.Coprime (primeProduct P)
  · rw [dif_pos hcop, dif_pos hcop]
    by_cases hgood : ZMod.unitOfCoprime ell hcop ∉
        globalShiftedRootBadUnitSet P K Y hprime
    · rw [if_pos hgood, if_pos hgood]
      have ht := shifted_good_unit_forces_t_add_large
        P K Y ell hK hprime (mem_largePrimeInterval_iff.mp hell).2.2 hcop hgood
      have hAell := (mem_largePrimeInterval_iff.mp hell).1
      have hheight' : 2 * K ≤ Y * ell := by
        exact hheight.trans (Nat.mul_le_mul_left Y hAell.le)
      have hnat : Y * ell ≤ 2 * t K (ell * primeProduct P) := by omega
      exact_mod_cast hnat
    · rw [if_neg hgood, if_neg hgood]
      norm_num
  · rw [dif_neg hcop, dif_neg hcop]
    norm_num

/-- A convenient divided form of the preceding lower bound. -/
theorem half_mul_primeGoodMass_le_shiftedGoodPrimeTMass
    (P : Finset ℕ) (K Y A U : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime)
    (hheight : 2 * K ≤ Y * A) :
    ((Y : ℝ) / 2) * primeGoodUnitWeightedMass A U (primeProduct P)
        (globalShiftedRootBadUnitSet P K Y hprime) ≤
      shiftedGoodPrimeTMass P K Y A U hprime := by
  have h := mul_primeGoodMass_le_two_shiftedGoodPrimeTMass
    P K Y A U hK hprime hheight
  nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: FixedQDenominator.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/FixedQDenominator.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Complete finite denominator lower bound for one selected modulus
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- A normalized shifted-bad density bound gives an unnormalized cardinality
bound. -/
theorem card_globalShiftedRootBadUnitSet_real_le
    (P : Finset ℕ) (K Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hK : 1 ≤ K) (hlarge : ∀ p ∈ P, K < p) :
    ((globalShiftedRootBadUnitSet P K Y hprime).card : ℝ) ≤
      ((((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
          (primeProduct P : ℝ)) * (primeUnitCount P : ℝ)) := by
  have hdensity := normalized_card_globalShiftedRootBadUnitSet_le
    P K Y hprime hK hlarge
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have := (hprime p hp).two_le
        omega)
  exact (div_le_iff₀ hphi).mp hdensity

/-- Complete one-modulus lower bound: total prime mass minus the Brun-controlled
bad-class mass, multiplied by the shifted-root height `Y/2`. -/
theorem fixedQ_shiftedGoodPrimeTMass_lower
    (P S : Finset ℕ) (K Y A U R : ℕ)
    (hK : 0 < K) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, K < p)
    (hPupper : ∀ p ∈ P, p ≤ A)
    (hSprime : ∀ p ∈ S, p.Prime) (hSupper : ∀ p ∈ S, p ≤ A)
    (hcopS : ∀ p ∈ S, (primeProduct P).Coprime p)
    (hheight : 2 * K ≤ Y * A)
    (hR : Even R)
    (htail :
      (∑ p ∈ S, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct S (fun p ↦ 1 / (p : ℝ)))
    {L : ℝ} (htotal : L ≤ primeIntervalWeightedMass A U) :
    ((Y : ℝ) / 2) *
      (L -
        ((((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
            (primeProduct P : ℝ)) * (primeUnitCount P : ℝ)) *
          (((U : ℝ) ^ 2 / (primeProduct P : ℝ)) *
            localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
          (truncatedSubsets S R).card * (2 * (U : ℝ)))) ≤
      shiftedGoodPrimeTMass P K Y A U hprime := by
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  let B := globalShiftedRootBadUnitSet P K Y hprime
  let Xmain : ℝ := ((U : ℝ) ^ 2 / (primeProduct P : ℝ)) *
    localEulerProduct S (fun p ↦ 1 / (p : ℝ)) +
      (truncatedSubsets S R).card * (2 * (U : ℝ))
  have hfree : ∀ ell ∈ largePrimeInterval A U,
      badPrimeSet S ell = ∅ := by
    intro ell hell
    exact badPrimeSet_primeInterval_eq_empty S hSprime hSupper
      (U := U) hell
  have hcopBlock : ∀ ell ∈ largePrimeInterval A U,
      ell.Coprime (primeProduct P) := by
    intro ell hell
    exact primeInterval_coprime_primeProduct P hprime hPupper
      (U := U) hell
  have hbad0 := primeBadUnitWeightedMass_le_card_mul_brun
    A U (primeProduct P) S B hq hSprime hcopS hfree R hR htail
  have hBcard : (B.card : ℝ) ≤
      (((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
          (primeProduct P : ℝ)) * (primeUnitCount P : ℝ) := by
    dsimp [B]
    exact card_globalShiftedRootBadUnitSet_real_le P K Y hprime (by omega) hlarge
  have hEuler0 : 0 ≤ localEulerProduct S (fun p ↦ 1 / (p : ℝ)) := by
    apply localEulerProduct_nonneg S (fun p ↦ 1 / (p : ℝ))
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hSprime p hp).pos
      exact (div_le_one hp0).2 (by exact_mod_cast (hSprime p hp).one_le)
  have hX0 : 0 ≤ Xmain := by dsimp [Xmain]; positivity
  have hbad : primeBadUnitWeightedMass A U (primeProduct P) B ≤
      ((((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
          (primeProduct P : ℝ)) * (primeUnitCount P : ℝ)) * Xmain := by
    apply hbad0.trans
    exact mul_le_mul_of_nonneg_right hBcard hX0
  have hgood : L -
      ((((K ^ (P.card + 1) : ℕ) : ℝ) * (Y : ℝ) /
          (primeProduct P : ℝ)) * (primeUnitCount P : ℝ)) * Xmain ≤
      primeGoodUnitWeightedMass A U (primeProduct P) B :=
    lower_sub_bad_le_primeGoodUnitWeightedMass A U (primeProduct P) B
      hcopBlock htotal hbad
  have htransfer := half_mul_primeGoodMass_le_shiftedGoodPrimeTMass
    P K Y A U hK hprime hheight
  dsimp [B] at hgood htransfer ⊢
  dsimp [Xmain] at hgood ⊢
  have hY0 : 0 ≤ (Y : ℝ) / 2 := by positivity
  exact (mul_le_mul_of_nonneg_left hgood hY0).trans htransfer

end OpenProofs.Lib.P394Imported
end

/- Source unit: SimplifiedFixedQDenominator.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/SimplifiedFixedQDenominator.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Simplified fixed-q denominator bound with Euler cancellation
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Exact cancellation between the totient density of a selected prime product
and the sieve density of its complement. -/
theorem totient_div_primeProduct_mul_complementEuler
    (P T : Finset ℕ) (hTP : T ⊆ P)
    (hprime : ∀ p ∈ P, p.Prime) :
    (((primeProduct T).totient : ℝ) / (primeProduct T : ℝ)) *
      localEulerProduct (P \ T) (fun p ↦ 1 / (p : ℝ)) =
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)) := by
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (hTP hp)
  have hqpos : (0 : ℝ) < primeProduct T := by
    exact_mod_cast (show 0 < primeProduct T by
      unfold primeProduct
      exact Finset.prod_pos fun p hp ↦ (hTprime p hp).pos)
  rw [totient_primeProduct_real T hTprime]
  have hsplit := localEulerProduct_mul_sdiff P T hTP
    (fun p ↦ 1 / (p : ℝ))
  field_simp
  exact hsplit

/-- F-079 with its bad main term simplified by exact Euler cancellation and
its bad discrepancy term bounded using `φ(q)≤q`. -/
theorem fixedQ_shiftedGoodPrimeTMass_lower_simplified
    (P T : Finset ℕ) (K Y A U R C0 : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hTP : T ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ T, K < p)
    (hPupper : ∀ p ∈ P, p ≤ A)
    (hheight : 2 * K ≤ Y * A)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)))
    (hY : C0 * K ^ (T.card + 1) * Y ≤ primeProduct T)
    {L : ℝ} (htotal : L ≤ primeIntervalWeightedMass A U) :
    ((Y : ℝ) / 2) *
      (L - (((U : ℝ) ^ 2 /
          (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) * (2 * (U : ℝ)))) ≤
      shiftedGoodPrimeTMass T K Y A U
        (fun p hp ↦ hprime p (hTP hp)) := by
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (hTP hp)
  have hcompPrime : ∀ p ∈ P \ T, p.Prime := by
    intro p hp
    exact hprime p (Finset.mem_sdiff.mp hp).1
  have hcopComp : ∀ p ∈ P \ T, (primeProduct T).Coprime p := by
    intro p hp
    exact primeProduct_coprime_of_not_mem hTP hprime
      (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  have htailComp := factorial_tail_le_localEulerProduct_sdiff
    P T hTP R htail hprime
  have hbase := fixedQ_shiftedGoodPrimeTMass_lower
    T (P \ T) K Y A U R hK hTprime hlarge
    (fun p hp ↦ hPupper p (hTP hp)) hcompPrime
    (fun p hp ↦ hPupper p (Finset.mem_sdiff.mp hp).1)
    hcopComp hheight hR htailComp htotal
  let q : ℕ := primeProduct T
  let kpow : ℕ := K ^ (T.card + 1)
  let Vc : ℝ := localEulerProduct (P \ T) (fun p ↦ 1 / (p : ℝ))
  let V : ℝ := localEulerProduct P (fun p ↦ 1 / (p : ℝ))
  let Nerr : ℝ := ((truncatedSubsets (P \ T) R).card : ℝ)
  have hqposNat : 0 < q := by
    dsimp [q, primeProduct]
    exact Finset.prod_pos fun p hp ↦ (hTprime p hp).pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqposNat
  have hkpowpos : (0 : ℝ) < kpow := by
    dsimp [kpow]
    exact_mod_cast pow_pos hK _
  have hCpos : (0 : ℝ) < C0 := by exact_mod_cast hC0
  have hYcast : (C0 : ℝ) * (kpow : ℝ) * (Y : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hY
  have hD : (kpow : ℝ) * (Y : ℝ) / (q : ℝ) ≤ 1 / (C0 : ℝ) := by
    have hkYle : (kpow : ℝ) * (Y : ℝ) ≤ (q : ℝ) / (C0 : ℝ) := by
      apply (le_div_iff₀ hCpos).2
      nlinarith
    calc
      (kpow : ℝ) * (Y : ℝ) / (q : ℝ) ≤
          ((q : ℝ) / (C0 : ℝ)) / (q : ℝ) :=
        div_le_div_of_nonneg_right hkYle hqpos.le
      _ = 1 / (C0 : ℝ) := by field_simp
  have hphi : ((q.totient : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.totient_le q
  have hphi0 : (0 : ℝ) ≤ q.totient := by positivity
  have hV0 : 0 ≤ V := by
    dsimp [V]
    apply localEulerProduct_nonneg P (fun p ↦ 1 / (p : ℝ))
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
      exact (div_le_one hp0).2 (by exact_mod_cast (hprime p hp).one_le)
  have hVc0 : 0 ≤ Vc := by
    dsimp [Vc]
    apply localEulerProduct_nonneg (P \ T) (fun p ↦ 1 / (p : ℝ))
    · intro p hp; positivity
    · intro p hp
      have hpprime := hprime p (Finset.mem_sdiff.mp hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      exact (div_le_one hp0).2 (by exact_mod_cast hpprime.one_le)
  have hcancel : (((q.totient : ℕ) : ℝ) / (q : ℝ)) * Vc = V := by
    dsimp [q, Vc, V]
    exact totient_div_primeProduct_mul_complementEuler P T hTP hprime
  let D : ℝ := (kpow : ℝ) * (Y : ℝ) / (q : ℝ)
  let Xmain : ℝ := ((U : ℝ) ^ 2 / (q : ℝ)) * Vc +
    Nerr * (2 * (U : ℝ))
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hN0 : 0 ≤ Nerr := by dsimp [Nerr]; positivity
  have hmainEq : (D * (q.totient : ℝ)) *
      (((U : ℝ) ^ 2 / (q : ℝ)) * Vc) =
        D * (U : ℝ) ^ 2 * V := by
    calc
      (D * (q.totient : ℝ)) * (((U : ℝ) ^ 2 / (q : ℝ)) * Vc) =
          D * (U : ℝ) ^ 2 * (((q.totient : ℝ) / (q : ℝ)) * Vc) := by ring
      _ = D * (U : ℝ) ^ 2 * V := by rw [hcancel]
  have hmainLe : (D * (q.totient : ℝ)) *
      (((U : ℝ) ^ 2 / (q : ℝ)) * Vc) ≤
        ((U : ℝ) ^ 2 / (C0 : ℝ)) * V := by
    rw [hmainEq]
    have hscale : 0 ≤ (U : ℝ) ^ 2 * V := by positivity
    calc
      D * (U : ℝ) ^ 2 * V = D * ((U : ℝ) ^ 2 * V) := by ring
      _ ≤ (1 / (C0 : ℝ)) * ((U : ℝ) ^ 2 * V) :=
        mul_le_mul_of_nonneg_right (by simpa [D] using hD) hscale
      _ = ((U : ℝ) ^ 2 / (C0 : ℝ)) * V := by ring
  have herrLe : (D * (q.totient : ℝ)) *
      (Nerr * (2 * (U : ℝ))) ≤
        ((q : ℝ) / (C0 : ℝ)) * Nerr * (2 * (U : ℝ)) := by
    have hDphi : D * (q.totient : ℝ) ≤ (q : ℝ) / (C0 : ℝ) := by
      calc
        D * (q.totient : ℝ) ≤ (1 / (C0 : ℝ)) * (q.totient : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa [D] using hD) hphi0
        _ ≤ (1 / (C0 : ℝ)) * (q : ℝ) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = (q : ℝ) / (C0 : ℝ) := by ring
    have hU0 : 0 ≤ 2 * (U : ℝ) := by positivity
    calc
      (D * (q.totient : ℝ)) * (Nerr * (2 * (U : ℝ))) ≤
          ((q : ℝ) / (C0 : ℝ)) * (Nerr * (2 * (U : ℝ))) :=
        mul_le_mul_of_nonneg_right hDphi (mul_nonneg hN0 hU0)
      _ = ((q : ℝ) / (C0 : ℝ)) * Nerr * (2 * (U : ℝ)) := by ring
  have hE : (D * (q.totient : ℝ)) * Xmain ≤
      ((U : ℝ) ^ 2 / (C0 : ℝ)) * V +
        ((q : ℝ) / (C0 : ℝ)) * Nerr * (2 * (U : ℝ)) := by
    dsimp [Xmain]
    rw [mul_add]
    exact _root_.add_le_add hmainLe herrLe
  rw [← totient_primeProduct_eq_primeUnitCount T hTprime] at hbase
  dsimp [q, kpow, Vc, V, Nerr, D, Xmain] at hbase hE ⊢
  have hY0 : 0 ≤ (Y : ℝ) / 2 := by positivity
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hE L) hY0).trans
  exact hbase

end OpenProofs.Lib.P394Imported
end

/- Source unit: PrimeWeightedBlockLower.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PrimeWeightedBlockLower.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Chebyshev lower bound for weighted prime blocks
-/

open Nat Finset Filter Asymptotics

namespace OpenProofs.Lib.P394Imported

/-- Reciprocal sum on `(A,U]` is the difference of endpoint sums. -/
theorem sum_largePrimeInterval_one_div
    {A U : ℕ} (hAU : A ≤ U) :
    (∑ p ∈ largePrimeInterval A U, (1 / (p : ℝ))) =
      primeReciprocalSum U - primeReciprocalSum A := by
  have hsub : A.primesLE ⊆ U.primesLE := Nat.primesLE_mono hAU
  have hs := Finset.sum_sdiff hsub (f := fun p : ℕ ↦ (1 / (p : ℝ)))
  unfold largePrimeInterval primeReciprocalSum
  linarith

/-- A reciprocal lower bound on `(N,16N]` gives a weighted-prime lower bound
larger by `N²`. -/
theorem mul_sq_reciprocalBlock_le_primeIntervalWeightedMass
    {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ 2 *
        (primeReciprocalSum (16 * N) - primeReciprocalSum N) ≤
      primeIntervalWeightedMass N (16 * N) := by
  rw [← sum_largePrimeInterval_one_div (show N ≤ 16 * N by omega)]
  unfold primeIntervalWeightedMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpN := (mem_largePrimeInterval_iff.mp hp).1
  have hpprime := (mem_largePrimeInterval_iff.mp hp).2.2
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
  rw [show (N : ℝ) ^ 2 * (1 / (p : ℝ)) = (N : ℝ) ^ 2 / p by ring]
  apply (div_le_iff₀ hpR).2
  have hpNR : (N : ℝ) ≤ p := by exact_mod_cast hpN.le
  nlinarith

/-- Finite weighted block lower bound from the standard reciprocal block
estimate. -/
theorem log_two_mul_sq_div_le_primeIntervalWeightedMass
    {N : ℕ} (hN : 0 < N)
    (hrecip : Real.log 2 / (16 * Real.log N) ≤
      primeReciprocalSum (16 * N) - primeReciprocalSum N) :
    Real.log 2 * (N : ℝ) ^ 2 / (16 * Real.log N) ≤
      primeIntervalWeightedMass N (16 * N) := by
  have hN2 : 0 ≤ (N : ℝ) ^ 2 := by positivity
  calc
    Real.log 2 * (N : ℝ) ^ 2 / (16 * Real.log N) =
        (N : ℝ) ^ 2 * (Real.log 2 / (16 * Real.log N)) := by ring
    _ ≤ (N : ℝ) ^ 2 *
        (primeReciprocalSum (16 * N) - primeReciprocalSum N) :=
      mul_le_mul_of_nonneg_left hrecip hN2
    _ ≤ primeIntervalWeightedMass N (16 * N) :=
      mul_sq_reciprocalBlock_le_primeIntervalWeightedMass hN

/-- Eventually every block `(N,16N]` has weighted prime mass
`≫N²/log N`, with an explicit constant. -/
theorem eventually_weightedPrimeBlock_lower :
    ∀ᶠ N : ℕ in atTop,
      Real.log 2 * (N : ℝ) ^ 2 / (16 * Real.log N) ≤
        primeIntervalWeightedMass N (16 * N) := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_primeReciprocal_block_lower] with N hN hrecip
  exact log_two_mul_sq_div_le_primeIntervalWeightedMass hN hrecip

end OpenProofs.Lib.P394Imported
end

/- Source unit: LargePrimeProductEmbedding.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/LargePrimeProductEmbedding.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Injective embedding of selected-modulus/large-prime pairs
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- A prime above every prime in `P` cannot be confused with the selected
prime product. Thus representations `ell·∏T` are unique. -/
theorem largePrime_mul_primeProduct_injective
    (P T U : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hTP : T ⊆ P) (hUP : U ⊆ P) {y ell r : ℕ}
    (hPupper : ∀ p ∈ P, p ≤ y)
    (hell : ell.Prime) (hr : r.Prime) (hyell : y < ell) (hyr : y < r)
    (heq : ell * primeProduct T = r * primeProduct U) :
    T = U ∧ ell = r := by
  have helldvd : ell ∣ r * primeProduct U := by
    rw [← heq]
    exact dvd_mul_right ell (primeProduct T)
  rcases hell.dvd_mul.mp helldvd with hellr | hellq
  · have hellEq : ell = r :=
      (Nat.prime_dvd_prime_iff_eq hell hr).mp hellr
    subst r
    have hqeq : primeProduct T = primeProduct U := by
      exact Nat.eq_of_mul_eq_mul_left hell.pos heq
    exact ⟨primeProduct_injective_on_prime_sets
      (fun p hp ↦ hprime p (hTP hp))
      (fun p hp ↦ hprime p (hUP hp)) hqeq, rfl⟩
  · rw [primeProduct] at hellq
    obtain ⟨p, hpU, hellp⟩ :=
      (_root_.Prime.dvd_finsetProd_iff hell.prime (fun p : ℕ ↦ p)).mp hellq
    have heqPrime : ell = p :=
      (Nat.prime_dvd_prime_iff_eq hell (hprime p (hUP hpU))).mp hellp
    have hpY := hPupper p (hUP hpU)
    omega

/-- Finite set of shifted-good primes for a selected modulus. -/
noncomputable def shiftedGoodPrimeSet
    (P : Finset ℕ) (K Y A U : ℕ) (hprime : ∀ p ∈ P, p.Prime) : Finset ℕ := by
  classical
  exact (largePrimeInterval A U).filter (fun ell ↦
    if hcop : ell.Coprime (primeProduct P) then
      ZMod.unitOfCoprime ell hcop ∉
        globalShiftedRootBadUnitSet P K Y hprime
    else False)

/-- The indicator-form shifted-good mass is exactly a sum over its support. -/
theorem shiftedGoodPrimeTMass_eq_sum_set
    (P : Finset ℕ) (K Y A U : ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    shiftedGoodPrimeTMass P K Y A U hprime =
      ∑ ell ∈ shiftedGoodPrimeSet P K Y A U hprime,
        (t K (ell * primeProduct P) : ℝ) := by
  classical
  unfold shiftedGoodPrimeTMass shiftedGoodPrimeSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ell hell
  by_cases hcop : ell.Coprime (primeProduct P)
  · by_cases hgood : ZMod.unitOfCoprime ell hcop ∉
        globalShiftedRootBadUnitSet P K Y hprime
    · simp [hcop, hgood]
    · have hbad : ZMod.unitOfCoprime ell hcop ∈
          globalShiftedRootBadUnitSet P K Y hprime := not_not.mp hgood
      simp [hcop, hbad]
  · simp [hcop]

/-- Nested large-prime constructions over selected subsets inject into the
ordinary `t_K` sum whenever all represented integers lie in `[1,X]`. -/
theorem sum_selected_largePrime_t_le_full_sum
    (K X y : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hPupper : ∀ p ∈ P, p ≤ y)
    (outer : Finset (Finset ℕ)) (L : Finset ℕ → Finset ℕ)
    (houter : ∀ T ∈ outer, T ⊆ P)
    (hLprime : ∀ T ∈ outer, ∀ ell ∈ L T, ell.Prime)
    (hLlarge : ∀ T ∈ outer, ∀ ell ∈ L T, y < ell)
    (hLX : ∀ T ∈ outer, ∀ ell ∈ L T,
      0 < ell * primeProduct T ∧ ell * primeProduct T ≤ X) :
    (∑ T ∈ outer, ∑ ell ∈ L T,
      (t K (ell * primeProduct T) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
  classical
  let pairs := outer.sigma L
  let g : (T : Finset ℕ) × Nat → ℕ := fun z ↦ z.snd * primeProduct z.fst
  have hginj : Set.InjOn g (↑pairs) := by
    intro a ha b hb hab
    have ha' := Finset.mem_sigma.mp ha
    have hb' := Finset.mem_sigma.mp hb
    have huniq := largePrime_mul_primeProduct_injective P a.fst b.fst hprime
      (houter a.fst ha'.1) (houter b.fst hb'.1) hPupper
      (hLprime a.fst ha'.1 a.snd ha'.2)
      (hLprime b.fst hb'.1 b.snd hb'.2)
      (hLlarge a.fst ha'.1 a.snd ha'.2)
      (hLlarge b.fst hb'.1 b.snd hb'.2) hab
    apply Sigma.ext huniq.1
    exact heq_of_eq huniq.2
  have himage : pairs.image g ⊆ Finset.Icc 1 X := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    have ha' := Finset.mem_sigma.mp ha
    exact Finset.mem_Icc.mpr (hLX a.fst ha'.1 a.snd ha'.2)
  calc
    (∑ T ∈ outer, ∑ ell ∈ L T,
      (t K (ell * primeProduct T) : ℝ)) =
        ∑ a ∈ pairs, (t K (g a) : ℝ) := by
      exact Finset.sum_sigma' outer L
        (fun T ell ↦ (t K (ell * primeProduct T) : ℝ))
    _ = ∑ n ∈ pairs.image g, (t K n : ℝ) := by
      rw [Finset.sum_image hginj]
    _ ≤ ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro n hn hnot
      positivity

end OpenProofs.Lib.P394Imported
end

/- Source unit: ParameterFloor.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ParameterFloor.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Elementary floor bounds for moving-modulus parameters
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- If `a` is at least twice a positive divisor scale `d`, then the floor
`a/d` is at least the real half-quotient `a/(2d)`. -/
theorem half_real_div_le_cast_nat_div
    {a d : ℕ} (hd : 0 < d) (h2d : 2 * d ≤ a) :
    (a : ℝ) / (2 * (d : ℝ)) ≤ ((a / d : ℕ) : ℝ) := by
  let v := a / d
  have hv1 : 1 ≤ v := by
    dsimp [v]
    exact (Nat.le_div_iff_mul_le hd).2 (by omega)
  have halt : a < d * (v + 1) := by
    dsimp [v]
    exact Nat.lt_mul_div_succ a hd
  have hvsum : v + 1 ≤ 2 * v := by omega
  have hmul : d * (v + 1) ≤ d * (2 * v) :=
    Nat.mul_le_mul_left d hvsum
  have ha : a ≤ 2 * d * v := by
    calc
      a ≤ d * (v + 1) := halt.le
      _ ≤ d * (2 * v) := hmul
      _ = 2 * d * v := by ring
  have haR : (a : ℝ) ≤ (2 * (d : ℝ)) * (v : ℝ) := by
    exact_mod_cast ha
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).2
  simpa [mul_comm, mul_left_comm, mul_assoc] using haR

/-- The canonical shifted-root horizon has the expected lower scale. -/
theorem horizon_floor_lower
    (K C0 q r : ℕ) (hK : 0 < K) (hC0 : 0 < C0)
    (hlarge : 2 * (C0 * K ^ (r + 1)) ≤ q) :
    (q : ℝ) / (2 * ((C0 * K ^ (r + 1) : ℕ) : ℝ)) ≤
      ((q / (C0 * K ^ (r + 1)) : ℕ) : ℝ) := by
  apply half_real_div_le_cast_nat_div
  · exact mul_pos hC0 (pow_pos hK _)
  · exact hlarge

/-- The canonical large-prime block base `X/(32q)` is at least
`X/(64q)` in reals when `64q≤X`. -/
theorem primeBase_floor_lower
    (X q : ℕ) (hq : 0 < q) (hlarge : 64 * q ≤ X) :
    (X : ℝ) / (64 * (q : ℝ)) ≤ ((X / (32 * q) : ℕ) : ℝ) := by
  have hd : 0 < 32 * q := mul_pos (by omega) hq
  have h2 : 2 * (32 * q) ≤ X := by
    calc
      2 * (32 * q) = 64 * q := by ring
      _ ≤ X := hlarge
  have h := half_real_div_le_cast_nat_div hd h2
  have hden : (2 : ℝ) * ((32 * q : ℕ) : ℝ) = 64 * (q : ℝ) := by
    push_cast
    ring
  rw [hden] at h
  exact h

/-- Every prime in the block above `N=X/(32q)` produces a represented integer
at most `X`. -/
theorem primeBlock_mul_modulus_le
    (X q ell : ℕ) (hell : ell ≤ 16 * (X / (32 * q))) :
    ell * q ≤ X := by
  calc
    ell * q ≤ (16 * (X / (32 * q))) * q := Nat.mul_le_mul_right q hell
    _ ≤ X := by
      have hdiv := Nat.div_mul_le_self X (32 * q)
      nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: EulerHarmonic.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/EulerHarmonic.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega

/-- Every positive `d≤N` divides the `N`th power of the product of all primes
at most `N`. -/
theorem dvd_primeProduct_primesLE_pow
    {d N : ℕ} (hd : d ∈ Finset.Icc 1 N) :
    d ∣ (primeProduct N.primesLE) ^ N := by
  have hdI := Finset.mem_Icc.mp hd
  have hd0 : d ≠ 0 := by omega
  have hNpos : 0 < N := lt_of_lt_of_le (by omega) hdI.2
  have hQ0 : primeProduct N.primesLE ≠ 0 := by
    unfold primeProduct
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (Nat.mem_primesLE.mp hp).2.ne_zero
  apply (Nat.factorization_le_iff_dvd hd0 (pow_ne_zero N hQ0)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · have hp_le_d := Nat.le_of_dvd (by omega) hpd
      have hpN : p ∈ N.primesLE := Nat.mem_primesLE.mpr
        ⟨hp_le_d.trans hdI.2, hp⟩
      have hpQ : p ∣ primeProduct N.primesLE := by
        unfold primeProduct
        exact Finset.dvd_prod_of_mem (fun z : ℕ ↦ z) hpN
      have hfacQ : 1 ≤ (primeProduct N.primesLE).factorization p :=
        (hp.dvd_iff_one_le_factorization hQ0).mp hpQ
      have hpowdvd : p ^ (d.factorization p) ∣ d :=
        (hp.pow_dvd_iff_le_factorization hd0).mpr le_rfl
      have hpowle : p ^ (d.factorization p) ≤ d :=
        Nat.le_of_dvd (by omega) hpowdvd
      have htwo : 2 ^ (d.factorization p) ≤ p ^ (d.factorization p) :=
        Nat.pow_le_pow_left hp.two_le _
      have hfacN : d.factorization p ≤ N :=
        (nat_le_two_pow _).trans htwo |>.trans hpowle |>.trans hdI.2
      rw [Nat.factorization_pow]
      change d.factorization p ≤ N * (primeProduct N.primesLE).factorization p
      exact hfacN.trans (Nat.le_mul_of_pos_right N hfacQ)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime d hp]
    exact Nat.zero_le _

/-- Reciprocal divisor sum is the ordinary divisor sum divided by the
integer. -/
theorem sum_divisors_inv_eq_sigma_div {M : ℕ} (hM : 0 < M) :
    (∑ d ∈ M.divisors, (1 / (d : ℝ))) =
      ((ArithmeticFunction.sigma 1 M : ℕ) : ℝ) / (M : ℝ) := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdmem := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdmem.1 hM
  have hmul : M / d * d = M := Nat.div_mul_cancel hdmem.1
  have hMR : (M : ℝ) ≠ 0 := by positivity
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hmulR : (((M / d : ℕ) : ℝ) * (d : ℝ)) = (M : ℝ) := by
    exact_mod_cast hmul
  field_simp
  simpa [mul_comm] using hmulR.symm

/-- One finite geometric Euler factor, multiplied by `1-1/p`, is at most
one. -/
theorem geom_euler_factor_le_one {p N : ℕ} (hp : p.Prime) :
    ((∑ i ∈ Finset.range (N + 1), ((p ^ i : ℕ) : ℝ)) /
        ((p ^ N : ℕ) : ℝ)) * (1 - 1 / (p : ℝ)) ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpowR : (0 : ℝ) < ((p ^ N : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hp.pos N
  have hgeom :
      (∑ i ∈ Finset.range (N + 1), ((p ^ i : ℕ) : ℝ)) *
          ((p : ℝ) - 1) = (p : ℝ) ^ (N + 1) - 1 := by
    simpa only [Nat.cast_pow] using (geom_sum_mul (p : ℝ) (N + 1))
  have heq :
      ((∑ i ∈ Finset.range (N + 1), ((p ^ i : ℕ) : ℝ)) /
          ((p ^ N : ℕ) : ℝ)) * (1 - 1 / (p : ℝ)) =
        ((p : ℝ) ^ (N + 1) - 1) / ((p : ℝ) ^ (N + 1)) := by
    calc
      ((∑ i ∈ Finset.range (N + 1), ((p ^ i : ℕ) : ℝ)) /
          ((p ^ N : ℕ) : ℝ)) * (1 - 1 / (p : ℝ)) =
        ((∑ i ∈ Finset.range (N + 1), ((p ^ i : ℕ) : ℝ)) *
          ((p : ℝ) - 1)) / (((p : ℝ) ^ N) * (p : ℝ)) := by
            push_cast
            field_simp
      _ = ((p : ℝ) ^ (N + 1) - 1) / ((p : ℝ) ^ (N + 1)) := by
        rw [hgeom, pow_succ]
  rw [heq]
  exact (div_le_one (by positivity : (0 : ℝ) < (p : ℝ) ^ (N + 1))).2
    (sub_le_self _ (by norm_num))

/-- The reciprocal divisor sum of the universal smooth multiple, times its
finite Euler density, is at most one. -/
theorem sum_divisors_universal_mul_euler_le_one
    {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ ((primeProduct N.primesLE) ^ N).divisors,
        (1 / (d : ℝ))) *
      localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) ≤ 1 := by
  let P := N.primesLE
  let Q := primeProduct P
  let M := Q ^ N
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hQ0 : Q ≠ 0 := by
    dsimp [Q, primeProduct]
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hPprime p hp).ne_zero
  have hMpos : 0 < M := pow_pos (Nat.pos_of_ne_zero hQ0) N
  have hpfM : M.primeFactors = P := by
    dsimp [M]
    rw [Nat.primeFactors_pow Q hN.ne', primeFactors_primeProduct P hPprime]
  have hfacM : ∀ p ∈ P, M.factorization p = N := by
    intro p hpP
    have hp := hPprime p hpP
    have hpQ : p ∣ Q := by
      dsimp [Q, primeProduct]
      exact Finset.dvd_prod_of_mem (fun z : ℕ ↦ z) hpP
    have hsq : Squarefree Q := squarefree_primeProduct P hPprime
    have hfacQ : Q.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree hsq hp hpQ
    dsimp [M]
    rw [Nat.factorization_pow]
    change N * Q.factorization p = N
    rw [hfacQ, mul_one]
  rw [sum_divisors_inv_eq_sigma_div hMpos]
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hMpos.ne']
  rw [hpfM]
  have hprodFac :
      (∏ p ∈ P, ∑ i ∈ Finset.range (M.factorization p + 1), p ^ (i * 1)) =
        ∏ p ∈ P, ∑ i ∈ Finset.range (N + 1), p ^ i := by
    apply Finset.prod_congr rfl
    intro p hpP
    rw [hfacM p hpP]
    simp only [mul_one]
  rw [hprodFac]
  have hMprod : (M : ℝ) = ∏ p ∈ P, ((p ^ N : ℕ) : ℝ) := by
    dsimp [M, Q, primeProduct]
    rw [← Finset.prod_pow]
    push_cast
    rfl
  rw [hMprod]
  push_cast
  unfold localEulerProduct
  change ((∏ p ∈ P, ∑ i ∈ Finset.range (N + 1), ((p : ℝ) ^ i)) /
      ∏ p ∈ P, ((p : ℝ) ^ N)) *
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ 1
  rw [← Finset.prod_div_distrib]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_one
  · intro p hpP
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), ((p ^ i : ℕ) : ℝ) := by
      positivity
    have hfactor0 : 0 ≤ 1 - 1 / (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hPprime p hpP).one_le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPprime p hpP).pos
      exact sub_nonneg.mpr ((div_le_one hp0).2 hp1)
    positivity
  · intro p hpP
    simpa only [Nat.cast_pow] using
      (geom_euler_factor_le_one (N := N) (hPprime p hpP))

/-- Sharp elementary Mertens upper bound: the Euler density over all primes
at most `N` is at most the reciprocal harmonic number. -/
theorem harmonic_mul_primeEuler_le_one {N : ℕ} (hN : 0 < N) :
    ((harmonic N : ℚ) : ℝ) *
      localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) ≤ 1 := by
  let M := (primeProduct N.primesLE) ^ N
  have hsub : Finset.Icc 1 N ⊆ M.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨dvd_primeProduct_primesLE_pow hd, by
        dsimp [M, primeProduct]
        exact pow_ne_zero N (Finset.prod_ne_zero_iff.mpr fun p hp ↦
          (Nat.mem_primesLE.mp hp).2.ne_zero)⟩
  have hsum : (((harmonic N : ℚ) : ℝ)) ≤
      ∑ d ∈ M.divisors, (1 / (d : ℝ)) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun d : ℕ ↦ ((d : ℝ)⁻¹)) hsub (by
        intro d hd hnot
        positivity)
    simpa [one_div] using hs
  have hV0 : 0 ≤ localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) := by
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      exact (div_le_one hp0).2 (by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  apply (mul_le_mul_of_nonneg_right hsum hV0).trans
  dsimp [M]
  exact sum_divisors_universal_mul_euler_le_one hN

/-- Consequently the full finite prime Euler density is at most `1/log(N+1)`. -/
theorem primeEuler_le_inv_log_add_one {N : ℕ} (hN : 0 < N) :
    localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) ≤
      1 / Real.log (N + 1 : ℕ) := by
  have hlog := log_add_one_le_harmonic N
  have hHV := harmonic_mul_primeEuler_le_one hN
  have hlogpos : 0 < Real.log (N + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N + 1 by omega))
  have hV0 : 0 ≤ localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) := by
    apply localEulerProduct_nonneg
    · intro p hp; positivity
    · intro p hp
      have hp0 : (0 : ℝ) < p := by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      exact (div_le_one hp0).2 (by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  rw [le_div_iff₀ hlogpos]
  calc
    localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) *
        Real.log (N + 1 : ℕ) ≤
      localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) *
        (((harmonic N : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog hV0
    _ = (((harmonic N : ℚ) : ℝ)) *
        localEulerProduct N.primesLE (fun p ↦ 1 / (p : ℝ)) := by ring
    _ ≤ 1 := hHV

end OpenProofs.Lib.P394Imported
end

/- Source unit: GeneralEulerPower.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GeneralEulerPower.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Sharp powered Euler comparisons for general root weights
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

variable {α : Type*}

/-- Local numerator comparison with the exact exponent `1-1/K`, expressed
without real powers. -/
theorem combinedEulerFactor_pow_le
    {K : ℕ} (hK : 0 < K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((1 - x) * (1 + x / (K : ℝ))) ^ K ≤ (1 - x) ^ (K - 1) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hbase0 : 0 ≤ 1 + x / (K : ℝ) := by positivity
  have hexpBase : 1 + x / (K : ℝ) ≤ Real.exp (x / (K : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (x / (K : ℝ))
  have hpow : (1 + x / (K : ℝ)) ^ K ≤ Real.exp x := by
    calc
      (1 + x / (K : ℝ)) ^ K ≤ (Real.exp (x / (K : ℝ))) ^ K :=
        pow_le_pow_left₀ hbase0 hexpBase K
      _ = Real.exp ((K : ℝ) * (x / (K : ℝ))) :=
        (Real.exp_nat_mul (x / (K : ℝ)) K).symm
      _ = Real.exp x := by field_simp
  have hneg : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  have hcore : (1 - x) * (1 + x / (K : ℝ)) ^ K ≤ 1 := by
    calc
      (1 - x) * (1 + x / (K : ℝ)) ^ K ≤
          Real.exp (-x) * (1 + x / (K : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_right hneg (pow_nonneg hbase0 K)
      _ ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hsub0 : 0 ≤ (1 - x) ^ (K - 1) := by positivity
  calc
    ((1 - x) * (1 + x / (K : ℝ))) ^ K =
        (1 - x) ^ (K - 1) *
          ((1 - x) * (1 + x / (K : ℝ)) ^ K) := by
      have hKs : K - 1 + 1 = K := by omega
      have hpowSub : (1 - x) ^ K = (1 - x) ^ (K - 1) * (1 - x) := by
        nth_rewrite 1 [← hKs]
        rw [pow_succ]
      rw [mul_pow, hpowSub]
      ring
    _ ≤ (1 - x) ^ (K - 1) * 1 :=
      mul_le_mul_of_nonneg_left hcore hsub0
    _ = (1 - x) ^ (K - 1) := by ring

/-- Product numerator comparison:
`(V·∏(1+1/(Kp)))^K ≤ V^(K-1)`. -/
theorem combinedEulerProduct_pow_le
    (K : ℕ) (hK : 0 < K) (P : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ P, 0 ≤ x i) (hx1 : ∀ i ∈ P, x i ≤ 1) :
    (localEulerProduct P x *
      ∏ i ∈ P, (1 + x i / (K : ℝ))) ^ K ≤
        (localEulerProduct P x) ^ (K - 1) := by
  unfold localEulerProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  calc
    (∏ i ∈ P, ((1 - x i) * (1 + x i / (K : ℝ))) ^ K) ≤
        ∏ i ∈ P, (1 - x i) ^ (K - 1) := by
      apply Finset.prod_le_prod
      · intro i hi
        apply pow_nonneg
        exact mul_nonneg (sub_nonneg.mpr (hx1 i hi))
          (add_nonneg zero_le_one (div_nonneg (hx0 i hi)
            (by exact_mod_cast hK.le)))
      · intro i hi
        exact combinedEulerFactor_pow_le hK (hx0 i hi) (hx1 i hi)
    _ = (∏ i ∈ P, (1 - x i)) ^ (K - 1) :=
      Finset.prod_pow P (K - 1) (fun i ↦ 1 - x i)

/-- Local denominator comparison. For primes large enough that
`x≤1/(2(2K+1))`, the root factor has exponent strictly larger than
`1/(K+1)`: `(1-x)^2(1+x/K)^(2K+1)≥1`. -/
theorem one_le_denominatorEulerFactor
    {K : ℕ} (hK : 0 < K) {x : ℝ} (hx0 : 0 ≤ x)
    (hxsmall : 2 * (2 * K + 1 : ℕ) * x ≤ 1) :
    1 ≤ (1 - x) ^ 2 * (1 + x / (K : ℝ)) ^ (2 * K + 1) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  let b : ℕ := 2 * K + 1
  have hbpos : 0 < b := by dsimp [b]; omega
  have hxhalf : 2 * x ≤ 1 := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    change 2 * (b : ℝ) * x ≤ 1 at hxsmall
    nlinarith
  have hminus0 : 0 ≤ 1 - 2 * x := by linarith
  have hminus : 1 - 2 * x ≤ (1 - x) ^ 2 := by nlinarith [sq_nonneg x]
  have hbern : 1 + (b : ℝ) * (x / (K : ℝ)) ≤
      (1 + x / (K : ℝ)) ^ b := by
    have hneg : (-2 : ℝ) ≤ x / (K : ℝ) := by
      have := div_nonneg hx0 hKR.le
      linarith
    simpa using one_add_mul_le_pow hneg b
  have hlin0 : 0 ≤ 1 + (b : ℝ) * (x / (K : ℝ)) := by positivity
  have hproduct :
      (1 - 2 * x) * (1 + (b : ℝ) * (x / (K : ℝ))) ≤
        (1 - x) ^ 2 * (1 + x / (K : ℝ)) ^ b :=
    mul_le_mul hminus hbern hlin0 (sq_nonneg (1 - x))
  have hleft : 1 ≤
      (1 - 2 * x) * (1 + (b : ℝ) * (x / (K : ℝ))) := by
    have hbEq : (b : ℝ) = 2 * (K : ℝ) + 1 := by dsimp [b]; push_cast; ring
    have hsmallR : 2 * (b : ℝ) * x ≤ 1 := by
      change 2 * (b : ℝ) * x ≤ 1 at hxsmall
      exact hxsmall
    rw [hbEq]
    field_simp
    nlinarith
  exact hleft.trans hproduct

/-- Product denominator comparison:
`1 ≤ V²·(∏(1+1/(Kp)))^(2K+1)`. -/
theorem one_le_denominatorEulerProduct
    (K : ℕ) (hK : 0 < K) (P : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ P, 0 ≤ x i)
    (hxsmall : ∀ i ∈ P, 2 * (2 * K + 1 : ℕ) * x i ≤ 1) :
    1 ≤ (localEulerProduct P x) ^ 2 *
      (∏ i ∈ P, (1 + x i / (K : ℝ))) ^ (2 * K + 1) := by
  unfold localEulerProduct
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    1 = ∏ _i ∈ P, (1 : ℝ) := by simp
    _ ≤ ∏ i ∈ P, (1 - x i) ^ 2 *
        (1 + x i / (K : ℝ)) ^ (2 * K + 1) := by
      apply Finset.prod_le_prod
      · intro i hi
        norm_num
      · intro i hi
        exact one_le_denominatorEulerFactor hK (hx0 i hi) (hxsmall i hi)

end OpenProofs.Lib.P394Imported
end

/- Source unit: WeightedSubsetTruncation.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/WeightedSubsetTruncation.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Weighted subset cardinality truncation
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Subsets of cardinality at most `S`. -/
def boundedCardSubsets (P : Finset ℕ) (S : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun U ↦ U.card ≤ S)

/-- The first cardinality moment of powerset product weights is at most the
Euler product times the total one-point weight. -/
theorem sum_powerset_card_mul_prod_le
    (P : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ P, 0 ≤ x i) :
    (∑ U ∈ P.powerset, (U.card : ℝ) * ∏ i ∈ U, x i) ≤
      (∏ i ∈ P, (1 + x i)) * ∑ i ∈ P, x i := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
      have hnonnegP : 0 ≤ ∏ i ∈ P, (1 + x i) := by
        apply Finset.prod_nonneg
        intro i hi
        exact add_nonneg zero_le_one
          (hx i (Finset.mem_insert_of_mem hi))
      have hsumP : 0 ≤ ∑ i ∈ P, x i :=
        Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
      have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a P)
      have hPinj : Set.InjOn (insert a) (↑P.powerset : Set (Finset ℕ)) := by
        intro U hU V hV huv
        have hUa : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
        have hVa : a ∉ V := fun h ↦ ha (Finset.mem_powerset.mp hV h)
        calc
          U = (insert a U).erase a := (Finset.erase_insert hUa).symm
          _ = (insert a V).erase a := by rw [huv]
          _ = V := Finset.erase_insert hVa
      have hdisj : Disjoint P.powerset (P.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro U hUP hUimg
        obtain ⟨V, hVP, hVU⟩ := Finset.mem_image.mp hUimg
        have haU : a ∈ U := hVU ▸ Finset.mem_insert_self a V
        exact ha (Finset.mem_powerset.mp hUP haU)
      have ih' := ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
      rw [Finset.powerset_insert P a, Finset.sum_union hdisj,
        Finset.sum_image hPinj, Finset.prod_insert ha, Finset.sum_insert ha]
      have himage :
          (∑ U ∈ P.powerset,
            ((insert a U).card : ℝ) * ∏ i ∈ insert a U, x i) =
          x a * (∑ U ∈ P.powerset,
            (U.card : ℝ) * ∏ i ∈ U, x i) +
          x a * (∏ i ∈ P, (1 + x i)) := by
        calc
          (∑ U ∈ P.powerset,
            ((insert a U).card : ℝ) * ∏ i ∈ insert a U, x i) =
            ∑ U ∈ P.powerset,
              (x a * ((U.card : ℝ) * ∏ i ∈ U, x i) +
                x a * ∏ i ∈ U, x i) := by
              apply Finset.sum_congr rfl
              intro U hU
              have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
              rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU]
              push_cast
              ring
          _ = x a * (∑ U ∈ P.powerset,
                (U.card : ℝ) * ∏ i ∈ U, x i) +
              x a * (∑ U ∈ P.powerset, ∏ i ∈ U, x i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = x a * (∑ U ∈ P.powerset,
                (U.card : ℝ) * ∏ i ∈ U, x i) +
              x a * (∏ i ∈ P, (1 + x i)) := by
            rw [sum_powerset_prod_eq_prod_one_add]
      rw [himage]
      have hcoeff0 : 0 ≤ 1 + x a := by positivity
      have hscaled := mul_le_mul_of_nonneg_left ih' hcoeff0
      have hextra : 0 ≤ x a * x a * (∏ i ∈ P, (1 + x i)) := by positivity
      nlinarith

/-- Weight of subsets whose cardinality exceeds `S`. -/
def largeCardSubsetWeight (P : Finset ℕ) (S : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ U ∈ P.powerset.filter (fun U ↦ S < U.card), ∏ i ∈ U, x i

/-- A first-moment Markov bound for the large-cardinality subset weight. -/
theorem largeCardSubsetWeight_mul_le
    (P : Finset ℕ) (S : ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ P, 0 ≤ x i) :
    (S + 1 : ℝ) * largeCardSubsetWeight P S x ≤
      (∏ i ∈ P, (1 + x i)) * ∑ i ∈ P, x i := by
  apply le_trans ?_ (sum_powerset_card_mul_prod_le P x hx)
  unfold largeCardSubsetWeight
  rw [Finset.mul_sum]
  calc
    (∑ U ∈ P.powerset.filter (fun U ↦ S < U.card),
      (S + 1 : ℝ) * ∏ i ∈ U, x i) ≤
      ∑ U ∈ P.powerset.filter (fun U ↦ S < U.card),
        (U.card : ℝ) * ∏ i ∈ U, x i := by
      apply Finset.sum_le_sum
      intro U hU
      have hcard : S + 1 ≤ U.card := by
        exact Nat.succ_le_iff.mpr (Finset.mem_filter.mp hU).2
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard
      · apply Finset.prod_nonneg
        intro i hi
        exact hx i (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hi)
    _ ≤ ∑ U ∈ P.powerset, (U.card : ℝ) * ∏ i ∈ U, x i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro U hU hnot
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi ↦
        hx i (Finset.mem_powerset.mp hU hi))

/-- If the cutoff is four times the total point weight, bounded-cardinality
subsets retain at least three quarters of the full Euler weight. -/
theorem three_mul_euler_le_four_mul_boundedSubsetWeight
    (P : Finset ℕ) (S : ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ P, 0 ≤ x i)
    (hcut : 4 * (∑ i ∈ P, x i) ≤ (S + 1 : ℝ)) :
    3 * (∏ i ∈ P, (1 + x i)) ≤
      4 * (∑ U ∈ boundedCardSubsets P S, ∏ i ∈ U, x i) := by
  let E : ℝ := ∏ i ∈ P, (1 + x i)
  let B : ℝ := ∑ U ∈ boundedCardSubsets P S, ∏ i ∈ U, x i
  let D : ℝ := largeCardSubsetWeight P S x
  have hE0 : 0 ≤ E := by
    dsimp [E]
    apply Finset.prod_nonneg
    intro i hi
    exact add_nonneg zero_le_one (hx i hi)
  have hD0 : 0 ≤ D := by
    dsimp [D, largeCardSubsetWeight]
    apply Finset.sum_nonneg
    intro U hU
    apply Finset.prod_nonneg
    intro i hi
    exact hx i (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hi)
  have hpartition : B + D = E := by
    dsimp [B, D, E, boundedCardSubsets, largeCardSubsetWeight]
    rw [← Finset.sum_union]
    · have hUnion :
          P.powerset.filter (fun U ↦ U.card ≤ S) ∪
            P.powerset.filter (fun U ↦ S < U.card) = P.powerset := by
        ext U
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro (⟨hUP, hs⟩ | ⟨hUP, hl⟩)
          · exact hUP
          · exact hUP
        · intro hUP
          by_cases hs : U.card ≤ S
          · exact Or.inl ⟨hUP, hs⟩
          · exact Or.inr ⟨hUP, Nat.lt_of_not_ge hs⟩
      rw [hUnion, sum_powerset_prod_eq_prod_one_add]
    · rw [Finset.disjoint_left]
      intro U hsmall hlarge
      have hs := (Finset.mem_filter.mp hsmall).2
      have hl := (Finset.mem_filter.mp hlarge).2
      omega
  have hmarkov := largeCardSubsetWeight_mul_le P S x hx
  have hSD : (S + 1 : ℝ) * D ≤ E * ∑ i ∈ P, x i := by
    simpa [D, E] using hmarkov
  have hquarter : 4 * D ≤ E := by
    have hcutD := mul_le_mul_of_nonneg_right hcut hD0
    nlinarith
  nlinarith

/-- After removing the empty subset, at least half the Euler weight remains
when the full product is at least four. -/
theorem two_mul_euler_le_four_mul_nonemptyBoundedSubsetWeight
    (P : Finset ℕ) (S : ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ P, 0 ≤ x i)
    (hcut : 4 * (∑ i ∈ P, x i) ≤ (S + 1 : ℝ))
    (hE4 : 4 ≤ ∏ i ∈ P, (1 + x i)) :
    2 * (∏ i ∈ P, (1 + x i)) ≤
      4 * (∑ U ∈ (boundedCardSubsets P S).erase ∅,
        ∏ i ∈ U, x i) := by
  have hthree := three_mul_euler_le_four_mul_boundedSubsetWeight P S x hx hcut
  have hempty : (∅ : Finset ℕ) ∈ boundedCardSubsets P S := by
    simp [boundedCardSubsets]
  have herase := Finset.sum_erase_add (s := boundedCardSubsets P S)
    (f := fun U ↦ ∏ i ∈ U, x i) hempty
  simp only [Finset.prod_empty] at herase
  nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: GlobalDenominatorFinite.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GlobalDenominatorFinite.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Finite global denominator lower bound
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Canonical shifted-root horizon for a selected subset. -/
def selectedHorizon (K C0 : ℕ) (T : Finset ℕ) : ℕ :=
  primeProduct T / (C0 * K ^ (T.card + 1))

/-- Canonical base of the large-prime block attached to a selected subset. -/
def selectedPrimeBase (X : ℕ) (T : Finset ℕ) : ℕ :=
  X / (32 * primeProduct T)

/-- F-085 specialized to the canonical horizon and prime block. -/
theorem canonical_fixedQ_shiftedGood_lower
    (P T : Finset ℕ) (K C0 X R : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hTP : T ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ T, K < p)
    (hPupper : ∀ p ∈ P, p ≤ selectedPrimeBase X T)
    (hheight : 2 * K ≤ selectedHorizon K C0 T * selectedPrimeBase X T)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)))
    {L : ℝ}
    (htotal : L ≤ primeIntervalWeightedMass (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T)) :
    ((selectedHorizon K C0 T : ℕ) : ℝ) / 2 *
      (L - (((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
          (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) -
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) *
            (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))) ≤
      shiftedGoodPrimeTMass T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp)) := by
  have hY : C0 * K ^ (T.card + 1) * selectedHorizon K C0 T ≤
      primeProduct T := by
    unfold selectedHorizon
    exact Nat.mul_div_le (primeProduct T) (C0 * K ^ (T.card + 1))
  have h := fixedQ_shiftedGoodPrimeTMass_lower_simplified
    P T K (selectedHorizon K C0 T) (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T) R C0 hK hC0 hTP hprime hlarge
      hPupper hheight hR htail hY htotal
  convert h using 1 <;> ring

/-- If the two bad terms consume at most half the Chebyshev main term, the
canonical fixed-q contribution retains `Y L/4`. -/
theorem quarter_horizon_primeMain_le_canonical_mass
    (P T : Finset ℕ) (K C0 X R : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hTP : T ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ T, K < p)
    (hPupper : ∀ p ∈ P, p ≤ selectedPrimeBase X T)
    (hheight : 2 * K ≤ selectedHorizon K C0 T * selectedPrimeBase X T)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)))
    (hbasepos : 0 < selectedPrimeBase X T)
    (hrecip : Real.log 2 /
        (16 * Real.log (selectedPrimeBase X T)) ≤
      primeReciprocalSum (16 * selectedPrimeBase X T) -
        primeReciprocalSum (selectedPrimeBase X T))
    (hbad : 2 *
      ((((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
          (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) *
            (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))) ≤
      Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
        (16 * Real.log (selectedPrimeBase X T))) :
    ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
        (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
          (16 * Real.log (selectedPrimeBase X T))) ≤
      shiftedGoodPrimeTMass T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp)) := by
  let L : ℝ := Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
    (16 * Real.log (selectedPrimeBase X T))
  let E : ℝ := (((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
      (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
    ((primeProduct T : ℝ) / (C0 : ℝ)) *
      ((truncatedSubsets (P \ T) R).card : ℝ) *
        (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))
  have htotal : L ≤ primeIntervalWeightedMass (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T) :=
    log_two_mul_sq_div_le_primeIntervalWeightedMass hbasepos hrecip
  have hfixed := canonical_fixedQ_shiftedGood_lower P T K C0 X R
    hK hC0 hTP hprime hlarge hPupper hheight hR htail htotal
  have hLE : L / 2 ≤ L - E := by
    dsimp [L, E] at hbad ⊢
    linarith
  have hY0 : 0 ≤ ((selectedHorizon K C0 T : ℕ) : ℝ) / 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hLE hY0
  dsimp [E] at hscaled
  have hmid : ((selectedHorizon K C0 T : ℕ) : ℝ) / 2 * (L / 2) ≤
      shiftedGoodPrimeTMass T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp)) := by
    exact hscaled.trans (by
      simpa only [sub_add_eq_sub_sub] using hfixed)
  dsimp [L] at hmid
  convert hmid using 1 <;> ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: GlobalDenominatorSum.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/GlobalDenominatorSum.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Summing the canonical denominator contributions injectively
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Nonempty selected subsets of cardinality at most `S`. -/
def denominatorSelectedSubsets (P : Finset ℕ) (S : ℕ) :
    Finset (Finset ℕ) :=
  (boundedCardSubsets P S).erase ∅

lemma mem_denominatorSelectedSubsets_iff {P T : Finset ℕ} {S : ℕ} :
    T ∈ denominatorSelectedSubsets P S ↔
      T ⊆ P ∧ T.card ≤ S ∧ T ≠ ∅ := by
  simp only [denominatorSelectedSubsets, Finset.mem_erase,
    boundedCardSubsets, Finset.mem_filter, Finset.mem_powerset]
  aesop

/-- The canonical fixed-modulus lower bounds can be summed over all nonempty
bounded-cardinality selected subsets: the associated large-prime products are
pairwise distinct and lie in the full summatory range. -/
theorem sum_canonical_selected_main_le_full_tSum
    (P : Finset ℕ) (K C0 X R y S : ℕ)
    (hK : 0 < K) (hC0 : 0 < C0)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKlarge : ∀ p ∈ P, K < p)
    (hPupper : ∀ p ∈ P, p ≤ y)
    (hR : Even R)
    (htail :
      (∑ p ∈ P, (1 / (p : ℝ))) ^ (R + 1) /
          ((R + 1).factorial : ℝ) ≤
        localEulerProduct P (fun p ↦ 1 / (p : ℝ)))
    (hbaseAbove : ∀ T ∈ denominatorSelectedSubsets P S,
      y < selectedPrimeBase X T)
    (hheight : ∀ T ∈ denominatorSelectedSubsets P S,
      2 * K ≤ selectedHorizon K C0 T * selectedPrimeBase X T)
    (hrecip : ∀ T ∈ denominatorSelectedSubsets P S,
      Real.log 2 / (16 * Real.log (selectedPrimeBase X T)) ≤
        primeReciprocalSum (16 * selectedPrimeBase X T) -
          primeReciprocalSum (selectedPrimeBase X T))
    (hbad : ∀ T ∈ denominatorSelectedSubsets P S, 2 *
      ((((16 * selectedPrimeBase X T : ℕ) : ℝ) ^ 2 /
          (C0 : ℝ)) * localEulerProduct P (fun p ↦ 1 / (p : ℝ)) +
        ((primeProduct T : ℝ) / (C0 : ℝ)) *
          ((truncatedSubsets (P \ T) R).card : ℝ) *
            (2 * ((16 * selectedPrimeBase X T : ℕ) : ℝ))) ≤
      Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
        (16 * Real.log (selectedPrimeBase X T))) :
    (∑ T ∈ denominatorSelectedSubsets P S,
      ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
        (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
          (16 * Real.log (selectedPrimeBase X T)))) ≤
      ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
  classical
  let outer := denominatorSelectedSubsets P S
  let L : Finset ℕ → Finset ℕ := fun T ↦
    if hTP : T ⊆ P then
      shiftedGoodPrimeSet T K (selectedHorizon K C0 T)
        (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
        (fun p hp ↦ hprime p (hTP hp))
    else ∅
  have houter : ∀ T ∈ outer, T ⊆ P := by
    intro T hT
    exact (mem_denominatorSelectedSubsets_iff.mp hT).1
  have hfixed : ∀ T ∈ outer,
      ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
          (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
            (16 * Real.log (selectedPrimeBase X T))) ≤
        ∑ ell ∈ L T, (t K (ell * primeProduct T) : ℝ) := by
    intro T hT
    have hTP := houter T hT
    have hquarter := quarter_horizon_primeMain_le_canonical_mass
      P T K C0 X R hK hC0 hTP hprime
      (fun p hp ↦ hKlarge p (hTP hp))
      (fun p hp ↦ (hPupper p hp).trans (hbaseAbove T hT).le)
      (hheight T hT) hR htail
      (Nat.zero_lt_of_lt (hbaseAbove T hT))
      (hrecip T hT) (hbad T hT)
    have hLeq : L T =
        shiftedGoodPrimeSet T K (selectedHorizon K C0 T)
          (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
          (fun p hp ↦ hprime p (hTP hp)) := by
      simp [L, hTP]
    rw [hLeq]
    exact hquarter.trans_eq (shiftedGoodPrimeTMass_eq_sum_set T K
      (selectedHorizon K C0 T) (selectedPrimeBase X T)
      (16 * selectedPrimeBase X T) (fun p hp ↦ hprime p (hTP hp)))
  have hLsubset : ∀ T ∈ outer,
      L T ⊆ largePrimeInterval (selectedPrimeBase X T)
        (16 * selectedPrimeBase X T) := by
    intro T hT
    have hTP := houter T hT
    have hLeq : L T =
        shiftedGoodPrimeSet T K (selectedHorizon K C0 T)
          (selectedPrimeBase X T) (16 * selectedPrimeBase X T)
          (fun p hp ↦ hprime p (hTP hp)) := by
      simp [L, hTP]
    rw [hLeq]
    unfold shiftedGoodPrimeSet
    exact Finset.filter_subset _ _
  have hLprime : ∀ T ∈ outer, ∀ ell ∈ L T, ell.Prime := by
    intro T hT ell hell
    exact (mem_largePrimeInterval_iff.mp (hLsubset T hT hell)).2.2
  have hLlarge : ∀ T ∈ outer, ∀ ell ∈ L T, y < ell := by
    intro T hT ell hell
    exact (hbaseAbove T hT).trans
      (mem_largePrimeInterval_iff.mp (hLsubset T hT hell)).1
  have hLX : ∀ T ∈ outer, ∀ ell ∈ L T,
      0 < ell * primeProduct T ∧ ell * primeProduct T ≤ X := by
    intro T hT ell hell
    have hTP := houter T hT
    have hellInterval := hLsubset T hT hell
    have hellPrime := (mem_largePrimeInterval_iff.mp hellInterval).2.2
    constructor
    · exact mul_pos hellPrime.pos (by
        unfold primeProduct
        exact Finset.prod_pos fun p hp ↦ (hprime p (hTP hp)).pos)
    · apply primeBlock_mul_modulus_le
      exact (mem_largePrimeInterval_iff.mp hellInterval).2.1
  calc
    (∑ T ∈ denominatorSelectedSubsets P S,
      ((selectedHorizon K C0 T : ℕ) : ℝ) / 4 *
        (Real.log 2 * (selectedPrimeBase X T : ℝ) ^ 2 /
          (16 * Real.log (selectedPrimeBase X T)))) ≤
        ∑ T ∈ outer, ∑ ell ∈ L T,
          (t K (ell * primeProduct T) : ℝ) := by
      dsimp [outer]
      exact Finset.sum_le_sum hfixed
    _ ≤ ∑ n ∈ Finset.Icc 1 X, (t K n : ℝ) := by
      exact sum_selected_largePrime_t_le_full_sum K X y P hprime hPupper
        outer L houter hLprime hLlarge hLX

end OpenProofs.Lib.P394Imported
end
