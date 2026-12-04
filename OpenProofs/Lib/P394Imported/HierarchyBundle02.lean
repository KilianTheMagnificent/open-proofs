import OpenProofs.Lib.P394Imported.HierarchyBundle01
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! MIT-licensed consecutive-product hierarchy; dependency-ordered source sections.
See the import provenance and license. -/

/- Source unit: MixedRatioInt.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/MixedRatioInt.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Signed rational-line obstruction for pair lattices

A geometry-of-numbers argument uses signed lattice vectors, so the natural-
coordinate obstruction F-006 is extended here to integer coordinates.  The
only change is a harmless factor two in the height bound.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Product of all absolute signed cross-differences for labels below `K`. -/
def intRatioDifferenceProduct (K : ℕ) (j l : ℤ) : ℕ :=
  ∏ ab ∈ nonzeroLabelPairs K,
    Int.natAbs ((ab.1 : ℤ) * l - (ab.2 : ℤ) * j)

/-- Local signed slope compatibility at every prime factor implies divisibility
of the total signed cross-difference product. -/
theorem squarefree_dvd_intRatioDifferenceProduct {q K : ℕ} {j l : ℤ}
    (hq : Squarefree q)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ q →
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Int.natAbs ((A : ℤ) * l - (B : ℤ) * j)) :
    q ∣ intRatioDifferenceProduct K j l := by
  rw [← Nat.prod_primeFactors_of_squarefree hq]
  apply Finset.prod_dvd_of_isRelPrime
  · simpa only [UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]
      using (UniqueFactorizationMonoid.pairwise_primeFactors_isRelPrime (a := q))
  · intro p hpq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    obtain ⟨A, hAK, B, hBK, hAB, hpdiv⟩ := hlocal p hp hpd
    apply hpdiv.trans
    unfold intRatioDifferenceProduct
    exact Finset.dvd_prod_of_mem (s := nonzeroLabelPairs K) (a := (A, B))
      (fun ab : ℕ × ℕ ↦
        Int.natAbs ((ab.1 : ℤ) * l - (ab.2 : ℤ) * j))
      (by
        simp only [nonzeroLabelPairs, Finset.mem_erase, ne_eq,
          Prod.mk.injEq, Finset.mem_product, Finset.mem_range]
        refine ⟨?_, hAK, hBK⟩
        rintro ⟨hA, hB⟩
        exact hAB.elim (fun ha ↦ ha hA) (fun hb ↦ hb hB))

/-- A signed cross-difference is at most `2*K*M` when both coordinates have
absolute value at most `M`. -/
theorem intRatioDifference_le {K M A B : ℕ} {j l : ℤ}
    (hj : j.natAbs ≤ M) (hl : l.natAbs ≤ M)
    (hAK : A < K) (hBK : B < K) :
    Int.natAbs ((A : ℤ) * l - (B : ℤ) * j) ≤ 2 * K * M := by
  calc
    Int.natAbs ((A : ℤ) * l - (B : ℤ) * j) ≤
        Int.natAbs ((A : ℤ) * l) + Int.natAbs ((B : ℤ) * j) :=
      Int.natAbs_sub_le _ _
    _ = A * l.natAbs + B * j.natAbs := by
      simp [Int.natAbs_mul]
    _ ≤ 2 * K * M := by nlinarith

/-- Signed height bound for the full product. -/
theorem intRatioDifferenceProduct_le {K M : ℕ} {j l : ℤ}
    (hK : 0 < K) (hM : 0 < M) (hj : j.natAbs ≤ M) (hl : l.natAbs ≤ M) :
    intRatioDifferenceProduct K j l ≤ (2 * K * M) ^ (K * K) := by
  unfold intRatioDifferenceProduct
  calc
    (∏ ab ∈ nonzeroLabelPairs K,
      Int.natAbs ((ab.1 : ℤ) * l - (ab.2 : ℤ) * j)) ≤
        (2 * K * M) ^ (nonzeroLabelPairs K).card := by
      apply Finset.prod_le_pow_card
      intro ab hab
      simp only [nonzeroLabelPairs, Finset.mem_erase, Finset.mem_product,
        Finset.mem_range] at hab
      exact intRatioDifference_le hj hl hab.2.1 hab.2.2
    _ ≤ (2 * K * M) ^ (K * K) := by
      apply Nat.pow_le_pow_right (by positivity)
      calc
        (nonzeroLabelPairs K).card ≤
            ((Finset.range K) ×ˢ (Finset.range K)).card :=
          Finset.card_erase_le
        _ = K * K := by simp

/-- Below the signed height threshold, every compatible lattice vector lies
on one of the finitely many exact rational lines. -/
theorem exists_exact_int_ratio_of_large_squarefree {q K M : ℕ} {j l : ℤ}
    (hq : Squarefree q) (hK : 0 < K) (hM : 0 < M)
    (hj : j.natAbs ≤ M) (hl : l.natAbs ≤ M)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ q →
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Int.natAbs ((A : ℤ) * l - (B : ℤ) * j))
    (hlarge : (2 * K * M) ^ (K * K) < q) :
    ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
      (A : ℤ) * l = (B : ℤ) * j := by
  by_contra h
  push Not at h
  have hprod_pos : 0 < intRatioDifferenceProduct K j l := by
    apply Finset.prod_pos
    intro ab hab
    simp only [nonzeroLabelPairs, Finset.mem_erase, Finset.mem_product,
      Finset.mem_range] at hab
    have habnz : ab.1 ≠ 0 ∨ ab.2 ≠ 0 := by
      by_contra hz
      push Not at hz
      apply hab.1
      ext <;> simp_all
    have hne : (ab.1 : ℤ) * l ≠ (ab.2 : ℤ) * j :=
      h ab.1 hab.2.1 ab.2 hab.2.2 habnz
    exact Int.natAbs_sub_pos_iff.mpr hne
  have hqdvd : q ∣ intRatioDifferenceProduct K j l :=
    squarefree_dvd_intRatioDifferenceProduct hq hlocal
  have hqle : q ≤ intRatioDifferenceProduct K j l :=
    Nat.le_of_dvd hprod_pos hqdvd
  have hprod_le := intRatioDifferenceProduct_le hK hM hj hl
  omega

end OpenProofs.Lib.P394Imported
end

/- Source unit: ProductRootHeight.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ProductRootHeight.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Product-root form of the signed non-rational height obstruction

If every remaining prime is at least a fixed `K²`-th power, their product
forces one factor of that root scale into the height for each prime.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- A signed compatible vector off all small rational lines forces the direct
height inequality `q ≤ (2 K M)^(K²)`. -/
theorem nonrational_int_modulus_le_height {q K : ℕ} {j l : ℤ}
    (hq : Squarefree q) (hK : 1 < K)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ q →
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Int.natAbs ((A : ℤ) * l - (B : ℤ) * j))
    (hnorat : ∀ A < K, ∀ B < K, (A ≠ 0 ∨ B ≠ 0) →
      (A : ℤ) * l ≠ (B : ℤ) * j) :
    q ≤ (2 * K * max j.natAbs l.natAbs) ^ (K * K) := by
  let M := max j.natAbs l.natAbs
  have hM : 0 < M := by
    by_contra hzero
    have hj0 : j = 0 := by
      apply Int.natAbs_eq_zero.mp
      exact Nat.eq_zero_of_not_pos (fun h ↦ hzero (lt_of_lt_of_le h (le_max_left _ _)))
    have hl0 : l = 0 := by
      apply Int.natAbs_eq_zero.mp
      exact Nat.eq_zero_of_not_pos (fun h ↦ hzero (lt_of_lt_of_le h (le_max_right _ _)))
    have hcontra := hnorat 1 hK 0 (by omega) (Or.inl (by omega))
    simp [hj0, hl0] at hcontra
  change q ≤ (2 * K * M) ^ (K * K)
  by_contra hnot
  have hlarge : (2 * K * M) ^ (K * K) < q := by omega
  obtain ⟨A, hAK, B, hBK, hAB, heq⟩ :=
    exists_exact_int_ratio_of_large_squarefree hq (by omega) hM
      (le_max_left _ _) (le_max_right _ _) hlocal hlarge
  exact hnorat A hAK B hBK hAB heq

/-- If each prime in `P` is at least `Z^(K²)`, a non-rational compatible
vector has height at least `Z^|P|/(2K)`, in denominator-free form. -/
theorem primeProduct_root_le_two_mul_height
    (P : Finset ℕ) {K Z : ℕ} {j l : ℤ}
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 < K)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hlocal : ∀ p ∈ P,
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Int.natAbs ((A : ℤ) * l - (B : ℤ) * j))
    (hnorat : ∀ A < K, ∀ B < K, (A ≠ 0 ∨ B ≠ 0) →
      (A : ℤ) * l ≠ (B : ℤ) * j) :
    Z ^ P.card ≤ 2 * K * max j.natAbs l.natAbs := by
  let q := primeProduct P
  have hsq : Squarefree q := squarefree_primeProduct P hprime
  have hqheight : q ≤
      (2 * K * max j.natAbs l.natAbs) ^ (K * K) := by
    apply nonrational_int_modulus_le_height hsq hK
    · intro p hp hpd
      have hpP : p ∈ P := by
        have hpdiv : p ∣ ∏ r ∈ P, r := by simpa [q, primeProduct] using hpd
        obtain ⟨r, hr, hpr⟩ :=
          (_root_.Prime.dvd_finsetProd_iff hp.prime (fun r : ℕ ↦ r)).mp hpdiv
        have heq : p = r :=
          (Nat.prime_dvd_prime_iff_eq hp (hprime r hr)).mp hpr
        exact heq ▸ hr
      exact hlocal p hpP
    · exact hnorat
  have hrootq : (Z ^ P.card) ^ (K * K) ≤ q := by
    calc
      (Z ^ P.card) ^ (K * K) = (Z ^ (K * K)) ^ P.card := by
        simp only [← pow_mul]
        rw [Nat.mul_comm P.card (K * K)]
      _ = ∏ _p ∈ P, Z ^ (K * K) := by simp
      _ ≤ ∏ p ∈ P, p := by
        apply Finset.prod_le_prod
        · intro p hp
          omega
        · exact hlarge
      _ = q := rfl
  have hpowers : (Z ^ P.card) ^ (K * K) ≤
      (2 * K * max j.natAbs l.natAbs) ^ (K * K) :=
    hrootq.trans hqheight
  exact (Nat.pow_le_pow_iff_left (by nlinarith [hK] : K * K ≠ 0)).mp hpowers

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairLatticeCompatibility.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairLatticeCompatibility.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Local slope compatibility of vectors in forced pair lattices

A vector in an actual pair/Möbius congruence lattice satisfies, at every
prime, one of the finitely many signed ratio congruences used by the
product-root obstruction.
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- Every vector of a forced pair lattice is locally compatible with a
nonzero pair of labels below `K` at each prime.  At an unforced prime we use
the actual root labels; at a forced prime both coordinates vanish, so the
fixed label pair `(1,0)` works. -/
theorem forced_pair_lattice_local_ratio
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hK : 1 < K)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (x : globalForcedPairLattice P F a b hFP) :
    ∀ p ∈ P,
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Int.natAbs ((A : ℤ) * (x : Fin 2 → ℤ) 1 -
          (B : ℤ) * (x : Fin 2 → ℤ) 0) := by
  intro p hpP
  have hxker : globalForcedPairEquationLinear P F a b hFP
      (x : Fin 2 → ℤ) = 0 := LinearMap.mem_ker.mp x.property
  let pp : {p // p ∈ P} := ⟨p, hpP⟩
  by_cases hpF : p ∈ F
  · let pf : {p // p ∈ F} := ⟨p, hpF⟩
    have hlz := congrArg (fun y : ForcedPairEquationSpace P F ↦ y.2 pf) hxker
    change ((x : Fin 2 → ℤ) 1 : ZMod p) = 0 at hlz
    have hlz' : ((x : Fin 2 → ℤ) 1 : ZMod p) = 0 := hlz
    have hldivInt : (p : ℤ) ∣ (x : Fin 2 → ℤ) 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hlz'
    have hldiv : p ∣ Int.natAbs ((x : Fin 2 → ℤ) 1) := by
      simpa using (Int.natAbs_dvd_natAbs.mpr hldivInt)
    refine ⟨1, hK, 0, by omega, Or.inl (by omega), ?_⟩
    simpa using hldiv
  · have hnotboth : ¬(a p = 0 ∧ b p = 0) := by
      intro hz
      exact hpF (hzeroF (Finset.mem_filter.mpr ⟨hpP, hz⟩))
    have heq := congrArg (fun y : ForcedPairEquationSpace P F ↦ y.1 pp) hxker
    change (if p ∈ F then ((x : Fin 2 → ℤ) 0 : ZMod p)
      else if a p = 0 then ((x : Fin 2 → ℤ) 0 : ZMod p)
      else if b p = 0 then ((x : Fin 2 → ℤ) 1 : ZMod p)
      else (a p : ZMod p) * ((x : Fin 2 → ℤ) 1 : ZMod p) -
        (b p : ZMod p) * ((x : Fin 2 → ℤ) 0 : ZMod p)) = 0 at heq
    rw [if_neg hpF] at heq
    have hcast :
        (((a p : ℕ) : ℤ) * (x : Fin 2 → ℤ) 1 -
          ((b p : ℕ) : ℤ) * (x : Fin 2 → ℤ) 0 : ZMod p) = 0 := by
      by_cases ha0 : a p = 0
      · have hb0 : b p ≠ 0 := fun hb0 ↦ hnotboth ⟨ha0, hb0⟩
        have hjz : ((x : Fin 2 → ℤ) 0 : ZMod p) = 0 := by
          simpa [ha0] using heq
        simp [ha0, hjz]
      · by_cases hb0 : b p = 0
        · have hlz : ((x : Fin 2 → ℤ) 1 : ZMod p) = 0 := by
            simpa [ha0, hb0] using heq
          simp [hb0, hlz]
        · simpa [ha0, hb0] using heq
    have hcast' :
        ((((a p : ℤ) * (x : Fin 2 → ℤ) 1 -
          (b p : ℤ) * (x : Fin 2 → ℤ) 0 : ℤ)) : ZMod p) = 0 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast
    have hdivInt : (p : ℤ) ∣
        ((a p : ℤ) * (x : Fin 2 → ℤ) 1 -
          (b p : ℤ) * (x : Fin 2 → ℤ) 0) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast'
    have hdiv : p ∣ Int.natAbs
        ((a p : ℤ) * (x : Fin 2 → ℤ) 1 -
          (b p : ℤ) * (x : Fin 2 → ℤ) 0) := by
      simpa using (Int.natAbs_dvd_natAbs.mpr hdivInt)
    refine ⟨a p, ha p hpP, b p, hb p hpP, ?_, hdiv⟩
    exact not_and_or.mp hnotboth

/-- Consequently, a forced-lattice vector which lies on none of the small
rational lines has one factor of the chosen root scale in its height for every
prime in `P`. -/
theorem forced_pair_lattice_nonrational_height
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K Z : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 < K)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (x : globalForcedPairLattice P F a b hFP)
    (hnorat : ∀ A < K, ∀ B < K, (A ≠ 0 ∨ B ≠ 0) →
      (A : ℤ) * (x : Fin 2 → ℤ) 1 ≠
        (B : ℤ) * (x : Fin 2 → ℤ) 0) :
    Z ^ P.card ≤ 2 * K * intSupHeight2 (x : Fin 2 → ℤ) := by
  simpa only [intSupHeight2] using
    (primeProduct_root_le_two_mul_height P hprime hK hlarge
      (forced_pair_lattice_local_ratio P F a b hFP hzeroF hK ha hb x)
      hnorat)

/-- Real reciprocal form of the preceding height bound, tailored to the
`40Y/L` boundary term in the lattice count. -/
theorem forty_boundary_le_of_nonrational_height
    {K Z r Y L : ℕ} (hK : 1 < K) (hZ : 1 ≤ Z) (hL : 0 < L)
    (hheight : Z ^ r ≤ 2 * K * L) :
    (40 : ℝ) * ((Y : ℝ) / (L : ℝ)) ≤
      80 * (K : ℝ) * (Y : ℝ) / ((Z ^ r : ℕ) : ℝ) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpow : 0 < Z ^ r := pow_pos (Nat.zero_lt_of_lt hZ) _
  have hpowr : (0 : ℝ) < (Z ^ r : ℕ) := by exact_mod_cast hpow
  have hheightR : ((Z ^ r : ℕ) : ℝ) ≤ 2 * (K : ℝ) * (L : ℝ) := by
    exact_mod_cast hheight
  have hY : (0 : ℝ) ≤ Y := by positivity
  rw [show (40 : ℝ) * ((Y : ℝ) / (L : ℝ)) =
      (40 * (Y : ℝ)) / (L : ℝ) by ring,
    show (80 : ℝ) * (K : ℝ) * (Y : ℝ) / ((Z ^ r : ℕ) : ℝ) =
      (80 * (K : ℝ) * (Y : ℝ)) / ((Z ^ r : ℕ) : ℝ) by ring]
  apply (div_le_div_iff₀ hLr hpowr).mpr
  nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: ForcedPairQuotientHeight.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ForcedPairQuotientHeight.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Factoring forced prime coordinates before the product-root argument
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- A prime of `P` outside `F` does not divide the product of the primes in
`F`. -/
theorem prime_not_dvd_primeProduct_of_not_mem
    {P F : Finset ℕ} {p : ℕ} (hFP : F ⊆ P)
    (hprime : ∀ r ∈ P, r.Prime) (hpP : p ∈ P) (hpF : p ∉ F) :
    ¬p ∣ primeProduct F := by
  intro hdiv
  unfold primeProduct at hdiv
  obtain ⟨r, hrF, hpr⟩ :=
    (_root_.Prime.dvd_finsetProd_iff (hprime p hpP).prime
      (fun r : ℕ ↦ r)).mp hdiv
  have heq : p = r :=
    (Nat.prime_dvd_prime_iff_eq (hprime p hpP) (hprime r (hFP hrF))).mp hpr
  exact hpF (heq ▸ hrF)

/-- Every forced prime divides both coordinates, so their squarefree product
can be factored simultaneously from a forced-lattice vector. -/
theorem forced_pair_lattice_coordinates_factor
    (P F : Finset ℕ) (a b : ℕ → ℕ)
    (hFP : F ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (x : globalForcedPairLattice P F a b hFP) :
    ∃ j l : ℤ,
      (x : Fin 2 → ℤ) 0 = (primeProduct F : ℤ) * j ∧
      (x : Fin 2 → ℤ) 1 = (primeProduct F : ℤ) * l := by
  have hxker : globalForcedPairEquationLinear P F a b hFP
      (x : Fin 2 → ℤ) = 0 := LinearMap.mem_ker.mp x.property
  have hcoord : ∀ i : Fin 2, primeProduct F ∣
      Int.natAbs ((x : Fin 2 → ℤ) i) := by
    intro i
    apply (primeProduct_dvd_iff_all_dvd F
      (fun p hpF ↦ hprime p (hFP hpF)) _).mpr
    intro p hpF
    let pp : {p // p ∈ P} := ⟨p, hFP hpF⟩
    let pf : {p // p ∈ F} := ⟨p, hpF⟩
    have hz : ((x : Fin 2 → ℤ) i : ZMod p) = 0 := by
      fin_cases i
      · have hfirst :=
          congrArg (fun y : ForcedPairEquationSpace P F ↦ y.1 pp) hxker
        change (if p ∈ F then ((x : Fin 2 → ℤ) 0 : ZMod p)
          else if a p = 0 then ((x : Fin 2 → ℤ) 0 : ZMod p)
          else if b p = 0 then ((x : Fin 2 → ℤ) 1 : ZMod p)
          else (a p : ZMod p) * ((x : Fin 2 → ℤ) 1 : ZMod p) -
            (b p : ZMod p) * ((x : Fin 2 → ℤ) 0 : ZMod p)) = 0 at hfirst
        simpa [hpF] using hfirst
      · have hsecond :=
          congrArg (fun y : ForcedPairEquationSpace P F ↦ y.2 pf) hxker
        change ((x : Fin 2 → ℤ) 1 : ZMod p) = 0 at hsecond
        exact hsecond
    have hdivInt : (p : ℤ) ∣ (x : Fin 2 → ℤ) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    simpa using (Int.natAbs_dvd_natAbs.mpr hdivInt)
  have hprod0Int : (primeProduct F : ℤ) ∣ (x : Fin 2 → ℤ) 0 := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using hcoord 0
  have hprod1Int : (primeProduct F : ℤ) ∣ (x : Fin 2 → ℤ) 1 := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using hcoord 1
  obtain ⟨j, hj⟩ := hprod0Int
  obtain ⟨l, hl⟩ := hprod1Int
  exact ⟨j, l, hj, hl⟩

/-- After dividing the forced product from both coordinates, all unforced
primes still satisfy one of the small-label ratio congruences. -/
theorem forced_pair_quotient_local_ratio
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 < K)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (x : globalForcedPairLattice P F a b hFP)
    (j l : ℤ)
    (hj : (x : Fin 2 → ℤ) 0 = (primeProduct F : ℤ) * j)
    (hl : (x : Fin 2 → ℤ) 1 = (primeProduct F : ℤ) * l) :
    ∀ p ∈ P \ F,
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Int.natAbs ((A : ℤ) * l - (B : ℤ) * j) := by
  intro p hpComp
  have hpP := (Finset.mem_sdiff.mp hpComp).1
  have hpF := (Finset.mem_sdiff.mp hpComp).2
  obtain ⟨A, hAK, B, hBK, hAB, hdiv⟩ :=
    forced_pair_lattice_local_ratio P F a b hFP hzeroF hK ha hb x p hpP
  refine ⟨A, hAK, B, hBK, hAB, ?_⟩
  have hfactor :
      Int.natAbs ((A : ℤ) * (x : Fin 2 → ℤ) 1 -
        (B : ℤ) * (x : Fin 2 → ℤ) 0) =
      primeProduct F * Int.natAbs ((A : ℤ) * l - (B : ℤ) * j) := by
    rw [hj, hl]
    rw [show (A : ℤ) * ((primeProduct F : ℤ) * l) -
        (B : ℤ) * ((primeProduct F : ℤ) * j) =
        (primeProduct F : ℤ) * ((A : ℤ) * l - (B : ℤ) * j) by ring,
      Int.natAbs_mul, Int.natAbs_natCast]
  rw [hfactor] at hdiv
  rcases (hprime p hpP).dvd_mul.mp hdiv with hpE | hpRatio
  · exact False.elim
      (prime_not_dvd_primeProduct_of_not_mem hFP hprime hpP hpF hpE)
  · exact hpRatio

/-- Strong product-root bound after extracting all forced coordinate factors.
This is the form whose reciprocal has the three-state Euler weights. -/
theorem forced_pair_lattice_quotient_nonrational_height
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K Z : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 < K)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (x : globalForcedPairLattice P F a b hFP)
    (hnorat : ∀ A < K, ∀ B < K, (A ≠ 0 ∨ B ≠ 0) →
      (A : ℤ) * (x : Fin 2 → ℤ) 1 ≠
        (B : ℤ) * (x : Fin 2 → ℤ) 0) :
    primeProduct F * Z ^ (P \ F).card ≤
      2 * K * intSupHeight2 (x : Fin 2 → ℤ) := by
  obtain ⟨j, l, hj, hl⟩ :=
    forced_pair_lattice_coordinates_factor P F a b hFP hprime x
  have hprodF : 0 < primeProduct F := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p (hFP hp)).pos
  have hnorat' : ∀ A < K, ∀ B < K, (A ≠ 0 ∨ B ≠ 0) →
      (A : ℤ) * l ≠ (B : ℤ) * j := by
    intro A hAK B hBK hAB heq
    apply hnorat A hAK B hBK hAB
    rw [hj, hl]
    calc
      (A : ℤ) * ((primeProduct F : ℤ) * l) =
          (primeProduct F : ℤ) * ((A : ℤ) * l) := by ring
      _ = (primeProduct F : ℤ) * ((B : ℤ) * j) := by rw [heq]
      _ = (B : ℤ) * ((primeProduct F : ℤ) * j) := by ring
  have hroot : Z ^ (P \ F).card ≤
      2 * K * max j.natAbs l.natAbs := by
    apply primeProduct_root_le_two_mul_height (P \ F)
      (fun p hp ↦ hprime p (Finset.mem_sdiff.mp hp).1) hK
      (fun p hp ↦ hlarge p (Finset.mem_sdiff.mp hp).1)
      (forced_pair_quotient_local_ratio P F a b hFP hzeroF hprime hK
        ha hb x j l hj hl)
      hnorat'
  have hjabs : ((x : Fin 2 → ℤ) 0).natAbs =
      primeProduct F * j.natAbs := by
    rw [hj, Int.natAbs_mul, Int.natAbs_natCast]
  have hlabs : ((x : Fin 2 → ℤ) 1).natAbs =
      primeProduct F * l.natAbs := by
    rw [hl, Int.natAbs_mul, Int.natAbs_natCast]
  have hheight : intSupHeight2 (x : Fin 2 → ℤ) =
      primeProduct F * max j.natAbs l.natAbs := by
    simp only [intSupHeight2, hjabs, hlabs]
    rw [mul_max]
  rw [hheight]
  nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: ThreeStateEuler.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ThreeStateEuler.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Three-state Euler algebra for non-rational pair-lattice boundaries
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

variable {α : Type*}

/-- Sum over an ordered three-way partition of a finite set. -/
noncomputable def threeStateSubsetSum [DecidableEq α] (P : Finset α)
    (x y z : α → ℝ) : ℝ :=
  ∑ A ∈ P.powerset,
    (∏ p ∈ A, x p) *
      ∑ B ∈ (P \ A).powerset,
        (∏ p ∈ B, y p) * ∏ p ∈ (P \ A) \ B, z p

/-- Exact factorization of the three-state subset sum. -/
theorem threeStateSubsetSum_eq_prod [DecidableEq α]
    (P : Finset α) (x y z : α → ℝ) :
    threeStateSubsetSum P x y z =
      ∏ p ∈ P, (x p + y p + z p) := by
  unfold threeStateSubsetSum
  have hinner : ∀ A ∈ P.powerset,
      (∑ B ∈ (P \ A).powerset,
        (∏ p ∈ B, y p) * ∏ p ∈ (P \ A) \ B, z p) =
      ∏ p ∈ P \ A, (y p + z p) := by
    intro A hA
    exact (Finset.prod_add y z (P \ A)).symm
  calc
    (∑ A ∈ P.powerset,
      (∏ p ∈ A, x p) *
        ∑ B ∈ (P \ A).powerset,
          (∏ p ∈ B, y p) * ∏ p ∈ (P \ A) \ B, z p) =
        ∑ A ∈ P.powerset,
          (∏ p ∈ A, x p) * ∏ p ∈ P \ A, (y p + z p) := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [hinner A hA]
    _ = ∏ p ∈ P, (x p + (y p + z p)) := by
      rw [Finset.prod_add]
    _ = ∏ p ∈ P, (x p + y p + z p) := by
      apply Finset.prod_congr rfl
      intro p hp
      ring

/-- Euler product produced by the both-zero, Möbius-forced-zero, and remaining
states in the non-rational boundary sum. -/
noncomputable def nonRationalBoundaryEuler (P : Finset ℕ) (c z : ℕ) : ℝ :=
  ∏ p ∈ P,
    (1 / (p : ℝ) + (c : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) +
      (c : ℝ) / ((z : ℝ) * (p - 1 : ℕ)))

/-- The three-state sum is exactly the non-rational boundary Euler product. -/
theorem threeState_nonRationalBoundary_eq (P : Finset ℕ) (c z : ℕ) :
    threeStateSubsetSum P
      (fun p ↦ 1 / (p : ℝ))
      (fun p ↦ (c : ℝ) / ((p : ℝ) * (p - 1 : ℕ)))
      (fun p ↦ (c : ℝ) / ((z : ℝ) * (p - 1 : ℕ))) =
    nonRationalBoundaryEuler P c z := by
  rw [threeStateSubsetSum_eq_prod]
  rfl

/-- If `1≤z≤p` at every prime, the non-rational boundary product is at most
`1/q` times the uniform correction `(1+4c/z)^|P|`. -/
theorem nonRationalBoundaryEuler_le (P : Finset ℕ) (c z : ℕ)
    (hz : 1 ≤ z) (hprime : ∀ p ∈ P, p.Prime)
    (hzp : ∀ p ∈ P, z ≤ p) :
    nonRationalBoundaryEuler P c z ≤
      (1 / (primeProduct P : ℝ)) *
        ∏ _p ∈ P, (1 + 4 * (c : ℝ) / (z : ℝ)) := by
  have hzR : (0 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hz)
  unfold nonRationalBoundaryEuler
  calc
    (∏ p ∈ P,
      (1 / (p : ℝ) + (c : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) +
        (c : ℝ) / ((z : ℝ) * (p - 1 : ℕ)))) ≤
        ∏ p ∈ P, ((1 / (p : ℝ)) *
          (1 + 4 * (c : ℝ) / (z : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        have hp2 : 2 ≤ p := (hprime p hp).two_le
        have hpR : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        have hp1R : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
        have hzpR : (z : ℝ) ≤ p := by exact_mod_cast hzp p hp
        rw [Nat.cast_sub (hprime p hp).one_le]
        norm_num only [Nat.cast_one]
        have hpminuspos : (0 : ℝ) < (p : ℝ) - 1 := by
          have hpone : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
          linarith
        have hsum : (z : ℝ) + (p : ℝ) ≤ 4 * ((p : ℝ) - 1) := by
          have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          nlinarith
        have hfrac :
            ((z : ℝ) + (p : ℝ)) /
                ((z : ℝ) * ((p : ℝ) - 1)) ≤ 4 / (z : ℝ) := by
          apply (div_le_iff₀ (mul_pos hzR hpminuspos)).mpr
          calc
            (z : ℝ) + (p : ℝ) ≤ 4 * ((p : ℝ) - 1) := hsum
            _ = (4 / (z : ℝ)) * ((z : ℝ) * ((p : ℝ) - 1)) := by
              field_simp
        have hcR : (0 : ℝ) ≤ c := by positivity
        calc
          1 / (p : ℝ) + (c : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) +
              (c : ℝ) / ((z : ℝ) * ((p : ℝ) - 1)) =
            (1 / (p : ℝ)) *
              (1 + (c : ℝ) * (((z : ℝ) + (p : ℝ)) /
                ((z : ℝ) * ((p : ℝ) - 1)))) := by
                  field_simp
                  ring
          _ ≤ (1 / (p : ℝ)) * (1 + (c : ℝ) * (4 / (z : ℝ))) := by
            gcongr
          _ = (1 / (p : ℝ)) * (1 + 4 * (c : ℝ) / (z : ℝ)) := by ring
    _ = (1 / (primeProduct P : ℝ)) *
        ∏ _p ∈ P, (1 + 4 * (c : ℝ) / (z : ℝ)) := by
      rw [Finset.prod_mul_distrib]
      unfold primeProduct
      push_cast
      rw [Finset.prod_div_distrib]
      simp

end OpenProofs.Lib.P394Imported
end

/- Source unit: CornerEuler.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/CornerEuler.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Euler bounds for the quadratic corner and constant lattice errors
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Euler product arising from the `D/L²` corner term after the three-state
sum. -/
noncomputable def nonRationalCornerEuler (P : Finset ℕ) (c z : ℕ) : ℝ :=
  ∏ p ∈ P,
    (1 + (c : ℝ) / ((p - 1 : ℕ) : ℝ) +
      (c : ℝ) * (p : ℝ) /
        (((z * z : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))

/-- Euler product arising from the `+1` term in every lattice discrepancy. -/
noncomputable def pairStateConstantEuler (P : Finset ℕ) (c : ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 2 * (c : ℝ) / ((p - 1 : ℕ) : ℝ))

/-- If `z²≤p`, the corner product is bounded by the uniform correction
`(1+4c/z²)^|P|`. -/
theorem nonRationalCornerEuler_le (P : Finset ℕ) (c z : ℕ)
    (hz : 1 ≤ z) (hprime : ∀ p ∈ P, p.Prime)
    (hzp : ∀ p ∈ P, z * z ≤ p) :
    nonRationalCornerEuler P c z ≤
      ∏ _p ∈ P, (1 + 4 * (c : ℝ) / ((z * z : ℕ) : ℝ)) := by
  have hzz : (0 : ℝ) < (z * z : ℕ) := by positivity
  unfold nonRationalCornerEuler
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hp1nat : 0 < p - 1 := by omega
    have hp1 : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast hp1nat
    have hzpR : ((z * z : ℕ) : ℝ) ≤ p := by exact_mod_cast hzp p hp
    have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hprime p hp).one_le]
      norm_num only [Nat.cast_one]
      have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      nlinarith
    have hfirst : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
        2 / ((z * z : ℕ) : ℝ) := by
      apply (div_le_div_iff₀ hp1 hzz).mpr
      nlinarith
    have hsecond : (p : ℝ) /
          (((z * z : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤
        2 / ((z * z : ℕ) : ℝ) := by
      apply (div_le_iff₀ (mul_pos hzz hp1)).mpr
      calc
        (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := hp_le
        _ = (2 / ((z * z : ℕ) : ℝ)) *
              (((z * z : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          field_simp
    have hc : (0 : ℝ) ≤ c := by positivity
    calc
      1 + (c : ℝ) / ((p - 1 : ℕ) : ℝ) +
          (c : ℝ) * (p : ℝ) /
            (((z * z : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) =
        1 + (c : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) +
          (c : ℝ) * ((p : ℝ) /
            (((z * z : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ))) := by ring
      _ ≤ 1 + (c : ℝ) * (2 / ((z * z : ℕ) : ℝ)) +
          (c : ℝ) * (2 / ((z * z : ℕ) : ℝ)) := by gcongr
      _ = 1 + 4 * (c : ℝ) / ((z * z : ℕ) : ℝ) := by ring

/-- Under the same prime-size condition, the constant-error product obeys the
same correction bound. -/
theorem pairStateConstantEuler_le (P : Finset ℕ) (c z : ℕ)
    (hz : 1 ≤ z) (hprime : ∀ p ∈ P, p.Prime)
    (hzp : ∀ p ∈ P, z * z ≤ p) :
    pairStateConstantEuler P c ≤
      ∏ _p ∈ P, (1 + 4 * (c : ℝ) / ((z * z : ℕ) : ℝ)) := by
  have hzz : (0 : ℝ) < (z * z : ℕ) := by positivity
  unfold pairStateConstantEuler
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    have hp1 : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hzpR : ((z * z : ℕ) : ℝ) ≤ p := by exact_mod_cast hzp p hp
    have hrecip : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
        2 / ((z * z : ℕ) : ℝ) := by
      apply (div_le_div_iff₀ hp1 hzz).mpr
      have hpcast : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hprime p hp).one_le]
        norm_num only [Nat.cast_one]
        have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        nlinarith
      nlinarith
    have hc : (0 : ℝ) ≤ c := by positivity
    calc
      1 + 2 * (c : ℝ) / ((p - 1 : ℕ) : ℝ) =
          1 + 2 * (c : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 1 + 2 * (c : ℝ) * (2 / ((z * z : ℕ) : ℝ)) := by gcongr
      _ = 1 + 4 * (c : ℝ) / ((z * z : ℕ) : ℝ) := by ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairLabelEuler.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairLabelEuler.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Euler sums over global pairs of root labels
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- All ordered pairs of root labels below `K`. -/
def allLabelPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range K ×ˢ Finset.range K

/-- All global choices of one ordered label pair at every prime in `P`. -/
def globalLabelPairs (P : Finset ℕ) (K : ℕ) :
    Finset (∀ _p : ↥P, ℕ × ℕ) :=
  Fintype.piFinset (fun _p : ↥P ↦ allLabelPairs K)

@[simp] theorem card_allLabelPairs (K : ℕ) :
    (allLabelPairs K).card = K * K := by
  simp [allLabelPairs]

/-- The all-zero pair belongs to the label square when `K>0`. -/
theorem zero_mem_allLabelPairs {K : ℕ} (hK : 0 < K) :
    (0, 0) ∈ allLabelPairs K := by
  simp [allLabelPairs, hK]

/-- Removing the zero pair leaves exactly `K²-1` label pairs. -/
theorem card_allLabelPairs_erase_zero {K : ℕ} (hK : 0 < K) :
    ((allLabelPairs K).erase (0, 0)).card = K * K - 1 := by
  rw [Finset.card_erase_of_mem (zero_mem_allLabelPairs hK),
    card_allLabelPairs]

/-- Sum a function which takes one value at the zero pair and another value
at every other pair. -/
theorem sum_allLabelPairs_zero_other {R : Type*} [AddCommMonoid R]
    {K : ℕ} (hK : 0 < K) (x y : R) :
    (∑ ab ∈ allLabelPairs K, if ab = (0, 0) then x else y) =
      x + (K * K - 1 : ℕ) • y := by
  let f : ℕ × ℕ → R := fun ab ↦ if ab = (0, 0) then x else y
  have hsplit := Finset.sum_erase_add (allLabelPairs K) f
    (zero_mem_allLabelPairs hK)
  have hzero : f (0, 0) = x := by simp [f]
  have hrest : (∑ ab ∈ (allLabelPairs K).erase (0, 0), f ab) =
      ((allLabelPairs K).erase (0, 0)).card • y := by
    apply Finset.sum_eq_card_nsmul
    intro ab hab
    have habne : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
    simp [f, habne]
  rw [hzero, hrest, card_allLabelPairs_erase_zero hK] at hsplit
  change (∑ ab ∈ allLabelPairs K, f ab) = _
  rw [← hsplit]
  abel

/-- The normalized local area sum obtained by ignoring the removed origins in
an exact pair event. -/
noncomputable def pairAreaLocalFactor (p K : ℕ) (ab : ℕ × ℕ) : ℝ :=
  if ab = (0, 0) then ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2
  else 1 / (p : ℝ)

/-- The normalized local non-rational boundary factor after extracting the
both-zero prime product. -/
noncomputable def pairNonrationalLocalFactor (p K Z : ℕ)
    (ab : ℕ × ℕ) : ℝ :=
  if ab = (0, 0) then 1 / (p : ℝ)
  else 1 / ((Z : ℝ) * ((p - 1 : ℕ) : ℝ))

/-- The normalized local factor for an additive constant error. -/
noncomputable def pairConstantLocalFactor (p K : ℕ)
    (ab : ℕ × ℕ) : ℝ :=
  if ab = (0, 0) then 1
  else 1 / ((p - 1 : ℕ) : ℝ)

/-- Closed form of the local area-label sum. -/
theorem sum_pairAreaLocalFactor {p K : ℕ} (hK : 0 < K) :
    (∑ ab ∈ allLabelPairs K, pairAreaLocalFactor p K ab) =
      ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 +
        ((K * K - 1 : ℕ) : ℝ) / (p : ℝ) := by
  unfold pairAreaLocalFactor
  rw [sum_allLabelPairs_zero_other hK
    (((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) (1 / (p : ℝ))]
  push_cast
  ring

/-- Closed form of the local non-rational-boundary label sum. -/
theorem sum_pairNonrationalLocalFactor {p K Z : ℕ} (hK : 0 < K) :
    (∑ ab ∈ allLabelPairs K, pairNonrationalLocalFactor p K Z ab) =
      1 / (p : ℝ) +
        ((K * K - 1 : ℕ) : ℝ) /
          ((Z : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
  unfold pairNonrationalLocalFactor
  rw [sum_allLabelPairs_zero_other hK
    (1 / (p : ℝ)) (1 / ((Z : ℝ) * ((p - 1 : ℕ) : ℝ)))]
  push_cast
  ring

/-- Closed form of the local constant-error label sum. -/
theorem sum_pairConstantLocalFactor {p K : ℕ} (hK : 0 < K) :
    (∑ ab ∈ allLabelPairs K, pairConstantLocalFactor p K ab) =
      1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  unfold pairConstantLocalFactor
  rw [sum_allLabelPairs_zero_other hK
    (1 : ℝ) (1 / ((p - 1 : ℕ) : ℝ))]
  push_cast
  ring

/-- Global independent label sums factor coordinatewise. -/
theorem sum_globalLabelPairs_prod
    (P : Finset ℕ) (K : ℕ) (g : ↥P → (ℕ × ℕ) → ℝ) :
    (∑ f ∈ globalLabelPairs P K, ∏ p : ↥P, g p (f p)) =
      ∏ p : ↥P, ∑ ab ∈ allLabelPairs K, g p ab := by
  exact Finset.sum_prod_piFinset (allLabelPairs K) g

/-- The full normalized non-rational label sum is exactly its two-state
Euler product (and hence is bounded by F-036's larger three-state product). -/
theorem global_nonrational_label_sum_eq
    (P : Finset ℕ) (K Z : ℕ) (hK : 0 < K) :
    (∑ f ∈ globalLabelPairs P K,
      ∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) =
      ∏ p ∈ P, (1 / (p : ℝ) +
        ((K * K - 1 : ℕ) : ℝ) /
          ((Z : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
  rw [sum_globalLabelPairs_prod]
  simp_rw [sum_pairNonrationalLocalFactor hK]
  rw [← Finset.attach_eq_univ]
  simpa using Finset.prod_attach P (fun p ↦
    1 / (p : ℝ) + ((K * K - 1 : ℕ) : ℝ) /
      ((Z : ℝ) * ((p - 1 : ℕ) : ℝ)))

/-- F-036 therefore bounds the two-state non-rational label sum with the
decisive reciprocal prime product. -/
theorem global_nonrational_label_sum_le
    (P : Finset ℕ) (K Z : ℕ) (hK : 0 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime) (hZp : ∀ p ∈ P, Z ≤ p) :
    (∑ f ∈ globalLabelPairs P K,
      ∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) ≤
      (1 / (primeProduct P : ℝ)) *
        ∏ _p ∈ P,
          (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ)) := by
  rw [global_nonrational_label_sum_eq P K Z hK]
  calc
    (∏ p ∈ P, (1 / (p : ℝ) +
        ((K * K - 1 : ℕ) : ℝ) /
          ((Z : ℝ) * ((p - 1 : ℕ) : ℝ)))) ≤
      nonRationalBoundaryEuler P (K * K - 1) Z := by
        unfold nonRationalBoundaryEuler
        apply Finset.prod_le_prod
        · intro p hp
          positivity
        · intro p hp
          have hp2 : 2 ≤ p := (hprime p hp).two_le
          have hpR : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
          have hp1R : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
          have hc : (0 : ℝ) ≤ (K * K - 1 : ℕ) := by positivity
          have hmid : 0 ≤ ((K * K - 1 : ℕ) : ℝ) /
              ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by positivity
          linarith
    _ ≤ (1 / (primeProduct P : ℝ)) *
        ∏ _p ∈ P,
          (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ)) :=
      nonRationalBoundaryEuler_le P (K * K - 1) Z hZ hprime hZp

/-- The full normalized constant-error label sum has its elementary Euler
product. -/
theorem global_constant_label_sum_eq
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K) :
    (∑ f ∈ globalLabelPairs P K,
      ∏ p : ↥P, pairConstantLocalFactor p.val K (f p)) =
      ∏ p ∈ P,
        (1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  rw [sum_globalLabelPairs_prod]
  simp_rw [sum_pairConstantLocalFactor hK]
  exact Finset.prod_attach P (fun p ↦
    1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ))

/-- The constant-error sum is bounded by F-037's uniform correction. -/
theorem global_constant_label_sum_le
    (P : Finset ℕ) (K Z : ℕ) (hK : 0 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime) (hZp : ∀ p ∈ P, Z * Z ≤ p) :
    (∑ f ∈ globalLabelPairs P K,
      ∏ p : ↥P, pairConstantLocalFactor p.val K (f p)) ≤
      ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
  rw [global_constant_label_sum_eq P K hK]
  calc
    (∏ p ∈ P,
      (1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤
        pairStateConstantEuler P (K * K - 1) := by
      unfold pairStateConstantEuler
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        have hp2 : 2 ≤ p := (hprime p hp).two_le
        have hp1 : (0 : ℝ) < (p - 1 : ℕ) := by
          exact_mod_cast (show 0 < p - 1 by omega)
        have hc : (0 : ℝ) ≤ (K * K - 1 : ℕ) := by positivity
        have hfrac : 0 ≤ ((K * K - 1 : ℕ) : ℝ) /
            ((p - 1 : ℕ) : ℝ) := by positivity
        calc
          1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤
              1 + 2 * (((K * K - 1 : ℕ) : ℝ) /
                ((p - 1 : ℕ) : ℝ)) := by linarith
          _ = 1 + 2 * ((K * K - 1 : ℕ) : ℝ) /
                ((p - 1 : ℕ) : ℝ) := by ring
    _ ≤ ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) :=
      pairStateConstantEuler_le P (K * K - 1) Z hZ hprime hZp

/-- The full normalized area-label sum factors coordinatewise. -/
theorem global_area_label_sum_eq
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K) :
    (∑ f ∈ globalLabelPairs P K,
      ∏ p : ↥P, pairAreaLocalFactor p.val K (f p)) =
      ∏ p ∈ P,
        (((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 +
          ((K * K - 1 : ℕ) : ℝ) / (p : ℝ)) := by
  rw [sum_globalLabelPairs_prod]
  simp_rw [sum_pairAreaLocalFactor hK]
  exact Finset.prod_attach P (fun p ↦
    ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 +
      ((K * K - 1 : ℕ) : ℝ) / (p : ℝ))

/-- After division by the local unit count, the area factor is the desired
`K²/p²` main term times a small explicit correction. -/
theorem normalized_sum_pairAreaLocalFactor {p K : ℕ}
    (hK : 0 < K) (hp : p.Prime) :
    (∑ ab ∈ allLabelPairs K, pairAreaLocalFactor p K ab) /
        ((p - 1 : ℕ) : ℝ) =
      ((K * K : ℕ) : ℝ) / (p : ℝ) ^ 2 *
        (1 + ((K * K - 1 : ℕ) : ℝ) /
          (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
  rw [sum_pairAreaLocalFactor hK]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hp1R : (0 : ℝ) < (p - 1 : ℕ) := by
    exact_mod_cast (show 0 < p - 1 by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpminus : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hKKn : 1 ≤ K * K := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.ne_of_gt hK) (Nat.ne_of_gt hK))
  have hKK : (0 : ℝ) < (K * K : ℕ) := by positivity
  rw [Nat.cast_sub hp1, Nat.cast_sub hKKn]
  norm_num only [Nat.cast_one]
  field_simp [ne_of_gt hpR, ne_of_gt hp1R, ne_of_gt hKK, hpminus]
  <;> ring

/-- Normalizing the global area sum by the CRT unit universe yields the square
of the first-moment density times the product of the local corrections. -/
theorem normalized_global_area_label_sum_eq
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) :
    (∑ f ∈ globalLabelPairs P K,
      ∏ p : ↥P, pairAreaLocalFactor p.val K (f p)) /
        (primeUnitCount P : ℝ) =
      (((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
        ∏ p ∈ P,
          (1 + ((K * K - 1 : ℕ) : ℝ) /
            (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
  rw [global_area_label_sum_eq P K hK]
  unfold primeUnitCount primeProduct
  push_cast
  rw [← Finset.prod_div_distrib]
  calc
    (∏ p ∈ P,
      ((((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 +
        ((K * K - 1 : ℕ) : ℝ) / (p : ℝ)) /
          ((p - 1 : ℕ) : ℝ))) =
      ∏ p ∈ P,
        (((K * K : ℕ) : ℝ) / (p : ℝ) ^ 2 *
          (1 + ((K * K - 1 : ℕ) : ℝ) /
            (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) := by
      apply Finset.prod_congr rfl
      intro p hp
      simpa only [sum_pairAreaLocalFactor hK] using
        (normalized_sum_pairAreaLocalFactor hK (hprime p hp))
    _ = ((K : ℝ) * (K : ℝ)) ^ P.card /
          (∏ p ∈ P, (p : ℝ)) ^ 2 *
        ∏ p ∈ P,
          (1 + ((K * K - 1 : ℕ) : ℝ) /
            (((K : ℝ) * (K : ℝ)) * ((p - 1 : ℕ) : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_const, Finset.prod_pow]
      push_cast
      rfl

end OpenProofs.Lib.P394Imported
end

/- Source unit: RationalLineLabels.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RationalLineLabels.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Counting label pairs on one exact rational line
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Nonzero label pairs lying on the exact line of slope `(s,t)`. -/
def compatibleRatioLabels (K s t : ℕ) : Finset (ℕ × ℕ) :=
  (nonzeroLabelPairs K).filter (fun ab ↦ ab.1 * t = ab.2 * s)

/-- For a nonzero slope vector below `K`, at most `K-1` label pairs lie on its
exact rational line. -/
theorem card_compatibleRatioLabels_le {K s t : ℕ} (hK : 0 < K)
    (hst : s ≠ 0 ∨ t ≠ 0) :
    (compatibleRatioLabels K s t).card ≤ K - 1 := by
  classical
  by_cases hs : s = 0
  · have ht : t ≠ 0 := hst.resolve_left (fun hsne ↦ hsne hs)
    let target := Icc 1 (K - 1)
    have hmap : Set.MapsTo (fun ab : ℕ × ℕ ↦ ab.2)
        (↑(compatibleRatioLabels K s t)) (↑target) := by
      intro ab habmem
      have hmem := Finset.mem_filter.mp habmem
      have hab := hmem.1
      have heq := hmem.2
      simp only [nonzeroLabelPairs, Finset.mem_erase, ne_eq,
        Finset.mem_product, Finset.mem_range] at hab
      have ha0 : ab.1 = 0 := by
        subst s
        simp only [mul_zero] at heq
        exact (Nat.mul_eq_zero.mp heq).resolve_right ht
      have hb0 : ab.2 ≠ 0 := by
        intro hb0
        apply hab.1
        ext <;> simp_all
      have hbK : ab.2 < K := hab.2.2
      apply Finset.mem_Icc.mpr
      change 1 ≤ ab.2 ∧ ab.2 ≤ K - 1
      exact ⟨Nat.one_le_iff_ne_zero.mpr hb0, Nat.le_pred_of_lt hbK⟩
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ ab.2)
        (↑(compatibleRatioLabels K s t)) := by
      intro a ha b hb heq
      have harel := (Finset.mem_filter.mp ha).2
      have hbrel := (Finset.mem_filter.mp hb).2
      subst s
      simp only [mul_zero] at harel hbrel
      have ha0 : a.1 = 0 := (Nat.mul_eq_zero.mp harel).resolve_right ht
      have hb0 : b.1 = 0 := (Nat.mul_eq_zero.mp hbrel).resolve_right ht
      apply Prod.ext
      · rw [ha0, hb0]
      · exact heq
    calc
      (compatibleRatioLabels K s t).card ≤ target.card :=
        Finset.card_le_card_of_injOn _ hmap hinj
      _ = K - 1 := by simp [target, Nat.card_Icc]
  · let target := Icc 1 (K - 1)
    have hmap : Set.MapsTo (fun ab : ℕ × ℕ ↦ ab.1)
        (↑(compatibleRatioLabels K s t)) (↑target) := by
      intro ab habmem
      have hmem := Finset.mem_filter.mp habmem
      have hab := hmem.1
      have heq := hmem.2
      simp only [nonzeroLabelPairs, Finset.mem_erase, ne_eq,
        Finset.mem_product, Finset.mem_range] at hab
      have ha0 : ab.1 ≠ 0 := by
        intro ha0
        have hb0 : ab.2 = 0 := by
          rw [ha0, zero_mul] at heq
          exact (Nat.mul_eq_zero.mp heq.symm).resolve_right hs
        apply hab.1
        ext <;> simp_all
      have haK : ab.1 < K := hab.2.1
      apply Finset.mem_Icc.mpr
      change 1 ≤ ab.1 ∧ ab.1 ≤ K - 1
      exact ⟨Nat.one_le_iff_ne_zero.mpr ha0, Nat.le_pred_of_lt haK⟩
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ ab.1)
        (↑(compatibleRatioLabels K s t)) := by
      intro a ha b hb heq
      have harel := (Finset.mem_filter.mp ha).2
      have hbrel := (Finset.mem_filter.mp hb).2
      have hfirst : a.1 = b.1 := heq
      apply Prod.ext
      · exact hfirst
      · have hsecond : a.2 * s = b.2 * s := by
          rw [← harel, ← hbrel, hfirst]
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs) hsecond
    calc
      (compatibleRatioLabels K s t).card ≤ target.card :=
        Finset.card_le_card_of_injOn _ hmap hinj
      _ = K - 1 := by simp [target, Nat.card_Icc]

/-- If `p>K²`, congruence to a small-label slope is already exact over the
integers. -/
theorem compatible_label_mod_prime_iff_exact {p K s t A B : ℕ}
    (hK : 0 < K) (hs : s < K) (ht : t < K)
    (hA : A < K) (hB : B < K) (hp : K * K < p) :
    p ∣ Nat.dist (A * t) (B * s) ↔ A * t = B * s := by
  constructor
  · intro hdiv
    have hdist : Nat.dist (A * t) (B * s) < p := by
      have hAt : A * t < K * K := by
        by_cases ht0 : t = 0
        · subst t
          simp [hK]
        · exact (Nat.mul_lt_mul_of_pos_right hA (Nat.pos_of_ne_zero ht0)).trans
            (Nat.mul_lt_mul_of_pos_left ht (by omega))
      have hBs : B * s < K * K := by
        by_cases hs0 : s = 0
        · subst s
          simp [hK]
        · exact (Nat.mul_lt_mul_of_pos_right hB (Nat.pos_of_ne_zero hs0)).trans
            (Nat.mul_lt_mul_of_pos_left hs (by omega))
      have hle : Nat.dist (A * t) (B * s) < K * K := by
        rw [Nat.dist_eq_max_sub_min]
        omega
      exact hle.trans hp
    have hz : Nat.dist (A * t) (B * s) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv hdist
    rw [Nat.dist_eq_max_sub_min] at hz
    omega
  · intro heq
    rw [heq, Nat.dist_self]
    exact dvd_zero p

end OpenProofs.Lib.P394Imported
end

/- Source unit: RationalPairVector.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RationalPairVector.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Local label sparsity forced by a rational pair-lattice vector
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- At an unforced prime, membership in the forced pair lattice implies the
uniform root-label equation `a*l=b*j`, including the one-zero cases. -/
theorem forced_pair_lattice_unforced_equation
    (P F : Finset ℕ) (a b : ℕ → ℕ)
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (x : globalForcedPairLattice P F a b hFP)
    {p : ℕ} (hpP : p ∈ P) (hpF : p ∉ F) :
    (a p : ZMod p) * ((x : Fin 2 → ℤ) 1 : ZMod p) =
      (b p : ZMod p) * ((x : Fin 2 → ℤ) 0 : ZMod p) := by
  have hxker : globalForcedPairEquationLinear P F a b hFP
      (x : Fin 2 → ℤ) = 0 := LinearMap.mem_ker.mp x.property
  let pp : {p // p ∈ P} := ⟨p, hpP⟩
  have heq := congrArg (fun y : ForcedPairEquationSpace P F ↦ y.1 pp) hxker
  change (if p ∈ F then ((x : Fin 2 → ℤ) 0 : ZMod p)
    else if a p = 0 then ((x : Fin 2 → ℤ) 0 : ZMod p)
    else if b p = 0 then ((x : Fin 2 → ℤ) 1 : ZMod p)
    else (a p : ZMod p) * ((x : Fin 2 → ℤ) 1 : ZMod p) -
      (b p : ZMod p) * ((x : Fin 2 → ℤ) 0 : ZMod p)) = 0 at heq
  rw [if_neg hpF] at heq
  have hnotboth : ¬(a p = 0 ∧ b p = 0) := by
    intro hz
    exact hpF (hzeroF (Finset.mem_filter.mpr ⟨hpP, hz⟩))
  by_cases ha0 : a p = 0
  · have hb0 : b p ≠ 0 := fun hb0 ↦ hnotboth ⟨ha0, hb0⟩
    have hjz : ((x : Fin 2 → ℤ) 0 : ZMod p) = 0 := by
      simpa [ha0] using heq
    simp [ha0, hjz]
  · by_cases hb0 : b p = 0
    · have hlz : ((x : Fin 2 → ℤ) 1 : ZMod p) = 0 := by
        simpa [ha0, hb0] using heq
      simp [hb0, hlz]
    · have hsub : (a p : ZMod p) * ((x : Fin 2 → ℤ) 1 : ZMod p) -
          (b p : ZMod p) * ((x : Fin 2 → ℤ) 0 : ZMod p) = 0 := by
        simpa [ha0, hb0] using heq
      exact sub_eq_zero.mp hsub

/-- If `p` divides both integer coordinates, it divides their sup height. -/
theorem dvd_intSupHeight2_of_dvd_coords {p : ℕ} {x : Fin 2 → ℤ}
    (h0 : p ∣ (x 0).natAbs) (h1 : p ∣ (x 1).natAbs) :
    p ∣ intSupHeight2 x := by
  unfold intSupHeight2
  by_cases hle : (x 0).natAbs ≤ (x 1).natAbs
  · rw [max_eq_right hle]
    exact h1
  · rw [max_eq_left (Nat.le_of_not_ge hle)]
    exact h0

/-- A nonzero coordinate modulo `p` can cancel from a product equality. -/
theorem zmod_cross_eq_of_two_ratio_equations
    {p : ℕ} [Fact p.Prime]
    {A B a b : ℕ} {j l : ZMod p}
    (hrat : (A : ZMod p) * l = (B : ZMod p) * j)
    (hlabel : (a : ZMod p) * l = (b : ZMod p) * j)
    (hnonzero : j ≠ 0 ∨ l ≠ 0) :
    (a : ZMod p) * (B : ZMod p) = (b : ZMod p) * (A : ZMod p) := by
  rcases hnonzero with hj | hl
  · apply mul_right_cancel₀ hj
    calc
      ((a : ZMod p) * (B : ZMod p)) * j =
          (a : ZMod p) * ((B : ZMod p) * j) := by ring
      _ = (a : ZMod p) * ((A : ZMod p) * l) := by rw [← hrat]
      _ = (A : ZMod p) * ((a : ZMod p) * l) := by ring
      _ = (A : ZMod p) * ((b : ZMod p) * j) := by rw [hlabel]
      _ = ((b : ZMod p) * (A : ZMod p)) * j := by ring
  · apply mul_right_cancel₀ hl
    calc
      ((a : ZMod p) * (B : ZMod p)) * l =
          (B : ZMod p) * ((a : ZMod p) * l) := by ring
      _ = (B : ZMod p) * ((b : ZMod p) * j) := by rw [hlabel]
      _ = (b : ZMod p) * ((B : ZMod p) * j) := by ring
      _ = (b : ZMod p) * ((A : ZMod p) * l) := by rw [← hrat]
      _ = ((b : ZMod p) * (A : ZMod p)) * l := by ring

/-- If a selected lattice vector lies on a small exact rational line and its
height is not divisible by `p`, then the actual root-label pair at `p` lies on
that same exact line. -/
theorem rational_lattice_vector_forces_compatible_label
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K A B L p : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ r ∈ P, r.Prime)
    (ha : ∀ r ∈ P, a r < K) (hb : ∀ r ∈ P, b r < K)
    (hKp : K * K < p) (hpP : p ∈ P)
    (x : globalForcedPairLattice P F a b hFP)
    (hL : L = intSupHeight2 (x : Fin 2 → ℤ))
    (hAK : A < K) (hBK : B < K) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hrat : (A : ℤ) * (x : Fin 2 → ℤ) 1 =
      (B : ℤ) * (x : Fin 2 → ℤ) 0)
    (hpL : ¬p ∣ L) :
    (a p, b p) ∈ compatibleRatioLabels K A B := by
  have hp : p.Prime := hprime p hpP
  letI : Fact p.Prime := ⟨hp⟩
  have hpF : p ∉ F := by
    intro hpFin
    have hfac := forced_pair_lattice_coordinates_factor P F a b hFP hprime x
    obtain ⟨j, l, hj, hl⟩ := hfac
    have hpE : p ∣ primeProduct F := by
      unfold primeProduct
      exact Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) hpFin
    have h0 : p ∣ ((x : Fin 2 → ℤ) 0).natAbs := by
      rw [hj, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_left hpE _
    have h1 : p ∣ ((x : Fin 2 → ℤ) 1).natAbs := by
      rw [hl, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_left hpE _
    exact hpL (hL ▸ dvd_intSupHeight2_of_dvd_coords h0 h1)
  have hlabel := forced_pair_lattice_unforced_equation P F a b hFP
    hzeroF x hpP hpF
  have hratZ : (A : ZMod p) * ((x : Fin 2 → ℤ) 1 : ZMod p) =
      (B : ZMod p) * ((x : Fin 2 → ℤ) 0 : ZMod p) := by
    have hz := congrArg (fun z : ℤ ↦ (z : ZMod p)) hrat
    simpa only [Int.cast_mul, Int.cast_natCast] using hz
  have hcoordNZ : ((x : Fin 2 → ℤ) 0 : ZMod p) ≠ 0 ∨
      ((x : Fin 2 → ℤ) 1 : ZMod p) ≠ 0 := by
    by_contra hz
    push Not at hz
    have h0int : (p : ℤ) ∣ (x : Fin 2 → ℤ) 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.1
    have h1int : (p : ℤ) ∣ (x : Fin 2 → ℤ) 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.2
    have h0 : p ∣ ((x : Fin 2 → ℤ) 0).natAbs := by
      simpa using (Int.natAbs_dvd_natAbs.mpr h0int)
    have h1 : p ∣ ((x : Fin 2 → ℤ) 1).natAbs := by
      simpa using (Int.natAbs_dvd_natAbs.mpr h1int)
    exact hpL (hL ▸ dvd_intSupHeight2_of_dvd_coords h0 h1)
  have hcross : (a p : ZMod p) * (B : ZMod p) =
      (b p : ZMod p) * (A : ZMod p) :=
    zmod_cross_eq_of_two_ratio_equations hratZ hlabel hcoordNZ
  have haB : a p * B < p := by
    have haK := ha p hpP
    by_cases hB0 : B = 0
    · simp [hB0, hp.pos]
    · exact (Nat.mul_lt_mul_of_pos_right haK (Nat.pos_of_ne_zero hB0)).trans
        ((Nat.mul_lt_mul_of_pos_left hBK (by omega)).trans hKp)
  have hbA : b p * A < p := by
    have hbK := hb p hpP
    by_cases hA0 : A = 0
    · simp [hA0, hp.pos]
    · exact (Nat.mul_lt_mul_of_pos_right hbK (Nat.pos_of_ne_zero hA0)).trans
        ((Nat.mul_lt_mul_of_pos_left hAK (by omega)).trans hKp)
  have hexact : a p * B = b p * A := by
    have hcross' : ((a p * B : ℕ) : ZMod p) =
        ((b p * A : ℕ) : ZMod p) := by
      push_cast
      exact hcross
    have hv := congrArg ZMod.val hcross'
    rw [ZMod.val_natCast_of_lt haB, ZMod.val_natCast_of_lt hbA] at hv
    exact hv
  apply Finset.mem_filter.mpr
  constructor
  · simp only [nonzeroLabelPairs, Finset.mem_erase, ne_eq,
      Finset.mem_product, Finset.mem_range]
    refine ⟨?_, ha p hpP, hb p hpP⟩
    intro hz
    have hab0 : a p = 0 ∧ b p = 0 := by
      simpa [Prod.ext_iff] using hz
    exact hpF (hzeroF (Finset.mem_filter.mpr ⟨hpP, hab0⟩))
  · exact hexact

end OpenProofs.Lib.P394Imported
end

/- Source unit: TwoStateMoment.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/TwoStateMoment.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# A generic positive two-state divisor moment

This packages the floor-expansion used to sum rational pair-lattice boundary
terms.  At each prime the local weight is `A_p` on multiples and `B_p`
otherwise, with `B_p ≤ A_p`.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Product of arbitrary local two-state weights. -/
def twoStateLocalWeight (P : Finset ℕ) (A B : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∏ p ∈ P, if p ∣ j then A p else B p

/-- Sum of the two-state weights over positive times. -/
def twoStateMoment (P : Finset ℕ) (A B : ℕ → ℕ) (Y : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 Y, twoStateLocalWeight P A B j

/-- Positive subset-expansion coefficient. -/
def twoStateSubsetCoeff (P : Finset ℕ) (A B : ℕ → ℕ)
    (T : Finset ℕ) : ℕ :=
  (∏ p ∈ T, (A p - B p)) * ∏ p ∈ P \ T, B p

/-- Pointwise positive subset expansion. -/
theorem twoStateLocalWeight_subset_expansion (P : Finset ℕ)
    (A B : ℕ → ℕ) (j : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hBA : ∀ p ∈ P, B p ≤ A p) :
    twoStateLocalWeight P A B j =
      ∑ T ∈ P.powerset, twoStateSubsetCoeff P A B T *
        (if primeProduct T ∣ j then 1 else 0) := by
  classical
  unfold twoStateLocalWeight
  calc
    (∏ p ∈ P, if p ∣ j then A p else B p) =
        ∏ p ∈ P, ((if p ∣ j then A p - B p else 0) + B p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpBA : B p ≤ A p := hBA p hp
      by_cases hpj : p ∣ j
      · simp only [hpj, if_true]
        omega
      · simp [hpj]
    _ = ∑ T ∈ P.powerset,
          (∏ p ∈ T, if p ∣ j then A p - B p else 0) *
            ∏ p ∈ P \ T, B p := by
      exact Finset.prod_add (fun p ↦ if p ∣ j then A p - B p else 0) B P
    _ = ∑ T ∈ P.powerset, twoStateSubsetCoeff P A B T *
          (if primeProduct T ∣ j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro T hTP
      have hTsub : T ⊆ P := Finset.mem_powerset.mp hTP
      unfold twoStateSubsetCoeff
      have hTprime : ∀ p ∈ T, p.Prime :=
        fun p hp ↦ hprime p (hTsub hp)
      by_cases hdiv : primeProduct T ∣ j
      · have hall : ∀ p ∈ T, p ∣ j :=
          (primeProduct_dvd_iff_all_dvd T hTprime j).mp hdiv
        have hprod :
            (∏ p ∈ T, if p ∣ j then A p - B p else 0) =
              ∏ p ∈ T, (A p - B p) := by
          apply Finset.prod_congr rfl
          intro p hp
          simp [hall p hp]
        rw [hprod]
        simp [hdiv]
      · have hnotall : ¬ ∀ p ∈ T, p ∣ j := by
          intro hall
          exact hdiv ((primeProduct_dvd_iff_all_dvd T hTprime j).mpr hall)
        push Not at hnotall
        obtain ⟨p, hpT, hpnd⟩ := hnotall
        have hzero :
            (∏ p ∈ T, if p ∣ j then A p - B p else 0) = 0 := by
          apply Finset.prod_eq_zero hpT
          simp [hpnd]
        rw [hzero]
        simp [hdiv]

/-- Exact divisor/floor expansion of the generic moment. -/
theorem twoStateMoment_subset_expansion (P : Finset ℕ)
    (A B : ℕ → ℕ) (Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hBA : ∀ p ∈ P, B p ≤ A p) :
    twoStateMoment P A B Y =
      ∑ T ∈ P.powerset, twoStateSubsetCoeff P A B T *
        (Y / primeProduct T) := by
  classical
  unfold twoStateMoment
  calc
    (∑ j ∈ Icc 1 Y, twoStateLocalWeight P A B j) =
        ∑ j ∈ Icc 1 Y, ∑ T ∈ P.powerset,
          twoStateSubsetCoeff P A B T *
            (if primeProduct T ∣ j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact twoStateLocalWeight_subset_expansion P A B j hprime hBA
    _ = ∑ T ∈ P.powerset, ∑ j ∈ Icc 1 Y,
          twoStateSubsetCoeff P A B T *
            (if primeProduct T ∣ j then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ T ∈ P.powerset, twoStateSubsetCoeff P A B T *
          (Y / primeProduct T) := by
      apply Finset.sum_congr rfl
      intro T hTP
      have hTsub : T ⊆ P := Finset.mem_powerset.mp hTP
      have hdpos : 0 < primeProduct T := by
        unfold primeProduct
        apply Finset.prod_pos
        intro p hp
        exact (hprime p (hTsub hp)).pos
      rw [← Finset.mul_sum]
      congr 1
      exact sum_Icc_dvd_indicator hdpos

/-- A cast coefficient divided by its prime product factors coordinatewise. -/
theorem cast_twoStateSubsetCoeff_div (P : Finset ℕ)
    (A B : ℕ → ℕ) (T : Finset ℕ) :
    (twoStateSubsetCoeff P A B T : ℝ) / (primeProduct T : ℝ) =
      (∏ p ∈ T, ((A p - B p : ℕ) : ℝ) / (p : ℝ)) *
        ∏ p ∈ P \ T, (B p : ℝ) := by
  unfold twoStateSubsetCoeff primeProduct
  push_cast
  rw [Finset.prod_div_distrib]
  ring

/-- Positive floors give an Euler-product upper bound with exact leading
coefficient one. -/
theorem twoStateMoment_le_euler (P : Finset ℕ)
    (A B : ℕ → ℕ) (Y : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hBA : ∀ p ∈ P, B p ≤ A p) :
    (twoStateMoment P A B Y : ℝ) ≤
      (Y : ℝ) * ∏ p ∈ P,
        ((B p : ℝ) + ((A p - B p : ℕ) : ℝ) / (p : ℝ)) := by
  classical
  rw [twoStateMoment_subset_expansion P A B Y hprime hBA]
  push_cast
  calc
    (∑ T ∈ P.powerset,
      (twoStateSubsetCoeff P A B T : ℝ) * (Y / primeProduct T : ℕ)) ≤
        ∑ T ∈ P.powerset,
          (twoStateSubsetCoeff P A B T : ℝ) *
            ((Y : ℝ) / (primeProduct T : ℝ)) := by
      apply Finset.sum_le_sum
      intro T hTP
      gcongr
      exact Nat.cast_div_le
    _ = (Y : ℝ) * ∑ T ∈ P.powerset,
          (twoStateSubsetCoeff P A B T : ℝ) /
            (primeProduct T : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hTP
      ring
    _ = (Y : ℝ) * ∑ T ∈ P.powerset,
          (∏ p ∈ T, ((A p - B p : ℕ) : ℝ) / (p : ℝ)) *
            ∏ p ∈ P \ T, (B p : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro T hTP
      exact cast_twoStateSubsetCoeff_div P A B T
    _ = (Y : ℝ) * ∏ p ∈ P,
          (((A p - B p : ℕ) : ℝ) / (p : ℝ) + (B p : ℝ)) := by
      rw [Finset.prod_add]
    _ = (Y : ℝ) * ∏ p ∈ P,
          ((B p : ℝ) + ((A p - B p : ℕ) : ℝ) / (p : ℝ)) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: RationalBoundaryMoment.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RationalBoundaryMoment.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Euler bound for rational pair-lattice boundary vectors
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- The two-state numerator arising after summing labels and Möbius states for
a fixed rational slope with `C` compatible nonzero label pairs. -/
def rationalBoundaryMoment (P : Finset ℕ) (K C Y : ℕ) : ℕ :=
  twoStateMoment P
    (fun p ↦ p - 1 + 2 * (K * K - 1))
    (fun _p ↦ C) Y

/-- The rational-boundary moment has the expected `K/p` local main factor,
up to an explicit small-prime Euler correction. -/
theorem rationalBoundaryMoment_le_euler (P : Finset ℕ) (K C Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, K < p) (hC : C ≤ K - 1) :
    (rationalBoundaryMoment P K C Y : ℝ) ≤
      (Y : ℝ) * ∏ p ∈ P,
        (((K : ℝ) * ((p : ℝ) - 1) + 2 * (K * K - 1 : ℕ)) /
          (p : ℝ)) := by
  let A : ℕ → ℕ := fun p ↦ p - 1 + 2 * (K * K - 1)
  let B : ℕ → ℕ := fun _p ↦ C
  have hBA : ∀ p ∈ P, B p ≤ A p := by
    intro p hp
    dsimp [A, B]
    have hpK := hlarge p hp
    omega
  have hbase := twoStateMoment_le_euler P A B Y hprime hBA
  unfold rationalBoundaryMoment
  change (twoStateMoment P A B Y : ℝ) ≤ _
  refine hbase.trans ?_
  gcongr with p hp
  dsimp [A, B]
  have hpK := hlarge p hp
  have hpBA : C ≤ p - 1 + 2 * (K * K - 1) := hBA p hp
  rw [Nat.cast_sub hpBA]
  have hp1 : 1 ≤ p := (hprime p hp).one_le
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1]
  have hpR : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
  apply (le_div_iff₀ hpR).mpr
  push_cast
  have hCR0 : (C : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hC
  rw [Nat.cast_sub hK] at hCR0
  norm_num at hCR0
  have hCR : (C : ℝ) ≤ (K : ℝ) - 1 := hCR0
  have hpone : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hprod : 0 ≤ ((K : ℝ) - 1 - C) * ((p : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  field_simp [ne_of_gt hpR]
  nlinarith

/-- Normalized form: divide by the local unit count and expose `K^|P|/q`. -/
theorem normalized_rationalBoundaryMoment_le (P : Finset ℕ) (K C Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, K < p) (hC : C ≤ K - 1) :
    (rationalBoundaryMoment P K C Y : ℝ) /
        (primeUnitCount P : ℝ) ≤
      (Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
        (primeProduct P : ℝ) *
        ∏ p ∈ P,
          (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
            ((K : ℝ) * ((p : ℝ) - 1))) := by
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      apply Finset.prod_pos
      intro p hp
      have hp2 := (hprime p hp).two_le
      omega)
  apply (div_le_iff₀ hphi).mpr
  have hbase := rationalBoundaryMoment_le_euler P K C Y
    hK hprime hlarge hC
  calc
    (rationalBoundaryMoment P K C Y : ℝ) ≤
        (Y : ℝ) * ∏ p ∈ P,
          (((K : ℝ) * ((p : ℝ) - 1) + 2 * (K * K - 1 : ℕ)) /
            (p : ℝ)) := hbase
    _ = (Y : ℝ) * ∏ p ∈ P,
          (((K : ℝ) / (p : ℝ)) *
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1))) * ((p : ℝ) - 1)) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
      have hp1real : (1 : ℝ) < (p : ℝ) := by
        exact_mod_cast (hprime p hp).one_lt
      have hp1R : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hKR, hpR, hp1R]
    _ = ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) *
          (primeUnitCount P : ℝ) := by
      have hprodsub :
          (∏ p ∈ P, (((p - 1 : ℕ) : ℝ))) =
            ∏ p ∈ P, ((p : ℝ) - 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (hprime p hp).one_le]
        norm_num
      unfold primeProduct primeUnitCount
      push_cast
      rw [hprodsub]
      simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_const]
      ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: RationalBoundaryAggregation.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RationalBoundaryAggregation.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Aggregating rational reduced-vector boundary terms
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Local multiplier weight attached to a pair of root labels. -/
def pairMultiplierLocalWeight (p : ℕ) (ab : ℕ × ℕ) : ℕ :=
  if ab = (0, 0) then p - 1 else 1

/-- Product multiplier weight of a global label pair. -/
def pairMultiplierGlobalWeight (P : Finset ℕ)
    (f : ∀ _p : ↥P, ℕ × ℕ) : ℕ :=
  ∏ p : ↥P, pairMultiplierLocalWeight p.val (f p)

/-- The local multiplier weights over the full label square sum to
`p-1+(K²-1)`. -/
theorem sum_pairMultiplierLocalWeight_all {p K : ℕ} (hK : 0 < K) :
    (∑ ab ∈ allLabelPairs K, pairMultiplierLocalWeight p ab) =
      p - 1 + (K * K - 1) := by
  unfold pairMultiplierLocalWeight
  rw [sum_allLabelPairs_zero_other hK (p - 1) 1]
  simp

/-- On one compatible nonzero rational line every multiplier weight is one. -/
theorem sum_pairMultiplierLocalWeight_compatible
    {p K A B : ℕ} :
    (∑ ab ∈ compatibleRatioLabels K A B,
      pairMultiplierLocalWeight p ab) =
      (compatibleRatioLabels K A B).card := by
  calc
    (∑ ab ∈ compatibleRatioLabels K A B,
      pairMultiplierLocalWeight p ab) =
        ∑ _ab ∈ compatibleRatioLabels K A B, 1 := by
      apply Finset.sum_congr rfl
      intro ab hab
      have habnz : ab ≠ (0, 0) :=
        (Finset.mem_erase.mp (Finset.mem_filter.mp hab).1).1
      simp [pairMultiplierLocalWeight, habnz]
    _ = (compatibleRatioLabels K A B).card := by simp

/-- Labels allowed at one prime for one rational witness and one time. -/
def rationalAllowedLabelPairs (p K j : ℕ) (w : ℕ × ℕ) :
    Finset (ℕ × ℕ) :=
  if p ∣ j then allLabelPairs K
  else compatibleRatioLabels K w.1 w.2

/-- Independent global allowed-label box. -/
def globalRationalAllowedLabels (P : Finset ℕ) (K j : ℕ)
    (w : ℕ × ℕ) : Finset (∀ _p : ↥P, ℕ × ℕ) :=
  Fintype.piFinset (fun p : ↥P ↦ rationalAllowedLabelPairs p.val K j w)

/-- Sum of global multiplier weights over an independent allowed box factors
into the local sums. -/
theorem sum_globalRationalAllowedLabels_weight
    (P : Finset ℕ) (K j : ℕ) (w : ℕ × ℕ) :
    (∑ f ∈ globalRationalAllowedLabels P K j w,
      pairMultiplierGlobalWeight P f) =
      ∏ p : ↥P,
        ∑ ab ∈ rationalAllowedLabelPairs p.val K j w,
          pairMultiplierLocalWeight p.val ab := by
  unfold globalRationalAllowedLabels pairMultiplierGlobalWeight
  exact (Finset.prod_univ_sum
    (fun p : ↥P ↦ rationalAllowedLabelPairs p.val K j w)
    (fun p ab ↦ pairMultiplierLocalWeight p.val ab)).symm

/-- A fixed rational-witness fibre at time `j` has weight at most the generic
two-state local weight used in F-035. -/
theorem rational_witness_fibre_weight_le
    (P : Finset ℕ) (K j : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime)
    (w : ℕ × ℕ) (hw : w ∈ nonzeroLabelPairs K)
    (S : Finset (∀ _p : ↥P, ℕ × ℕ))
    (height : (∀ _p : ↥P, ℕ × ℕ) → ℕ)
    (witness : (∀ _p : ↥P, ℕ × ℕ) → ℕ × ℕ)
    (hSglobal : S ⊆ globalLabelPairs P K)
    (hcompat : ∀ f ∈ S, ∀ p : ↥P, ¬p.val ∣ height f →
      f p ∈ compatibleRatioLabels K (witness f).1 (witness f).2) :
    (∑ f ∈ S.filter (fun f ↦ witness f = w ∧ height f ∣ j),
      pairMultiplierGlobalWeight P f) ≤
      twoStateLocalWeight P
        (fun p ↦ p - 1 + 2 * (K * K - 1))
        (fun _p ↦ K - 1) j := by
  let T := S.filter (fun f ↦ witness f = w ∧ height f ∣ j)
  have hsub : T ⊆ globalRationalAllowedLabels P K j w := by
    intro f hf
    have hfS := (Finset.mem_filter.mp hf).1
    have hfw := (Finset.mem_filter.mp hf).2.1
    have hfdiv := (Finset.mem_filter.mp hf).2.2
    apply Fintype.mem_piFinset.mpr
    intro p
    unfold rationalAllowedLabelPairs
    by_cases hpj : p.val ∣ j
    · rw [if_pos hpj]
      have hfglobal := hSglobal hfS
      exact Fintype.mem_piFinset.mp hfglobal p
    · rw [if_neg hpj]
      have hpL : ¬p.val ∣ height f := by
        intro hpheight
        exact hpj (dvd_trans hpheight hfdiv)
      simpa [hfw] using hcompat f hfS p hpL
  calc
    (∑ f ∈ T, pairMultiplierGlobalWeight P f) ≤
        ∑ f ∈ globalRationalAllowedLabels P K j w,
          pairMultiplierGlobalWeight P f :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∏ p : ↥P,
        ∑ ab ∈ rationalAllowedLabelPairs p.val K j w,
          pairMultiplierLocalWeight p.val ab := by
      exact sum_globalRationalAllowedLabels_weight P K j w
    _ ≤ ∏ p : ↥P,
        (if p.val ∣ j then p.val - 1 + 2 * (K * K - 1)
          else K - 1) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        unfold rationalAllowedLabelPairs
        by_cases hpj : p.val ∣ j
        · rw [if_pos hpj, if_pos hpj,
            sum_pairMultiplierLocalWeight_all hK]
          omega
        · rw [if_neg hpj, if_neg hpj,
            sum_pairMultiplierLocalWeight_compatible]
          have hwnz : w ≠ (0, 0) :=
            (Finset.mem_erase.mp hw).1
          have hst : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
            by_contra hz
            push Not at hz
            apply hwnz
            exact Prod.ext hz.1 hz.2
          exact card_compatibleRatioLabels_le hK hst
    _ = twoStateLocalWeight P
        (fun p ↦ p - 1 + 2 * (K * K - 1))
        (fun _p ↦ K - 1) j := by
      unfold twoStateLocalWeight
      rw [← Finset.attach_eq_univ]
      simpa using Finset.prod_attach P (fun p ↦
        if p ∣ j then p - 1 + 2 * (K * K - 1) else K - 1)

/-- Summing all rational fibres and all repetitions of their selected vector
is bounded by `K²-1` copies of F-035's rational boundary moment. -/
theorem rational_repeated_weight_le_moment
    (P : Finset ℕ) (K Y : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime)
    (S : Finset (∀ _p : ↥P, ℕ × ℕ))
    (height : (∀ _p : ↥P, ℕ × ℕ) → ℕ)
    (witness : (∀ _p : ↥P, ℕ × ℕ) → ℕ × ℕ)
    (hSglobal : S ⊆ globalLabelPairs P K)
    (hheight : ∀ f ∈ S, 0 < height f)
    (hwitness : ∀ f ∈ S, witness f ∈ nonzeroLabelPairs K)
    (hcompat : ∀ f ∈ S, ∀ p : ↥P, ¬p.val ∣ height f →
      f p ∈ compatibleRatioLabels K (witness f).1 (witness f).2) :
    (∑ f ∈ S,
      pairMultiplierGlobalWeight P f * (Y / height f)) ≤
      (K * K - 1) * rationalBoundaryMoment P K (K - 1) Y := by
  have hpoint : ∀ f ∈ S,
      pairMultiplierGlobalWeight P f * (Y / height f) =
        ∑ j ∈ Icc 1 Y,
          pairMultiplierGlobalWeight P f *
            (if height f ∣ j then 1 else 0) := by
    intro f hf
    rw [← Finset.mul_sum]
    congr 1
    exact (sum_Icc_dvd_indicator (hheight f hf)).symm
  calc
    (∑ f ∈ S,
      pairMultiplierGlobalWeight P f * (Y / height f)) =
        ∑ f ∈ S, ∑ j ∈ Icc 1 Y,
          pairMultiplierGlobalWeight P f *
            (if height f ∣ j then 1 else 0) := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = ∑ j ∈ Icc 1 Y, ∑ f ∈ S,
          pairMultiplierGlobalWeight P f *
            (if height f ∣ j then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Icc 1 Y, ∑ w ∈ nonzeroLabelPairs K,
          ∑ f ∈ S.filter (fun f ↦ witness f = w ∧ height f ∣ j),
            pairMultiplierGlobalWeight P f := by
      apply Finset.sum_congr rfl
      intro j hj
      symm
      calc
        (∑ w ∈ nonzeroLabelPairs K,
          ∑ f ∈ S.filter (fun f ↦ witness f = w ∧ height f ∣ j),
            pairMultiplierGlobalWeight P f) =
          ∑ w ∈ nonzeroLabelPairs K, ∑ f ∈ S,
            if witness f = w ∧ height f ∣ j then
              pairMultiplierGlobalWeight P f else 0 := by
                simp_rw [Finset.sum_filter]
        _ = ∑ f ∈ S, ∑ w ∈ nonzeroLabelPairs K,
            if witness f = w ∧ height f ∣ j then
              pairMultiplierGlobalWeight P f else 0 := by
                rw [Finset.sum_comm]
        _ = ∑ f ∈ S,
            pairMultiplierGlobalWeight P f *
              (if height f ∣ j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro f hf
          by_cases hdiv : height f ∣ j
          · have hw := hwitness f hf
            simp only [hdiv, and_true, if_true, mul_one]
            rw [Finset.sum_ite_eq]
            simp [hw]
          · simp [hdiv]
    _ ≤ ∑ j ∈ Icc 1 Y,
        (K * K - 1) * twoStateLocalWeight P
          (fun p ↦ p - 1 + 2 * (K * K - 1))
          (fun _p ↦ K - 1) j := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        (∑ w ∈ nonzeroLabelPairs K,
          ∑ f ∈ S.filter (fun f ↦ witness f = w ∧ height f ∣ j),
            pairMultiplierGlobalWeight P f) ≤
          ∑ _w ∈ nonzeroLabelPairs K,
            twoStateLocalWeight P
              (fun p ↦ p - 1 + 2 * (K * K - 1))
              (fun _p ↦ K - 1) j := by
          apply Finset.sum_le_sum
          intro w hw
          exact rational_witness_fibre_weight_le P K j hK hprime w hw
            S height witness hSglobal hcompat
        _ = (K * K - 1) * twoStateLocalWeight P
              (fun p ↦ p - 1 + 2 * (K * K - 1))
              (fun _p ↦ K - 1) j := by
          have hcard : (nonzeroLabelPairs K).card = K * K - 1 := by
            simpa [nonzeroLabelPairs, allLabelPairs] using
              (card_allLabelPairs_erase_zero hK)
          simp [hcard]
    _ = (K * K - 1) * rationalBoundaryMoment P K (K - 1) Y := by
      unfold rationalBoundaryMoment twoStateMoment
      rw [Finset.mul_sum]

/-- Real boundary form: `Y/L < ⌊Y/L⌋+1` converts every rational
`40Y/L` term into the repeated-weight moment plus one additive state weight. -/
theorem rational_real_boundary_le
    (P : Finset ℕ) (K Y : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime)
    (S : Finset (∀ _p : ↥P, ℕ × ℕ))
    (height : (∀ _p : ↥P, ℕ × ℕ) → ℕ)
    (witness : (∀ _p : ↥P, ℕ × ℕ) → ℕ × ℕ)
    (hSglobal : S ⊆ globalLabelPairs P K)
    (hheight : ∀ f ∈ S, 0 < height f)
    (hwitness : ∀ f ∈ S, witness f ∈ nonzeroLabelPairs K)
    (hcompat : ∀ f ∈ S, ∀ p : ↥P, ¬p.val ∣ height f →
      f p ∈ compatibleRatioLabels K (witness f).1 (witness f).2) :
    (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) *
      (40 * ((Y : ℝ) / (height f : ℝ)))) ≤
      40 * (K * K - 1 : ℕ) *
          (rationalBoundaryMoment P K (K - 1) Y : ℝ) +
        40 * ∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) := by
  have hterm : ∀ f ∈ S,
      (pairMultiplierGlobalWeight P f : ℝ) *
          (40 * ((Y : ℝ) / (height f : ℝ))) ≤
        40 * (pairMultiplierGlobalWeight P f * (Y / height f) : ℕ) +
          40 * (pairMultiplierGlobalWeight P f : ℝ) := by
    intro f hf
    have hfloor := (natCast_div_lt_natDiv_add_one (Y := Y)
      (hheight f hf)).le
    have hw0 : (0 : ℝ) ≤ pairMultiplierGlobalWeight P f := by positivity
    push_cast
    nlinarith
  calc
    (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) *
      (40 * ((Y : ℝ) / (height f : ℝ)))) ≤
        ∑ f ∈ S,
          (40 * (pairMultiplierGlobalWeight P f * (Y / height f) : ℕ) +
            40 * (pairMultiplierGlobalWeight P f : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = 40 * (∑ f ∈ S,
          pairMultiplierGlobalWeight P f * (Y / height f) : ℕ) +
        40 * ∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) := by
      push_cast
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 40 * (K * K - 1 : ℕ) *
          (rationalBoundaryMoment P K (K - 1) Y : ℝ) +
        40 * ∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) := by
      have hrep := rational_repeated_weight_le_moment P K Y hK hprime
        S height witness hSglobal hheight hwitness hcompat
      have hrepR :
          ((∑ f ∈ S, pairMultiplierGlobalWeight P f *
            (Y / height f) : ℕ) : ℝ) ≤
          (((K * K - 1) * rationalBoundaryMoment P K (K - 1) Y : ℕ) : ℝ) := by
        exact_mod_cast hrep
      norm_num only [Nat.cast_mul] at hrepR
      nlinarith

/-- A global multiplier weight divided by the local unit universe factors as
F-059's constant-error local weight. -/
theorem pairMultiplierGlobalWeight_div_primeUnitCount
    (P : Finset ℕ) (K : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hf : f ∈ globalLabelPairs P K)
    (hprime : ∀ p ∈ P, p.Prime) :
    (pairMultiplierGlobalWeight P f : ℝ) / (primeUnitCount P : ℝ) =
      ∏ p : ↥P, pairConstantLocalFactor p.val K (f p) := by
  unfold pairMultiplierGlobalWeight primeUnitCount
  push_cast
  rw [← Finset.attach_eq_univ]
  rw [← Finset.prod_attach P (fun p ↦ ((p - 1 : ℕ) : ℝ))]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpP : p.val ∈ P := p.property
  have hp2 : 2 ≤ p.val := (hprime p.val hpP).two_le
  have hp1 : (0 : ℝ) < (p.val - 1 : ℕ) := by
    exact_mod_cast (show 0 < p.val - 1 by omega)
  have hfp := Fintype.mem_piFinset.mp hf p
  unfold pairMultiplierLocalWeight pairConstantLocalFactor
  by_cases hz : f p = (0, 0)
  · simp [hz, ne_of_gt hp1]
  · simp [hz]

/-- Therefore any subset of global label states has normalized total
multiplier weight at most F-059's constant Euler sum. -/
theorem normalized_pairMultiplierWeight_subset_le
    (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime)
    (S : Finset (∀ _p : ↥P, ℕ × ℕ))
    (hS : S ⊆ globalLabelPairs P K) :
    (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ)) /
        (primeUnitCount P : ℝ) ≤
      ∏ p ∈ P,
        (1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have hp2 := (hprime p hp).two_le
        omega)
  rw [Finset.sum_div]
  calc
    (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) /
      (primeUnitCount P : ℝ)) =
        ∑ f ∈ S, ∏ p : ↥P,
          pairConstantLocalFactor p.val K (f p) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact pairMultiplierGlobalWeight_div_primeUnitCount P K f
        (hS hf) hprime
    _ ≤ ∑ f ∈ globalLabelPairs P K, ∏ p : ↥P,
          pairConstantLocalFactor p.val K (f p) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro f hf hnot
      apply Finset.prod_nonneg
      intro p hp
      unfold pairConstantLocalFactor
      split_ifs <;> positivity
    _ = ∏ p ∈ P,
        (1 + ((K * K - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
      global_constant_label_sum_eq P K hK

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairStateReduction.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairStateReduction.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Global label states and their selected pair-lattice reductions
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- Extend the first coordinate of a subtype-indexed global label pair by zero
off the prime set. -/
def globalLabelFirst (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (n : ℕ) : ℕ :=
  if hn : n ∈ P then (f ⟨n, hn⟩).1 else 0

/-- Extend the second coordinate similarly. -/
def globalLabelSecond (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (n : ℕ) : ℕ :=
  if hn : n ∈ P then (f ⟨n, hn⟩).2 else 0

@[simp] theorem globalLabelFirst_at (P : Finset ℕ)
    (f : ∀ _p : ↥P, ℕ × ℕ) {p : ℕ} (hp : p ∈ P) :
    globalLabelFirst P f p = (f ⟨p, hp⟩).1 := by
  simp [globalLabelFirst, hp]

@[simp] theorem globalLabelSecond_at (P : Finset ℕ)
    (f : ∀ _p : ↥P, ℕ × ℕ) {p : ℕ} (hp : p ∈ P) :
    globalLabelSecond P f p = (f ⟨p, hp⟩).2 := by
  simp [globalLabelSecond, hp]

/-- Membership in the global label box gives both coordinate bounds. -/
theorem globalLabel_bounds {P : Finset ℕ} {K : ℕ}
    {f : ∀ _p : ↥P, ℕ × ℕ} (hf : f ∈ globalLabelPairs P K) :
    (∀ p ∈ P, globalLabelFirst P f p < K) ∧
    (∀ p ∈ P, globalLabelSecond P f p < K) := by
  constructor <;> intro p hp
  · have hlocal := Fintype.mem_piFinset.mp hf ⟨p, hp⟩
    simp only [allLabelPairs, Finset.mem_product, Finset.mem_range] at hlocal
    simpa [globalLabelFirst, hp] using hlocal.1
  · have hlocal := Fintype.mem_piFinset.mp hf ⟨p, hp⟩
    simp only [allLabelPairs, Finset.mem_product, Finset.mem_range] at hlocal
    simpa [globalLabelSecond, hp] using hlocal.2

/-- Both-zero primes of a global label state. -/
def pairStateZeroPrimes (P : Finset ℕ)
    (f : ∀ _p : ↥P, ℕ × ℕ) : Finset ℕ :=
  bothZeroLabelPrimes P (globalLabelFirst P f) (globalLabelSecond P f)

/-- The origin-ignored pair lattice attached to a global label state: only its
both-zero primes are forced. -/
def pairStateLattice (P : Finset ℕ)
    (f : ∀ _p : ↥P, ℕ × ℕ) : Submodule ℤ (Fin 2 → ℤ) :=
  globalForcedPairLattice P (pairStateZeroPrimes P f)
    (globalLabelFirst P f) (globalLabelSecond P f)
    (Finset.filter_subset _ _)

/-- A pair-state lattice has exact index `q q₀₀`. -/
theorem pairStateLattice_index
    (P : Finset ℕ) (K : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hf : f ∈ globalLabelPairs P K)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    Nat.card ((Fin 2 → ℤ) ⧸ pairStateLattice P f) =
      primeProduct P * primeProduct (pairStateZeroPrimes P f) := by
  let a := globalLabelFirst P f
  let b := globalLabelSecond P f
  have hbnd := globalLabel_bounds hf
  exact globalForcedPairLattice_index P (pairStateZeroPrimes P f) a b
    (Finset.filter_subset _ _) (by rfl) hprime hbnd.1 hbnd.2 hKp

/-- A pair-state lattice has a two-element integer basis. -/
noncomputable def pairStateLatticeBasis
    (P : Finset ℕ) (K : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hf : f ∈ globalLabelPairs P K)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    Basis (Fin 2) ℤ (pairStateLattice P f) := by
  let a := globalLabelFirst P f
  let b := globalLabelSecond P f
  have hbnd := globalLabel_bounds hf
  exact globalForcedPairLatticeBasis P (pairStateZeroPrimes P f) a b
    (Finset.filter_subset _ _) (by rfl) hprime hbnd.1 hbnd.2 hKp

/-- Embed a natural ordered pair as a two-coordinate integer vector. -/
def natPairIntVectorEmbedding : (ℕ × ℕ) ↪ (Fin 2 → ℤ) where
  toFun := fun jl ↦ ![(jl.1 : ℤ), (jl.2 : ℤ)]
  inj' := by
    intro x y hxy
    apply Prod.ext
    · have h0 := congrFun hxy 0
      change (x.1 : ℤ) = (y.1 : ℤ) at h0
      exact_mod_cast h0
    · have h1 := congrFun hxy 1
      change (x.2 : ℤ) = (y.2 : ℤ) at h1
      exact_mod_cast h1

/-- All positive integer vectors in the square `[1,Y]²`. -/
def positiveSquareIntVectors (Y : ℕ) : Finset (Fin 2 → ℤ) :=
  ((Icc 1 Y) ×ˢ (Icc 1 Y)).map natPairIntVectorEmbedding

/-- Positive square points of an arbitrary integral lattice. -/
noncomputable def latticePositiveSquare
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (Y : ℕ) : Finset Λ := by
  classical
  exact Finset.subtype (fun x : Fin 2 → ℤ ↦ x ∈ Λ)
    (positiveSquareIntVectors Y)

/-- Canonical (noncomputable) lattice-membership indicator. -/
noncomputable def latticeMembershipIndicator
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (x : Fin 2 → ℤ) : ℕ := by
  classical
  exact if x ∈ Λ then 1 else 0

/-- The positive-square lattice cardinality is the double sum of its
membership indicators. -/
theorem latticePositiveSquare_card_eq_sum_indicator
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (Y : ℕ) :
    (latticePositiveSquare Λ Y).card =
      ∑ j ∈ Icc 1 Y, ∑ l ∈ Icc 1 Y,
        latticeMembershipIndicator Λ ![(j : ℤ), (l : ℤ)] := by
  classical
  unfold latticePositiveSquare
  rw [Finset.card_subtype]
  unfold positiveSquareIntVectors
  rw [Finset.filter_map, Finset.card_map, Finset.card_filter,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  rfl

/-- Every point of `latticePositiveSquare` has coordinates in `[0,Y]`. -/
theorem latticePositiveSquare_point_bounds
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (Y : ℕ)
    (x : Λ) (hx : x ∈ latticePositiveSquare Λ Y) (i : Fin 2) :
    0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ) := by
  have hxbox : (x : Fin 2 → ℤ) ∈ positiveSquareIntVectors Y := by
    simpa [latticePositiveSquare] using hx
  unfold positiveSquareIntVectors at hxbox
  rw [Finset.mem_map] at hxbox
  obtain ⟨jl, hjl, heq⟩ := hxbox
  have hj := Finset.mem_Icc.mp (Finset.mem_product.mp hjl).1
  have hl := Finset.mem_Icc.mp (Finset.mem_product.mp hjl).2
  have hvec : (x : Fin 2 → ℤ) = ![(jl.1 : ℤ), (jl.2 : ℤ)] := heq.symm
  fin_cases i
  · rw [hvec]
    change (0 : ℤ) ≤ (jl.1 : ℤ) ∧ (jl.1 : ℤ) ≤ (Y : ℤ)
    constructor
    · positivity
    · exact_mod_cast hj.2
  · rw [hvec]
    change (0 : ℤ) ≤ (jl.2 : ℤ) ∧ (jl.2 : ℤ) ≤ (Y : ℤ)
    constructor
    · positivity
    · exact_mod_cast hl.2

/-- Tracked lattice count specialized to every global pair-label state. -/
theorem pairState_positive_square_count_tracked
    (P : Finset ℕ) (K Y : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hf : f ∈ globalLabelPairs P K)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    ∃ c : Basis (Fin 2) ℤ (pairStateLattice P f), ∃ L : ℕ,
      L = intSupHeight2 (c 0 : Fin 2 → ℤ) ∧ 0 < L ∧
      L ≤ intSupHeight2 (c 1 : Fin 2 → ℤ) ∧
      (((((c 0 : Fin 2 → ℤ) 1).natAbs ≤
          ((c 0 : Fin 2 → ℤ) 0).natAbs ∧
          2 * ((c 1 : Fin 2 → ℤ) 0).natAbs ≤ L) ∨
       (((c 0 : Fin 2 → ℤ) 0).natAbs ≤
          ((c 0 : Fin 2 → ℤ) 1).natAbs ∧
          2 * ((c 1 : Fin 2 → ℤ) 1).natAbs ≤ L)) ∧
      ((latticePositiveSquare (pairStateLattice P f) Y).card : ℝ) ≤
        (Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ) +
          40 * ((Y : ℝ) / (L : ℝ)) + 4) := by
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hq0 : 0 < primeProduct (pairStateZeroPrimes P f) := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦
      (hprime p (Finset.mem_filter.mp hp).1).pos
  exact integral_lattice_square_count_tracked
    (pairStateLattice P f)
    (pairStateLatticeBasis P K f hf hprime hKp)
    (latticePositiveSquare (pairStateLattice P f) Y)
    (by positivity)
    (pairStateLattice_index P K f hf hprime hKp)
    (latticePositiveSquare_point_bounds (pairStateLattice P f) Y)

/-- The pieces of the tracked reduction used by the global moment sum. -/
structure PairStateCountData (P : Finset ℕ) (Y : ℕ)
    (f : ∀ _p : ↥P, ℕ × ℕ) where
  basis : Basis (Fin 2) ℤ (pairStateLattice P f)
  height : ℕ
  height_eq : height = intSupHeight2 (basis 0 : Fin 2 → ℤ)
  height_pos : 0 < height
  count_le :
    ((latticePositiveSquare (pairStateLattice P f) Y).card : ℝ) ≤
      (Y : ℝ) ^ 2 /
        ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ) +
        40 * ((Y : ℝ) / (height : ℝ)) + 4

/-- Package the existential tracked count into the data used below. -/
theorem exists_pairStateCountData
    (P : Finset ℕ) (K Y : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hf : f ∈ globalLabelPairs P K)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    Nonempty (PairStateCountData P Y f) := by
  obtain ⟨c, L, hL, hLpos, hmin, hred, hcount⟩ :=
    pairState_positive_square_count_tracked P K Y f hf hprime hKp
  exact ⟨⟨c, L, hL, hLpos, hcount⟩⟩

/-- A fixed noncomputable choice of reduced data for one valid state. -/
noncomputable def chosenPairStateCountData
    (P : Finset ℕ) (K Y : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hf : f ∈ globalLabelPairs P K)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    PairStateCountData P Y f :=
  Classical.choice (exists_pairStateCountData P K Y f hf hprime hKp)

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairStateWeights.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairStateWeights.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Product identities for one global pair-label state
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Local characterization of the both-zero set attached to a global label
state. -/
theorem mem_pairStateZeroPrimes_iff
    (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ) {p : ℕ} (hp : p ∈ P) :
    p ∈ pairStateZeroPrimes P f ↔ f ⟨p, hp⟩ = (0, 0) := by
  simp only [pairStateZeroPrimes, bothZeroLabelPrimes, Finset.mem_filter, hp,
    true_and]
  rw [globalLabelFirst_at P f hp, globalLabelSecond_at P f hp]
  constructor
  · intro h
    exact Prod.ext h.1 h.2
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The product of primes whose local label pair is zero. -/
theorem prod_pairStateZero_indicator
    (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ) :
    (∏ p : ↥P, if f p = (0, 0) then p.val else 1) =
      primeProduct (pairStateZeroPrimes P f) := by
  let g : ℕ → ℕ := fun p ↦
    if (globalLabelFirst P f p, globalLabelSecond P f p) = (0, 0)
      then p else 1
  calc
    (∏ p : ↥P, if f p = (0, 0) then p.val else 1) =
        ∏ p : ↥P, g p.val := by
      apply Fintype.prod_congr
      intro p
      simp [g, globalLabelFirst, globalLabelSecond, p.property,
        Prod.ext_iff]
    _ = ∏ p ∈ P, g p := Finset.prod_coe_sort P g
    _ = ∏ p ∈ pairStateZeroPrimes P f, p := by
      unfold pairStateZeroPrimes bothZeroLabelPrimes g
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      simp [Prod.ext_iff]
    _ = primeProduct (pairStateZeroPrimes P f) := rfl

/-- The complementary product of a constant `Z` has one factor at every
nonzero-label prime. -/
theorem prod_pairStateNonzero_constant
    (P : Finset ℕ) (f : ∀ _p : ↥P, ℕ × ℕ) (Z : ℕ) :
    (∏ p : ↥P, if f p = (0, 0) then 1 else Z) =
      Z ^ (P \ pairStateZeroPrimes P f).card := by
  let g : ℕ → ℕ := fun p ↦
    if (globalLabelFirst P f p, globalLabelSecond P f p) = (0, 0)
      then 1 else Z
  calc
    (∏ p : ↥P, if f p = (0, 0) then 1 else Z) =
        ∏ p : ↥P, g p.val := by
      apply Fintype.prod_congr
      intro p
      simp [g, globalLabelFirst, globalLabelSecond, p.property,
        Prod.ext_iff]
    _ = ∏ p ∈ P, g p := Finset.prod_coe_sort P g
    _ = ∏ p ∈ P,
        if p ∈ pairStateZeroPrimes P f then 1 else Z := by
      apply Finset.prod_congr rfl
      intro p hp
      unfold g pairStateZeroPrimes bothZeroLabelPrimes
      simp only [Finset.mem_filter, hp, true_and]
      rw [globalLabelFirst_at P f hp, globalLabelSecond_at P f hp]
      by_cases hz : f ⟨p, hp⟩ = (0, 0)
      · have hz' : (f ⟨p, hp⟩).1 = 0 ∧ (f ⟨p, hp⟩).2 = 0 :=
          ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
        simp [hz, hz']
      · have hz' : ¬((f ⟨p, hp⟩).1 = 0 ∧ (f ⟨p, hp⟩).2 = 0) := by
          intro h
          exact hz (Prod.ext h.1 h.2)
        simp [hz, hz']
    _ = ∏ _p ∈ P \ pairStateZeroPrimes P f, Z := by
      symm
      rw [show P \ pairStateZeroPrimes P f =
          P.filter (fun p ↦ p ∉ pairStateZeroPrimes P f) by
        ext p
        simp]
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      by_cases hz : p ∈ pairStateZeroPrimes P f <;> simp [hz]
    _ = Z ^ (P \ pairStateZeroPrimes P f).card := by simp

/-- The product of all prime moduli as a subtype product. -/
theorem prod_primeSubtype_eq_primeProduct (P : Finset ℕ) :
    (∏ p : ↥P, p.val) = primeProduct P := by
  simpa [primeProduct] using
    (Finset.prod_coe_sort P (fun p : ℕ ↦ p))

/-- Local unit cardinality, named to make subtype-product coercions
unambiguous. -/
def primeUnitFactor (p : ℕ) : ℕ := p - 1

/-- The product of all local unit cardinalities as a subtype product. -/
theorem prod_primeSubtype_units_eq (P : Finset ℕ) :
    (∏ p : ↥P, primeUnitFactor p.val) = primeUnitCount P := by
  unfold primeUnitCount primeUnitFactor
  exact Finset.prod_coe_sort P (fun p : ℕ ↦ p - 1)

/-- Fixed-state area coefficient equals the product of F-059's local area
factors. -/
theorem pairState_area_factor
    (P : Finset ℕ) (K : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ) :
    (pairMultiplierGlobalWeight P f : ℝ) /
        ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ) =
      ∏ p : ↥P, pairAreaLocalFactor p.val K (f p) := by
  unfold pairMultiplierGlobalWeight
  have hqR : (primeProduct P : ℝ) =
      ∏ p : ↥P, (p.val : ℝ) := by
    exact_mod_cast (prod_primeSubtype_eq_primeProduct P).symm
  have hzeroR : (primeProduct (pairStateZeroPrimes P f) : ℝ) =
      ∏ p : ↥P, (if f p = (0, 0) then (p.val : ℝ) else 1) := by
    exact_mod_cast (prod_pairStateZero_indicator P f).symm
  push_cast
  rw [hqR, hzeroR]
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold pairMultiplierLocalWeight pairAreaLocalFactor
  by_cases hz : f p = (0, 0)
  · simp [hz, pow_two]
  · simp [hz]

/-- Fixed-state normalized non-rational reciprocal coefficient equals the
product of F-059's local non-rational factors. -/
theorem pairState_nonrational_factor
    (P : Finset ℕ) (K Z : ℕ) (f : ∀ _p : ↥P, ℕ × ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hZ : 0 < Z) :
    ((pairMultiplierGlobalWeight P f : ℝ) / (primeUnitCount P : ℝ)) /
        (((primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ) *
          ((Z ^ (P \ pairStateZeroPrimes P f).card : ℕ) : ℝ)) =
      ∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p) := by
  have hphiR : (primeUnitCount P : ℝ) =
      ∏ p : ↥P, ((primeUnitFactor p.val : ℕ) : ℝ) := by
    exact_mod_cast (prod_primeSubtype_units_eq P).symm
  have hzeroR : ((primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ) =
      ∏ p : ↥P, (if f p = (0, 0) then (p.val : ℝ) else 1) := by
    exact_mod_cast (prod_pairStateZero_indicator P f).symm
  have hpowR : ((Z ^ (P \ pairStateZeroPrimes P f).card : ℕ) : ℝ) =
      ∏ p : ↥P, (if f p = (0, 0) then 1 else (Z : ℝ)) := by
    exact_mod_cast (prod_pairStateNonzero_constant P f Z).symm
  rw [hphiR, hzeroR, hpowR]
  unfold pairMultiplierGlobalWeight primeUnitFactor
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpP := p.property
  have hp2 : 2 ≤ p.val := (hprime p.val hpP).two_le
  have hp1R : (0 : ℝ) < (p.val - 1 : ℕ) := by
    exact_mod_cast (show 0 < p.val - 1 by omega)
  have hpR : (0 : ℝ) < p.val := by exact_mod_cast (hprime p.val hpP).pos
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  unfold pairMultiplierLocalWeight pairNonrationalLocalFactor
  by_cases hz : f p = (0, 0)
  · simp [hz, ne_of_gt hp1R, ne_of_gt hpR, ne_of_gt hZR]
  · simp [hz, ne_of_gt hp1R, ne_of_gt hpR, ne_of_gt hZR]
    ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairStateClassification.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairStateClassification.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Simultaneous selected reductions and rational/non-rational state split
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- Selected reduced height, extended by the harmless value one off the valid
label box. -/
noncomputable def pairStateSelectedHeight
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) : ℕ :=
  if hf : f ∈ globalLabelPairs P K then
    (chosenPairStateCountData P K Y f hf hprime hKp).height
  else 1

/-- Underlying selected first basis vector, extended by zero off the label
box. -/
noncomputable def pairStateSelectedVector
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) : Fin 2 → ℤ :=
  if hf : f ∈ globalLabelPairs P K then
    ((chosenPairStateCountData P K Y f hf hprime hKp).basis 0 : Fin 2 → ℤ)
  else 0

/-- A selected vector is rational if it lies on one of the nonzero small
label lines. -/
def pairStateSelectedRational
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) : Prop :=
  ∃ w : ℕ × ℕ, w ∈ nonzeroLabelPairs K ∧
    (w.1 : ℤ) * pairStateSelectedVector P K Y hprime hKp f 1 =
      (w.2 : ℤ) * pairStateSelectedVector P K Y hprime hKp f 0

/-- Chosen rational witness, with a default off the rational states. -/
noncomputable def pairStateRationalWitness
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if h : pairStateSelectedRational P K Y hprime hKp f then
    Classical.choose h
  else (0, 0)

/-- Rational selected states. -/
noncomputable def rationalPairStates
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    Finset (∀ _p : ↥P, ℕ × ℕ) := by
  classical
  exact (globalLabelPairs P K).filter
    (pairStateSelectedRational P K Y hprime hKp)

/-- Non-rational selected states. -/
noncomputable def nonrationalPairStates
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p) :
    Finset (∀ _p : ↥P, ℕ × ℕ) := by
  classical
  exact (globalLabelPairs P K).filter
    (fun f ↦ ¬pairStateSelectedRational P K Y hprime hKp f)

/-- On a valid state the selected height is exactly the chosen data height. -/
theorem pairStateSelectedHeight_eq
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) (hf : f ∈ globalLabelPairs P K) :
    pairStateSelectedHeight P K Y hprime hKp f =
      (chosenPairStateCountData P K Y f hf hprime hKp).height := by
  simp [pairStateSelectedHeight, hf]

/-- The selected height is positive on every valid state. -/
theorem pairStateSelectedHeight_pos
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) (hf : f ∈ globalLabelPairs P K) :
    0 < pairStateSelectedHeight P K Y hprime hKp f := by
  rw [pairStateSelectedHeight_eq P K Y hprime hKp f hf]
  exact (chosenPairStateCountData P K Y f hf hprime hKp).height_pos

/-- Selected vector and selected height agree by construction. -/
theorem pairStateSelectedHeight_eq_vector
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) (hf : f ∈ globalLabelPairs P K) :
    pairStateSelectedHeight P K Y hprime hKp f =
      intSupHeight2 (pairStateSelectedVector P K Y hprime hKp f) := by
  rw [pairStateSelectedHeight_eq P K Y hprime hKp f hf]
  simp only [pairStateSelectedVector, dif_pos hf]
  exact (chosenPairStateCountData P K Y f hf hprime hKp).height_eq

/-- The chosen state's lattice count. -/
theorem pairStateSelected_count_le
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) (hf : f ∈ globalLabelPairs P K) :
    ((latticePositiveSquare (pairStateLattice P f) Y).card : ℝ) ≤
      (Y : ℝ) ^ 2 /
        ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ) +
      40 * ((Y : ℝ) /
        (pairStateSelectedHeight P K Y hprime hKp f : ℝ)) + 4 := by
  rw [pairStateSelectedHeight_eq P K Y hprime hKp f hf]
  exact (chosenPairStateCountData P K Y f hf hprime hKp).count_le

/-- Properties of the chosen rational witness. -/
theorem pairStateRationalWitness_spec
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ)
    (hrat : pairStateSelectedRational P K Y hprime hKp f) :
    pairStateRationalWitness P K Y hprime hKp f ∈ nonzeroLabelPairs K ∧
      ((pairStateRationalWitness P K Y hprime hKp f).1 : ℤ) *
          pairStateSelectedVector P K Y hprime hKp f 1 =
        ((pairStateRationalWitness P K Y hprime hKp f).2 : ℤ) *
          pairStateSelectedVector P K Y hprime hKp f 0 := by
  unfold pairStateRationalWitness
  rw [dif_pos hrat]
  exact Classical.choose_spec hrat

/-- Non-rational selected states satisfy F-058's strong forced-factor height. -/
theorem nonrational_pairState_height
    (P : Finset ℕ) (K Y Z : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hK : 1 < K)
    (hKp : ∀ p ∈ P, K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (f : ∀ _p : ↥P, ℕ × ℕ) (hf : f ∈ globalLabelPairs P K)
    (hnon : ¬pairStateSelectedRational P K Y hprime hKp f) :
    primeProduct (pairStateZeroPrimes P f) *
        Z ^ (P \ pairStateZeroPrimes P f).card ≤
      2 * K * pairStateSelectedHeight P K Y hprime hKp f := by
  let d := chosenPairStateCountData P K Y f hf hprime hKp
  let x : pairStateLattice P f := d.basis 0
  have hbnd := globalLabel_bounds hf
  have hnorat : ∀ A < K, ∀ B < K, (A ≠ 0 ∨ B ≠ 0) →
      (A : ℤ) * (x : Fin 2 → ℤ) 1 ≠ (B : ℤ) * (x : Fin 2 → ℤ) 0 := by
    intro A hAK B hBK hAB heq
    apply hnon
    refine ⟨(A, B), ?_, ?_⟩
    · simp only [nonzeroLabelPairs, Finset.mem_erase, ne_eq,
        Finset.mem_product, Finset.mem_range]
      refine ⟨?_, hAK, hBK⟩
      intro hz
      have hz' : A = 0 ∧ B = 0 :=
        ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
      exact hAB.elim (fun h ↦ h hz'.1) (fun h ↦ h hz'.2)
    · simpa [pairStateSelectedVector, hf, d, x] using heq
  have hheight := forced_pair_lattice_quotient_nonrational_height
    P (pairStateZeroPrimes P f) (globalLabelFirst P f)
      (globalLabelSecond P f) (Finset.filter_subset _ _) (by rfl)
      hprime hK hbnd.1 hbnd.2 hlarge x hnorat
  rw [pairStateSelectedHeight_eq P K Y hprime hKp f hf]
  rw [(chosenPairStateCountData P K Y f hf hprime hKp).height_eq]
  simpa [d, x] using hheight

/-- Rational selected states satisfy F-060's local compatible-label condition. -/
theorem rational_pairState_local_compatible
    (P : Finset ℕ) (K Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hKp : ∀ p ∈ P, K < p)
    (hK2p : ∀ p ∈ P, K * K < p)
    (f : ∀ _p : ↥P, ℕ × ℕ) (hf : f ∈ globalLabelPairs P K)
    (hrat : pairStateSelectedRational P K Y hprime hKp f)
    (p : ↥P) (hpL : ¬p.val ∣
      pairStateSelectedHeight P K Y hprime hKp f) :
    f p ∈ compatibleRatioLabels K
      (pairStateRationalWitness P K Y hprime hKp f).1
      (pairStateRationalWitness P K Y hprime hKp f).2 := by
  let d := chosenPairStateCountData P K Y f hf hprime hKp
  let x : pairStateLattice P f := d.basis 0
  let w := pairStateRationalWitness P K Y hprime hKp f
  have hwspec := pairStateRationalWitness_spec P K Y hprime hKp f hrat
  have hwmem := hwspec.1
  have hwdata : w.1 < K ∧ w.2 < K ∧ (w.1 ≠ 0 ∨ w.2 ≠ 0) := by
    have hm := Finset.mem_erase.mp hwmem
    have hrange := Finset.mem_product.mp hm.2
    refine ⟨Finset.mem_range.mp hrange.1, Finset.mem_range.mp hrange.2, ?_⟩
    by_contra hz
    push Not at hz
    exact hm.1 (Prod.ext hz.1 hz.2)
  have hbnd := globalLabel_bounds hf
  have hratx : (w.1 : ℤ) * (x : Fin 2 → ℤ) 1 =
      (w.2 : ℤ) * (x : Fin 2 → ℤ) 0 := by
    simpa [pairStateSelectedVector, hf, d, x, w] using hwspec.2
  have hLx : pairStateSelectedHeight P K Y hprime hKp f =
      intSupHeight2 (x : Fin 2 → ℤ) := by
    rw [pairStateSelectedHeight_eq P K Y hprime hKp f hf]
    exact d.height_eq
  have hcompat := rational_lattice_vector_forces_compatible_label
    P (pairStateZeroPrimes P f) (globalLabelFirst P f)
      (globalLabelSecond P f) (Finset.filter_subset _ _) (by rfl)
      hprime hbnd.1 hbnd.2 (hK2p p.val p.property) p.property x hLx
      hwdata.1 hwdata.2.1 hwdata.2.2 hratx hpL
  simpa [globalLabelFirst, globalLabelSecond, p.property, w] using hcompat

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairLatticeMomentBound.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairLatticeMomentBound.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Origin-ignored pair-lattice second-moment bound
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Real weighted sum of positive-square lattice counts over all global label
pairs. -/
noncomputable def pairLatticeWeightedSquareSum
    (P : Finset ℕ) (K Y : ℕ) : ℝ :=
  ∑ f ∈ globalLabelPairs P K,
    (pairMultiplierGlobalWeight P f : ℝ) *
      ((latticePositiveSquare (pairStateLattice P f) Y).card : ℝ)

/-- The weighted leading area terms sum exactly to F-059's corrected square
of the first-moment density. -/
theorem normalized_pairState_area_sum_eq
    (P : Finset ℕ) (K Y : ℕ) (hK : 0 < K)
    (hprime : ∀ p ∈ P, p.Prime) :
    (∑ f ∈ globalLabelPairs P K,
      (pairMultiplierGlobalWeight P f : ℝ) *
        ((Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ))) /
        (primeUnitCount P : ℝ) =
      (Y : ℝ) ^ 2 *
        ((((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
          ∏ p ∈ P,
            (1 + ((K * K - 1 : ℕ) : ℝ) /
              (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) := by
  rw [Finset.sum_div]
  calc
    (∑ f ∈ globalLabelPairs P K,
      ((pairMultiplierGlobalWeight P f : ℝ) *
        ((Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ))) /
        (primeUnitCount P : ℝ)) =
      (Y : ℝ) ^ 2 *
        ((∑ f ∈ globalLabelPairs P K,
          ∏ p : ↥P, pairAreaLocalFactor p.val K (f p)) /
          (primeUnitCount P : ℝ)) := by
      rw [show (Y : ℝ) ^ 2 *
          ((∑ f ∈ globalLabelPairs P K,
            ∏ p : ↥P, pairAreaLocalFactor p.val K (f p)) /
            (primeUnitCount P : ℝ)) =
          ((Y : ℝ) ^ 2 *
            (∑ f ∈ globalLabelPairs P K,
              ∏ p : ↥P, pairAreaLocalFactor p.val K (f p))) /
            (primeUnitCount P : ℝ) by ring]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro f hf
      rw [← pairState_area_factor P K f]
      ring
    _ = (Y : ℝ) ^ 2 *
        ((((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
          ∏ p ∈ P,
            (1 + ((K * K - 1 : ℕ) : ℝ) /
              (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) := by
      rw [normalized_global_area_label_sum_eq P K hK hprime]

/-- Rational selected-vector boundaries are bounded by F-035 and the
constant Euler correction. -/
theorem normalized_rational_pairState_boundary_le
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hZ2p : ∀ p ∈ P, Z * Z ≤ p) :
    (∑ f ∈ rationalPairStates P K Y hprime hKp,
      (pairMultiplierGlobalWeight P f : ℝ) *
        (40 * ((Y : ℝ) /
          (pairStateSelectedHeight P K Y hprime hKp f : ℝ)))) /
        (primeUnitCount P : ℝ) ≤
      40 * (K * K - 1 : ℕ) *
        ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) +
      40 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
  classical
  let S := rationalPairStates P K Y hprime hKp
  let height := pairStateSelectedHeight P K Y hprime hKp
  let witness := pairStateRationalWitness P K Y hprime hKp
  have hS : S ⊆ globalLabelPairs P K := by
    intro f hf
    exact (Finset.mem_filter.mp hf).1
  have hrat : ∀ f ∈ S,
      pairStateSelectedRational P K Y hprime hKp f := by
    intro f hf
    exact (Finset.mem_filter.mp hf).2
  have hheight : ∀ f ∈ S, 0 < height f := by
    intro f hf
    exact pairStateSelectedHeight_pos P K Y hprime hKp f (hS hf)
  have hwitness : ∀ f ∈ S, witness f ∈ nonzeroLabelPairs K := by
    intro f hf
    exact (pairStateRationalWitness_spec P K Y hprime hKp f (hrat f hf)).1
  have hcompat : ∀ f ∈ S, ∀ p : ↥P, ¬p.val ∣ height f →
      f p ∈ compatibleRatioLabels K (witness f).1 (witness f).2 := by
    intro f hf p hpL
    exact rational_pairState_local_compatible P K Y hprime hKp hK2p
      f (hS hf) (hrat f hf) p hpL
  have hraw := rational_real_boundary_le P K Y (by omega) hprime
    S height witness hS hheight hwitness hcompat
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have hp2 := (hprime p hp).two_le
        omega)
  have hmoment := normalized_rationalBoundaryMoment_le P K (K - 1) Y
    (by omega) hprime hKp (by omega)
  have hconstBase := normalized_pairMultiplierWeight_subset_le P K
    (by omega) hprime S hS
  have hconstCorr := global_constant_label_sum_le P K Z
    (by omega) hZ hprime hZ2p
  have hconst :
      (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ)) /
          (primeUnitCount P : ℝ) ≤
        ∏ _p ∈ P,
          (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
            ((Z * Z : ℕ) : ℝ)) := hconstBase.trans (by
      rw [← global_constant_label_sum_eq P K (by omega)]
      exact hconstCorr)
  have hdiv := (div_le_div_iff_of_pos_right hphi).mpr hraw
  change
    (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) *
      (40 * ((Y : ℝ) / (height f : ℝ)))) /
        (primeUnitCount P : ℝ) ≤ _
  calc
    (∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ) *
      (40 * ((Y : ℝ) / (height f : ℝ)))) /
        (primeUnitCount P : ℝ) ≤
      (40 * (K * K - 1 : ℕ) *
          (rationalBoundaryMoment P K (K - 1) Y : ℝ) +
        40 * ∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ)) /
          (primeUnitCount P : ℝ) := hdiv
    _ = 40 * (K * K - 1 : ℕ) *
          ((rationalBoundaryMoment P K (K - 1) Y : ℝ) /
            (primeUnitCount P : ℝ)) +
        40 * ((∑ f ∈ S, (pairMultiplierGlobalWeight P f : ℝ)) /
          (primeUnitCount P : ℝ)) := by ring
    _ ≤ 40 * (K * K - 1 : ℕ) *
        ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) +
      40 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
      gcongr

/-- Non-rational selected-vector boundaries retain the decisive reciprocal
prime product after summing every label state. -/
theorem normalized_nonrational_pairState_boundary_le
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) :
    (∑ f ∈ nonrationalPairStates P K Y hprime hKp,
      (pairMultiplierGlobalWeight P f : ℝ) *
        (40 * ((Y : ℝ) /
          (pairStateSelectedHeight P K Y hprime hKp f : ℝ)))) /
        (primeUnitCount P : ℝ) ≤
      80 * (K : ℝ) * (Y : ℝ) *
        ((1 / (primeProduct P : ℝ)) *
          ∏ _p ∈ P,
            (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ))) := by
  classical
  let S := nonrationalPairStates P K Y hprime hKp
  let height := pairStateSelectedHeight P K Y hprime hKp
  have hS : S ⊆ globalLabelPairs P K := by
    intro f hf
    exact (Finset.mem_filter.mp hf).1
  have hnon : ∀ f ∈ S,
      ¬pairStateSelectedRational P K Y hprime hKp f := by
    intro f hf
    exact (Finset.mem_filter.mp hf).2
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have hp2 := (hprime p hp).two_le
        omega)
  have hterm : ∀ f ∈ S,
      ((pairMultiplierGlobalWeight P f : ℝ) *
        (40 * ((Y : ℝ) / (height f : ℝ)))) /
          (primeUnitCount P : ℝ) ≤
        80 * (K : ℝ) * (Y : ℝ) *
          (∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) := by
    intro f hf
    have hfG := hS hf
    let E := primeProduct (pairStateZeroPrimes P f) *
      Z ^ (P \ pairStateZeroPrimes P f).card
    have hE : E ≤ 2 * K * height f :=
      nonrational_pairState_height P K Y Z hprime hK hKp hlarge
        f hfG (hnon f hf)
    have hEpos : 0 < E := by
      dsimp [E]
      apply Nat.mul_pos
      · unfold primeProduct
        exact Finset.prod_pos fun p hp ↦
          (hprime p (Finset.mem_filter.mp hp).1).pos
      · exact pow_pos (Nat.zero_lt_of_lt hZ) _
    have hLpos : 0 < height f :=
      pairStateSelectedHeight_pos P K Y hprime hKp f hfG
    have hER : (0 : ℝ) < E := by exact_mod_cast hEpos
    have hLR : (0 : ℝ) < height f := by exact_mod_cast hLpos
    have hheightR : (E : ℝ) ≤ 2 * (K : ℝ) * (height f : ℝ) := by
      exact_mod_cast hE
    have hboundary :
        (40 : ℝ) * ((Y : ℝ) / (height f : ℝ)) ≤
          80 * (K : ℝ) * (Y : ℝ) / (E : ℝ) := by
      rw [show (40 : ℝ) * ((Y : ℝ) / (height f : ℝ)) =
          (40 * (Y : ℝ)) / (height f : ℝ) by ring,
        show (80 : ℝ) * (K : ℝ) * (Y : ℝ) / (E : ℝ) =
          (80 * (K : ℝ) * (Y : ℝ)) / (E : ℝ) by ring]
      apply (div_le_div_iff₀ hLR hER).mpr
      have hY0 : (0 : ℝ) ≤ Y := by positivity
      nlinarith
    have hwphi : 0 ≤
        (pairMultiplierGlobalWeight P f : ℝ) /
          (primeUnitCount P : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hboundary hwphi
    have hfactor := pairState_nonrational_factor P K Z f hprime
      (Nat.zero_lt_of_lt hZ)
    have hcastE : (E : ℝ) =
        (primeProduct (pairStateZeroPrimes P f) : ℝ) *
          ((Z ^ (P \ pairStateZeroPrimes P f).card : ℕ) : ℝ) := by
      dsimp [E]
      push_cast
      rfl
    rw [← hcastE] at hfactor
    change ((pairMultiplierGlobalWeight P f : ℝ) *
        (40 * ((Y : ℝ) / (height f : ℝ)))) /
          (primeUnitCount P : ℝ) ≤ _
    calc
      ((pairMultiplierGlobalWeight P f : ℝ) *
        (40 * ((Y : ℝ) / (height f : ℝ)))) /
          (primeUnitCount P : ℝ) =
        ((pairMultiplierGlobalWeight P f : ℝ) /
          (primeUnitCount P : ℝ)) *
          (40 * ((Y : ℝ) / (height f : ℝ))) := by ring
      _ ≤ ((pairMultiplierGlobalWeight P f : ℝ) /
          (primeUnitCount P : ℝ)) *
          (80 * (K : ℝ) * (Y : ℝ) / (E : ℝ)) := hmul
      _ = 80 * (K : ℝ) * (Y : ℝ) *
          (∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) := by
        rw [← hfactor]
        ring
  rw [Finset.sum_div]
  calc
    (∑ f ∈ S, ((pairMultiplierGlobalWeight P f : ℝ) *
      (40 * ((Y : ℝ) / (height f : ℝ)))) /
        (primeUnitCount P : ℝ)) ≤
      ∑ f ∈ S, 80 * (K : ℝ) * (Y : ℝ) *
        (∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) :=
      Finset.sum_le_sum hterm
    _ = 80 * (K : ℝ) * (Y : ℝ) *
        (∑ f ∈ S,
          ∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) := by
      rw [Finset.mul_sum]
    _ ≤ 80 * (K : ℝ) * (Y : ℝ) *
        (∑ f ∈ globalLabelPairs P K,
          ∏ p : ↥P, pairNonrationalLocalFactor p.val K Z (f p)) := by
      gcongr
      intro f hf hnot
      apply Finset.prod_nonneg
      intro p hp
      unfold pairNonrationalLocalFactor
      split_ifs <;> positivity
    _ ≤ 80 * (K : ℝ) * (Y : ℝ) *
        ((1 / (primeProduct P : ℝ)) *
          ∏ _p ∈ P,
            (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ))) := by
      gcongr
      exact global_nonrational_label_sum_le P K Z (by omega) hZ
        hprime hZp

/-- The additive `+4` lattice errors sum to at most four copies of the
constant Euler correction. -/
theorem normalized_pairState_constant_le
    (P : Finset ℕ) (K Z : ℕ) (hK : 0 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime) (hZ2p : ∀ p ∈ P, Z * Z ≤ p) :
    (4 * ∑ f ∈ globalLabelPairs P K,
      (pairMultiplierGlobalWeight P f : ℝ)) /
        (primeUnitCount P : ℝ) ≤
      4 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
  have hbase := normalized_pairMultiplierWeight_subset_le P K hK hprime
    (globalLabelPairs P K) (by exact fun _ h ↦ h)
  have hcorr := global_constant_label_sum_le P K Z hK hZ hprime hZ2p
  have htotal :
      (∑ f ∈ globalLabelPairs P K,
        (pairMultiplierGlobalWeight P f : ℝ)) /
          (primeUnitCount P : ℝ) ≤
        ∏ _p ∈ P,
          (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
            ((Z * Z : ℕ) : ℝ)) := hbase.trans (by
      rw [← global_constant_label_sum_eq P K hK]
      exact hcorr)
  calc
    (4 * ∑ f ∈ globalLabelPairs P K,
      (pairMultiplierGlobalWeight P f : ℝ)) /
        (primeUnitCount P : ℝ) =
      4 * ((∑ f ∈ globalLabelPairs P K,
        (pairMultiplierGlobalWeight P f : ℝ)) /
          (primeUnitCount P : ℝ)) := by ring
    _ ≤ 4 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htotal (by norm_num)

/-- Complete origin-ignored pair-lattice square bound.  The only change from
an exactly cancelled second moment is the explicit area Euler correction. -/
theorem normalized_pairLatticeWeightedSquareSum_le
    (P : Finset ℕ) (K Y Z : ℕ) (hK : 1 < K) (hZ : 1 ≤ Z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hKp : ∀ p ∈ P, K < p) (hK2p : ∀ p ∈ P, K * K < p)
    (hlarge : ∀ p ∈ P, Z ^ (K * K) ≤ p)
    (hZp : ∀ p ∈ P, Z ≤ p) (hZ2p : ∀ p ∈ P, Z * Z ≤ p) :
    pairLatticeWeightedSquareSum P K Y /
        (primeUnitCount P : ℝ) ≤
      (Y : ℝ) ^ 2 *
        ((((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
          ∏ p ∈ P,
            (1 + ((K * K - 1 : ℕ) : ℝ) /
              (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) +
      40 * (K * K - 1 : ℕ) *
        ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) +
      80 * (K : ℝ) * (Y : ℝ) *
        ((1 / (primeProduct P : ℝ)) *
          ∏ _p ∈ P,
            (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ))) +
      44 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
  classical
  let G := globalLabelPairs P K
  let rat := pairStateSelectedRational P K Y hprime hKp
  let height := pairStateSelectedHeight P K Y hprime hKp
  let areaRaw : ℝ := ∑ f ∈ G,
    (pairMultiplierGlobalWeight P f : ℝ) *
      ((Y : ℝ) ^ 2 /
        ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ))
  let boundaryRaw : ℝ := ∑ f ∈ G,
    (pairMultiplierGlobalWeight P f : ℝ) *
      (40 * ((Y : ℝ) / (height f : ℝ)))
  let weightRaw : ℝ := ∑ f ∈ G, (pairMultiplierGlobalWeight P f : ℝ)
  have hphi : (0 : ℝ) < primeUnitCount P := by
    exact_mod_cast (show 0 < primeUnitCount P by
      unfold primeUnitCount
      exact Finset.prod_pos fun p hp ↦ by
        have hp2 := (hprime p hp).two_le
        omega)
  have hraw : pairLatticeWeightedSquareSum P K Y ≤
      areaRaw + boundaryRaw + 4 * weightRaw := by
    unfold pairLatticeWeightedSquareSum areaRaw boundaryRaw weightRaw G height
    calc
      (∑ f ∈ globalLabelPairs P K,
        (pairMultiplierGlobalWeight P f : ℝ) *
          ((latticePositiveSquare (pairStateLattice P f) Y).card : ℝ)) ≤
        ∑ f ∈ globalLabelPairs P K,
          (pairMultiplierGlobalWeight P f : ℝ) *
            (((Y : ℝ) ^ 2 /
              ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ)) +
             40 * ((Y : ℝ) /
              (pairStateSelectedHeight P K Y hprime hKp f : ℝ)) + 4) := by
          apply Finset.sum_le_sum
          intro f hf
          exact mul_le_mul_of_nonneg_left
            (pairStateSelected_count_le P K Y hprime hKp f hf)
            (by positivity)
      _ = (∑ f ∈ globalLabelPairs P K,
          (pairMultiplierGlobalWeight P f : ℝ) *
            ((Y : ℝ) ^ 2 /
              ((primeProduct P * primeProduct (pairStateZeroPrimes P f) : ℕ) : ℝ))) +
          (∑ f ∈ globalLabelPairs P K,
            (pairMultiplierGlobalWeight P f : ℝ) *
              (40 * ((Y : ℝ) /
                (pairStateSelectedHeight P K Y hprime hKp f : ℝ)))) +
          4 * ∑ f ∈ globalLabelPairs P K,
            (pairMultiplierGlobalWeight P f : ℝ) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f hf
        ring
  have hdiv := (div_le_div_iff_of_pos_right hphi).mpr hraw
  have hboundarySplit : boundaryRaw /
      (primeUnitCount P : ℝ) =
      (∑ f ∈ rationalPairStates P K Y hprime hKp,
        (pairMultiplierGlobalWeight P f : ℝ) *
          (40 * ((Y : ℝ) / (height f : ℝ)))) /
          (primeUnitCount P : ℝ) +
      (∑ f ∈ nonrationalPairStates P K Y hprime hKp,
        (pairMultiplierGlobalWeight P f : ℝ) *
          (40 * ((Y : ℝ) / (height f : ℝ)))) /
          (primeUnitCount P : ℝ) := by
    unfold boundaryRaw G rationalPairStates nonrationalPairStates
    rw [← Finset.sum_filter_add_sum_filter_not
      (globalLabelPairs P K) rat (fun f ↦
        (pairMultiplierGlobalWeight P f : ℝ) *
          (40 * ((Y : ℝ) / (height f : ℝ))))]
    ring
  have harea := normalized_pairState_area_sum_eq P K Y (by omega) hprime
  have hrat := normalized_rational_pairState_boundary_le P K Y Z hK hZ
    hprime hKp hK2p hZ2p
  have hnon := normalized_nonrational_pairState_boundary_le P K Y Z hK hZ
    hprime hKp hlarge hZp
  have hconst := normalized_pairState_constant_le P K Z (by omega) hZ
    hprime hZ2p
  calc
    pairLatticeWeightedSquareSum P K Y /
        (primeUnitCount P : ℝ) ≤
      (areaRaw + boundaryRaw + 4 * weightRaw) /
        (primeUnitCount P : ℝ) := hdiv
    _ = areaRaw / (primeUnitCount P : ℝ) +
        boundaryRaw / (primeUnitCount P : ℝ) +
        (4 * weightRaw) / (primeUnitCount P : ℝ) := by ring
    _ = areaRaw / (primeUnitCount P : ℝ) +
        ((∑ f ∈ rationalPairStates P K Y hprime hKp,
          (pairMultiplierGlobalWeight P f : ℝ) *
            (40 * ((Y : ℝ) / (height f : ℝ)))) /
            (primeUnitCount P : ℝ) +
         (∑ f ∈ nonrationalPairStates P K Y hprime hKp,
          (pairMultiplierGlobalWeight P f : ℝ) *
            (40 * ((Y : ℝ) / (height f : ℝ)))) /
            (primeUnitCount P : ℝ)) +
        (4 * weightRaw) / (primeUnitCount P : ℝ) := by rw [hboundarySplit]
    _ ≤ (Y : ℝ) ^ 2 *
        ((((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
          ∏ p ∈ P,
            (1 + ((K * K - 1 : ℕ) : ℝ) /
              (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) +
      (40 * (K * K - 1 : ℕ) *
        ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) +
       40 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ))) +
      (80 * (K : ℝ) * (Y : ℝ) *
        ((1 / (primeProduct P : ℝ)) *
          ∏ _p ∈ P,
            (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ)))) +
      4 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by
      dsimp [areaRaw, weightRaw, G, height] at harea hconst ⊢
      rw [harea]
      nlinarith [hrat, hnon, hconst]
    _ = (Y : ℝ) ^ 2 *
        ((((K * K) ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) ^ 2 *
          ∏ p ∈ P,
            (1 + ((K * K - 1 : ℕ) : ℝ) /
              (((K * K : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)))) +
      40 * (K * K - 1 : ℕ) *
        ((Y : ℝ) * ((K ^ P.card : ℕ) : ℝ) /
          (primeProduct P : ℝ) *
          ∏ p ∈ P,
            (1 + (2 * (K * K - 1 : ℕ) : ℝ) /
              ((K : ℝ) * ((p : ℝ) - 1)))) +
      80 * (K : ℝ) * (Y : ℝ) *
        ((1 / (primeProduct P : ℝ)) *
          ∏ _p ∈ P,
            (1 + 4 * ((K * K - 1 : ℕ) : ℝ) / (Z : ℝ))) +
      44 * ∏ _p ∈ P,
        (1 + 4 * ((K * K - 1 : ℕ) : ℝ) /
          ((Z * Z : ℕ) : ℝ)) := by ring

end OpenProofs.Lib.P394Imported
end
