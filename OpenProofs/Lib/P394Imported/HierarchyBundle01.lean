import OpenProofs.Lib.P394Imported.FirstQuestionBundle
import Mathlib
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! MIT-licensed consecutive-product hierarchy; dependency-ordered source sections.
See the import provenance and license. -/

/- Source unit: ZModPiCRT.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ZModPiCRT.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Surjectivity of simultaneous reduction at a finite prime set
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- Simultaneous integer reduction into a finite product of `ZMod p`. -/
def zmodPiLinear (P : Finset ℕ) :
    ℤ →ₗ[ℤ] (∀ p : {p // p ∈ P}, ZMod p.val) where
  toFun := fun z p ↦ (z : ZMod p.val)
  map_add' x y := by ext p; simp
  map_smul' n x := by ext p; simp [smul_eq_mul]

@[simp] theorem zmodPiLinear_apply (P : Finset ℕ) (z : ℤ)
    (p : {p // p ∈ P}) : zmodPiLinear P z p = (z : ZMod p.val) := rfl

/-- CRT: simultaneous reduction at distinct primes is surjective. -/
theorem zmodPiLinear_surjective (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) : Function.Surjective (zmodPiLinear P) := by
  classical
  intro y
  let I := {p // p ∈ P}
  let a : I → ℕ := fun p ↦ (y p).val
  let s : I → ℕ := fun p ↦ p.1
  have hs : ∀ p ∈ (Finset.univ : Finset I), s p ≠ 0 := by
    intro p hp
    exact (hprime p.1 p.2).ne_zero
  have hpair : Set.Pairwise (↑(Finset.univ : Finset I))
      (Function.onFun Nat.Coprime s) := by
    intro p hp q hq hpq
    apply (Nat.coprime_primes (hprime p.1 p.2) (hprime q.1 q.2)).mpr
    intro heq
    apply hpq
    exact Subtype.ext heq
  let k := Nat.chineseRemainderOfFinset a s Finset.univ hs hpair
  refine ⟨(k : ℤ), ?_⟩
  funext p
  letI : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
  change ((k : ℤ) : ZMod p.val) = y p
  rw [show ((k : ℤ) : ZMod p.val) = ((k : ℕ) : ZMod p.val) by norm_num,
    ← ZMod.natCast_zmod_val (y p)]
  exact (ZMod.natCast_eq_natCast_iff k (y p).val p.1).mpr (k.prop p (Finset.mem_univ p))

end OpenProofs.Lib.P394Imported
end

/- Source unit: FiniteIndexBasis.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/FiniteIndexBasis.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# A canonical two-element basis for a finite-index submodule of `ℤ²`
-/

open Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- A finite-index submodule of `ℤ²` has a two-element integer basis. -/
noncomputable def finiteIndexBasis (Λ : Submodule ℤ (Fin 2 → ℤ))
    [Finite ((Fin 2 → ℤ) ⧸ Λ)] : Basis (Fin 2) ℤ Λ := by
  have hrank : Module.finrank ℤ Λ = Module.finrank ℤ (Fin 2 → ℤ) :=
    (Submodule.finiteQuotient_iff Λ).mp inferInstance
  let b := Module.Free.chooseBasis ℤ Λ
  let e : Module.Free.ChooseBasisIndex ℤ Λ ≃ Fin 2 := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_chooseBasisIndex, hrank,
      finrank_fintype_fun_eq_card])
  exact b.reindex e

/-- Explicit existence form, convenient when the finite quotient instance is
available only locally. -/
theorem exists_fin_two_basis_of_finite_quotient
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (hfin : Finite ((Fin 2 → ℤ) ⧸ Λ)) :
    Nonempty (Basis (Fin 2) ℤ Λ) := by
  letI := hfin
  exact ⟨finiteIndexBasis Λ⟩

end OpenProofs.Lib.P394Imported
end

/- Source unit: FiniteKernelLattice.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/FiniteKernelLattice.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Finite-index kernel lattices from surjective residue maps
-/

open Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- A surjective integer-linear map to a finite module identifies the quotient
by its kernel with the target, hence their natural cardinalities agree. -/
theorem kernel_quotient_natCard_eq
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (f : (Fin 2 → ℤ) →ₗ[ℤ] M) (hf : Function.Surjective f) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.ker f) = Nat.card M := by
  exact Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv

/-- The quotient by such a kernel is finite. -/
theorem finite_quotient_kernel_of_finite_surjective
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (f : (Fin 2 → ℤ) →ₗ[ℤ] M) (hf : Function.Surjective f) :
    Finite ((Fin 2 → ℤ) ⧸ LinearMap.ker f) := by
  exact Finite.of_equiv M (f.quotKerEquivOfSurjective hf).toEquiv.symm

/-- Consequently every surjective finite residue map supplies a two-element
integer basis of its kernel lattice. -/
noncomputable def kernelFinTwoBasis
    {M : Type*} [AddCommGroup M] [Module ℤ M] [Finite M]
    (f : (Fin 2 → ℤ) →ₗ[ℤ] M) (hf : Function.Surjective f) :
    Basis (Fin 2) ℤ (LinearMap.ker f) := by
  letI : Finite ((Fin 2 → ℤ) ⧸ LinearMap.ker f) :=
    finite_quotient_kernel_of_finite_surjective f hf
  exact finiteIndexBasis (LinearMap.ker f)

end OpenProofs.Lib.P394Imported
end

/- Source unit: RootBoxFirstMoment.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/RootBoxFirstMoment.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# The exact first moment of a general CRT root box

For distinct primes larger than `K`, a fixed multiplier `j` has `p-1` local
unit multipliers when `p ∣ j`, and `K-1` otherwise.  This file proves the
arithmetic first-moment identity obtained by multiplying those local counts,
and the sharp discrepancy interval of length one after normalization.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

variable {α : Type*}

/-- Product of the local numbers of admissible unit multipliers. -/
def rootBoxLocalWeight (P : Finset ℕ) (K j : ℕ) : ℕ :=
  ∏ p ∈ P, if p ∣ j then p - 1 else K - 1

/-- The unnormalized first moment up to `Y`. -/
def rootBoxFirstMoment (P : Finset ℕ) (K Y : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 Y, rootBoxLocalWeight P K j

/-- Coefficient associated with a set of primes forced to divide `j`. -/
def rootBoxSubsetCoeff (P : Finset ℕ) (K : ℕ) (T : Finset ℕ) : ℕ :=
  (∏ p ∈ T, (p - K)) * (K - 1) ^ (P \ T).card

/-- The product of a finite set of distinct primes divides `j` exactly when
all of its factors divide `j`. -/
theorem primeProduct_dvd_iff_all_dvd (T : Finset ℕ)
    (hprime : ∀ p ∈ T, p.Prime) (j : ℕ) :
    primeProduct T ∣ j ↔ ∀ p ∈ T, p ∣ j := by
  induction T using Finset.induction_on with
  | empty => simp [primeProduct]
  | @insert p T hpT ih =>
      have hp : p.Prime := hprime p (Finset.mem_insert_self p T)
      have hTprime : ∀ r ∈ T, r.Prime := by
        intro r hr
        exact hprime r (Finset.mem_insert_of_mem hr)
      have hcop : p.Coprime (primeProduct T) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdiv
        rw [primeProduct] at hdiv
        obtain ⟨r, hr, hpr⟩ :=
          (_root_.Prime.dvd_finsetProd_iff hp.prime (fun r : ℕ ↦ r)).mp hdiv
        exact hpT (((Nat.prime_dvd_prime_iff_eq hp (hTprime r hr)).mp hpr) ▸ hr)
      rw [primeProduct_insert hpT]
      constructor
      · intro hd r hr
        rcases Finset.mem_insert.mp hr with hpr | hrT
        · subst r
          exact dvd_trans (dvd_mul_right p (primeProduct T)) hd
        · exact dvd_trans (dvd_mul_of_dvd_right
            (Finset.dvd_prod_of_mem (fun z : ℕ ↦ z) hrT) p) hd
      · intro hall
        apply hcop.mul_dvd_of_dvd_of_dvd
        · exact hall p (Finset.mem_insert_self p T)
        · apply (ih hTprime).mpr
          intro r hr
          exact hall r (Finset.mem_insert_of_mem hr)

/-- There are exactly `Y / d` positive multiples of a positive `d` not
exceeding `Y`. -/
theorem card_Icc_filter_dvd {d Y : ℕ} (hd : 0 < d) :
    ((Icc 1 Y).filter (fun j ↦ d ∣ j)).card = Y / d := by
  let s := (Icc 1 Y).filter (fun j ↦ d ∣ j)
  let u := Icc 1 (Y / d)
  have hucard : u.card = Y / d := by
    simp [u, Nat.card_Icc]
  rw [← hucard]
  change s.card = u.card
  apply Finset.card_bij (fun j _ ↦ j / d)
  · intro j hj
    have hjs := Finset.mem_filter.mp hj
    have hjI := Finset.mem_Icc.mp hjs.1
    have hjd := hjs.2
    apply Finset.mem_Icc.mpr
    constructor
    · obtain ⟨a, rfl⟩ := hjd
      have ha : 0 < a := Nat.pos_of_mul_pos_left hjI.1
      rw [Nat.mul_div_cancel_left a hd]
      omega
    · exact Nat.div_le_div_right hjI.2
  · intro a ha b hb hab
    have had := (Finset.mem_filter.mp ha).2
    have hbd := (Finset.mem_filter.mp hb).2
    calc
      a = a / d * d := (Nat.div_mul_cancel had).symm
      _ = b / d * d := by rw [hab]
      _ = b := Nat.div_mul_cancel hbd
  · intro a ha
    have haI := Finset.mem_Icc.mp ha
    refine ⟨d * a, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        constructor
        · exact Nat.mul_pos hd haI.1
        · have := (Nat.le_div_iff_mul_le hd).mp haI.2
          simpa [Nat.mul_comm] using this
      · exact dvd_mul_right d a
    · simp [hd]

/-- Exact positive-multiple indicator sum. -/
theorem sum_Icc_dvd_indicator {d Y : ℕ} (hd : 0 < d) :
    (∑ j ∈ Icc 1 Y, if d ∣ j then 1 else 0) = Y / d := by
  rw [← card_Icc_filter_dvd hd]
  exact (Finset.card_filter (fun j ↦ d ∣ j) (Icc 1 Y)).symm

/-- Pointwise subset expansion of the local CRT weight. -/
theorem rootBoxLocalWeight_subset_expansion (P : Finset ℕ) (K j : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, K ≤ p) :
    rootBoxLocalWeight P K j =
      ∑ T ∈ P.powerset,
        rootBoxSubsetCoeff P K T * (if primeProduct T ∣ j then 1 else 0) := by
  classical
  unfold rootBoxLocalWeight
  calc
    (∏ p ∈ P, if p ∣ j then p - 1 else K - 1) =
        ∏ p ∈ P, ((if p ∣ j then p - K else 0) + (K - 1)) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpK : K ≤ p := hlarge p hp
          by_cases hpd : p ∣ j
          · simp only [hpd, if_true]
            omega
          · simp [hpd]
    _ = ∑ T ∈ P.powerset,
          (∏ p ∈ T, if p ∣ j then p - K else 0) *
            ∏ _p ∈ P \ T, (K - 1) := by
          exact Finset.prod_add (fun p ↦ if p ∣ j then p - K else 0)
            (fun _p ↦ K - 1) P
    _ = ∑ T ∈ P.powerset,
          rootBoxSubsetCoeff P K T * (if primeProduct T ∣ j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro T hTP
          have hTsub : T ⊆ P := Finset.mem_powerset.mp hTP
          simp only [Finset.prod_const]
          unfold rootBoxSubsetCoeff
          have hTprime : ∀ p ∈ T, p.Prime :=
            fun p hp ↦ hprime p (hTsub hp)
          by_cases hdiv : primeProduct T ∣ j
          · have hall : ∀ p ∈ T, p ∣ j :=
              (primeProduct_dvd_iff_all_dvd T hTprime j).mp hdiv
            have hprod :
                (∏ p ∈ T, if p ∣ j then p - K else 0) =
                  ∏ p ∈ T, (p - K) := by
              apply Finset.prod_congr rfl
              intro p hp
              simp [hall p hp]
            rw [hprod]
            simp [hdiv, mul_assoc]
          · have hnotall : ¬ ∀ p ∈ T, p ∣ j := by
              intro hall
              exact hdiv ((primeProduct_dvd_iff_all_dvd T hTprime j).mpr hall)
            push_neg at hnotall
            obtain ⟨p, hpT, hpnd⟩ := hnotall
            have hzero :
                (∏ p ∈ T, if p ∣ j then p - K else 0) = 0 := by
              apply Finset.prod_eq_zero hpT
              simp [hpnd]
            rw [hzero]
            simp [hdiv]

/-- Exact divisor-sum formula for the first moment. -/
theorem rootBoxFirstMoment_subset_expansion (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p) :
    rootBoxFirstMoment P K Y =
      ∑ T ∈ P.powerset, rootBoxSubsetCoeff P K T * (Y / primeProduct T) := by
  classical
  unfold rootBoxFirstMoment
  calc
    (∑ j ∈ Icc 1 Y, rootBoxLocalWeight P K j) =
        ∑ j ∈ Icc 1 Y, ∑ T ∈ P.powerset,
          rootBoxSubsetCoeff P K T *
            (if primeProduct T ∣ j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact rootBoxLocalWeight_subset_expansion P K j hK hprime hlarge
    _ = ∑ T ∈ P.powerset, ∑ j ∈ Icc 1 Y,
          rootBoxSubsetCoeff P K T *
            (if primeProduct T ∣ j then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ T ∈ P.powerset,
          rootBoxSubsetCoeff P K T * (Y / primeProduct T) := by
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

/-- Continuous version of the divisor expansion, before replacing floors. -/
noncomputable def rootBoxContinuousFirstMoment (P : Finset ℕ) (K Y : ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    (rootBoxSubsetCoeff P K T : ℝ) *
      ((Y : ℝ) / (primeProduct T : ℝ))

/-- Product of the local unit-group cardinalities. -/
def primeUnitCount (P : Finset ℕ) : ℕ :=
  ∏ p ∈ P, (p - 1)

/-- A real quotient lies less than one above its natural-number floor. -/
theorem natCast_div_lt_natDiv_add_one {Y d : ℕ} (hd : 0 < d) :
    (Y : ℝ) / (d : ℝ) < (Y / d : ℕ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (show Y < (Y / d + 1) * d by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ Y hd)

/-- Replacing every floor by its real quotient only increases the positive
subset expansion. -/
theorem rootBoxFirstMoment_le_continuous (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p) :
    (rootBoxFirstMoment P K Y : ℝ) ≤ rootBoxContinuousFirstMoment P K Y := by
  classical
  rw [rootBoxFirstMoment_subset_expansion P K Y hK hprime hlarge]
  unfold rootBoxContinuousFirstMoment
  push_cast
  apply Finset.sum_le_sum
  intro T hTP
  gcongr
  exact Nat.cast_div_le

/-- The total floor-replacement error is at most the sum of all subset
coefficients. -/
theorem rootBoxContinuous_le_firstMoment_add_coeffSum
    (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p) :
    rootBoxContinuousFirstMoment P K Y ≤
      (rootBoxFirstMoment P K Y : ℝ) +
        ∑ T ∈ P.powerset, (rootBoxSubsetCoeff P K T : ℝ) := by
  classical
  rw [rootBoxFirstMoment_subset_expansion P K Y hK hprime hlarge]
  unfold rootBoxContinuousFirstMoment
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro T hTP
  have hTsub : T ⊆ P := Finset.mem_powerset.mp hTP
  have hdpos : 0 < primeProduct T := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p hp
    exact (hprime p (hTsub hp)).pos
  have hfloor := (natCast_div_lt_natDiv_add_one (Y := Y) hdpos).le
  have hc : 0 ≤ (rootBoxSubsetCoeff P K T : ℝ) := by positivity
  nlinarith

/-- The subset coefficients sum exactly to the product of the local unit
cardinalities. -/
theorem sum_rootBoxSubsetCoeff (P : Finset ℕ) (K : ℕ)
    (hK : 1 ≤ K) (hlarge : ∀ p ∈ P, K ≤ p) :
    (∑ T ∈ P.powerset, rootBoxSubsetCoeff P K T) = primeUnitCount P := by
  classical
  unfold rootBoxSubsetCoeff primeUnitCount
  calc
    (∑ T ∈ P.powerset,
        (∏ p ∈ T, (p - K)) * (K - 1) ^ (P \ T).card) =
      ∑ T ∈ P.powerset,
        (∏ p ∈ T, (p - K)) * ∏ _p ∈ P \ T, (K - 1) := by
          apply Finset.sum_congr rfl
          intro T hTP
          simp
    _ = ∏ p ∈ P, ((p - K) + (K - 1)) := by
          rw [Finset.prod_add]
    _ = ∏ p ∈ P, (p - 1) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpK := hlarge p hp
          omega

/-- A cast subset coefficient divided by its prime product factors
coordinatewise. -/
theorem cast_rootBoxSubsetCoeff_div (P : Finset ℕ) (K : ℕ) (T : Finset ℕ)
    (hTP : T ⊆ P) (hK : 1 ≤ K) (hlarge : ∀ p ∈ P, K ≤ p) :
    (rootBoxSubsetCoeff P K T : ℝ) / (primeProduct T : ℝ) =
      (∏ p ∈ T, ((p - K : ℕ) : ℝ) / (p : ℝ)) *
        ∏ _p ∈ P \ T, ((K - 1 : ℕ) : ℝ) := by
  unfold rootBoxSubsetCoeff primeProduct
  push_cast
  simp only [Finset.prod_const]
  rw [Finset.prod_div_distrib]
  ring

/-- Closed Euler-product form of the continuous first moment. -/
theorem rootBoxContinuousFirstMoment_eq_euler (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hlarge : ∀ p ∈ P, K ≤ p)
    (hpos : ∀ p ∈ P, 0 < p) :
    rootBoxContinuousFirstMoment P K Y =
      (Y : ℝ) * ∏ p ∈ P,
        ((K : ℝ) * ((p : ℝ) - 1) / (p : ℝ)) := by
  classical
  unfold rootBoxContinuousFirstMoment
  calc
    (∑ T ∈ P.powerset,
      (rootBoxSubsetCoeff P K T : ℝ) *
        ((Y : ℝ) / (primeProduct T : ℝ))) =
        (Y : ℝ) * ∑ T ∈ P.powerset,
          (rootBoxSubsetCoeff P K T : ℝ) /
            (primeProduct T : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T hTP
          ring
    _ = (Y : ℝ) * ∑ T ∈ P.powerset,
          (∏ p ∈ T, ((p - K : ℕ) : ℝ) / (p : ℝ)) *
            ∏ _p ∈ P \ T, ((K - 1 : ℕ) : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro T hTP
          exact cast_rootBoxSubsetCoeff_div P K T
            (Finset.mem_powerset.mp hTP) hK hlarge
    _ = (Y : ℝ) * ∏ p ∈ P,
          (((p - K : ℕ) : ℝ) / (p : ℝ) + ((K - 1 : ℕ) : ℝ)) := by
          rw [Finset.prod_add]
    _ = (Y : ℝ) * ∏ p ∈ P,
          ((K : ℝ) * ((p : ℝ) - 1) / (p : ℝ)) := by
          congr 1
          apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.cast_sub (hlarge p hp), Nat.cast_sub hK]
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hpos p hp))
          field_simp
          ring

/-- The continuous Euler product is exactly `K^|P|` times the local-unit
count, divided by the prime product. -/
theorem rootBoxEuler_eq_normalized (P : Finset ℕ) (K : ℕ)
    (hpos : ∀ p ∈ P, 0 < p) :
    (∏ p ∈ P, ((K : ℝ) * ((p : ℝ) - 1) / (p : ℝ))) =
      ((K ^ P.card : ℕ) : ℝ) * (primeUnitCount P : ℝ) /
        (primeProduct P : ℝ) := by
  classical
  calc
    (∏ p ∈ P, ((K : ℝ) * ((p : ℝ) - 1) / (p : ℝ))) =
        (K : ℝ) ^ P.card *
          (∏ p ∈ P, (((p - 1 : ℕ) : ℝ))) /
            ∏ p ∈ P, (p : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const]
      congr 2
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : 1 ≤ p := hpos p hp
      rw [Nat.cast_sub hp1]
      norm_num
    _ = ((K ^ P.card : ℕ) : ℝ) * (primeUnitCount P : ℝ) /
          (primeProduct P : ℝ) := by
      unfold primeUnitCount primeProduct
      push_cast
      rfl

/-- The exact first moment lies in the half-open interval of length
`primeUnitCount P` immediately below its continuous main term. -/
theorem rootBoxFirstMoment_sharp_bounds (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p) :
    (Y : ℝ) * ∏ p ∈ P,
          ((K : ℝ) * ((p : ℝ) - 1) / (p : ℝ)) -
        (primeUnitCount P : ℝ) ≤
      (rootBoxFirstMoment P K Y : ℝ) ∧
    (rootBoxFirstMoment P K Y : ℝ) ≤
      (Y : ℝ) * ∏ p ∈ P,
          ((K : ℝ) * ((p : ℝ) - 1) / (p : ℝ)) := by
  have hcont := rootBoxContinuousFirstMoment_eq_euler P K Y hK hlarge
    (fun p hp ↦ (hprime p hp).pos)
  constructor
  · have hlow := rootBoxContinuous_le_firstMoment_add_coeffSum
      P K Y hK hprime hlarge
    rw [hcont] at hlow
    have hcoeff := sum_rootBoxSubsetCoeff P K hK hlarge
    have hcoeffR :
        (∑ T ∈ P.powerset, (rootBoxSubsetCoeff P K T : ℝ)) =
          (primeUnitCount P : ℝ) := by
      exact_mod_cast hcoeff
    rw [hcoeffR] at hlow
    linarith
  · rw [← hcont]
    exact rootBoxFirstMoment_le_continuous P K Y hK hprime hlarge

/-- After division by the number of local unit tuples, the first moment differs
from `K^|P| Y / ∏P` by at most one, always on the lower side. -/
theorem normalized_rootBoxFirstMoment_bounds (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p) :
    (K ^ P.card : ℝ) * (Y : ℝ) / (primeProduct P : ℝ) - 1 ≤
        (rootBoxFirstMoment P K Y : ℝ) / (primeUnitCount P : ℝ) ∧
    (rootBoxFirstMoment P K Y : ℝ) / (primeUnitCount P : ℝ) ≤
        (K ^ P.card : ℝ) * (Y : ℝ) / (primeProduct P : ℝ) := by
  have hphi : 0 < primeUnitCount P := by
    unfold primeUnitCount
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    omega
  have hb := rootBoxFirstMoment_sharp_bounds P K Y hK hprime hlarge
  rw [rootBoxEuler_eq_normalized P K (fun p hp ↦ (hprime p hp).pos)] at hb
  rw [Nat.cast_pow] at hb
  have hphiR : (0 : ℝ) < primeUnitCount P := by exact_mod_cast hphi
  constructor
  · apply (le_div_iff₀ hphiR).mpr
    calc
      ((K ^ P.card : ℝ) * (Y : ℝ) / (primeProduct P : ℝ) - 1) *
            (primeUnitCount P : ℝ) =
          (Y : ℝ) *
              ((K : ℝ) ^ P.card * (primeUnitCount P : ℝ) /
                (primeProduct P : ℝ)) -
            (primeUnitCount P : ℝ) := by ring
      _ ≤ (rootBoxFirstMoment P K Y : ℝ) := hb.1
  · apply (div_le_iff₀ hphiR).mpr
    calc
      (rootBoxFirstMoment P K Y : ℝ) ≤
          (Y : ℝ) *
            ((K : ℝ) ^ P.card * (primeUnitCount P : ℝ) /
              (primeProduct P : ℝ)) := hb.2
      _ = ((K ^ P.card : ℝ) * (Y : ℝ) /
            (primeProduct P : ℝ)) * (primeUnitCount P : ℝ) := by ring

/-- Union of the sets hit at one of the positive times up to `Y`. -/
def finiteHitUnion [DecidableEq α] (H : Finset α) (Y : ℕ)
    (hit : α → ℕ → Prop) [DecidableRel hit] : Finset α :=
  (Icc 1 Y).biUnion (fun j ↦ H.filter (fun h ↦ hit h j))

/-- Elements with no hit at any positive time up to `Y`. -/
def finiteNoHit [DecidableEq α] (H : Finset α) (Y : ℕ)
    (hit : α → ℕ → Prop) [DecidableRel hit] : Finset α :=
  H \ finiteHitUnion H Y hit

/-- Elementary finite union bound, stated in the form used for root boxes. -/
theorem card_finiteHitUnion_le_sum [DecidableEq α]
    (H : Finset α) (Y : ℕ) (hit : α → ℕ → Prop) [DecidableRel hit] :
    (finiteHitUnion H Y hit).card ≤
      ∑ j ∈ Icc 1 Y, (H.filter (fun h ↦ hit h j)).card := by
  exact Finset.card_biUnion_le

/-- If the one-time hit counts are the local CRT weights, the first-moment
bound implies that at least three quarters of the finite universe have no hit
up to `Y`.  This is the elementary lower-tail half of the root-box mean lemma. -/
theorem rootBox_three_quarters_noHit [DecidableEq α]
    (H : Finset α) (hit : α → ℕ → Prop) [DecidableRel hit]
    (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p)
    (hHcard : H.card = primeUnitCount P)
    (hlocal : ∀ j ∈ Icc 1 Y,
      (H.filter (fun h ↦ hit h j)).card = rootBoxLocalWeight P K j)
    (hsmall : 4 * K ^ P.card * Y ≤ primeProduct P) :
    3 * H.card ≤ 4 * (finiteNoHit H Y hit).card := by
  let U := finiteHitUnion H Y hit
  have hUsub : U ⊆ H := by
    intro h hh
    obtain ⟨j, hj, hjH⟩ := Finset.mem_biUnion.mp hh
    exact (Finset.mem_filter.mp hjH).1
  have hUleMoment : U.card ≤ rootBoxFirstMoment P K Y := by
    calc
      U.card ≤ ∑ j ∈ Icc 1 Y,
          (H.filter (fun h ↦ hit h j)).card :=
        card_finiteHitUnion_le_sum H Y hit
      _ = rootBoxFirstMoment P K Y := by
        unfold rootBoxFirstMoment
        apply Finset.sum_congr rfl
        intro j hj
        exact hlocal j hj
  have hfourMoment : 4 * rootBoxFirstMoment P K Y ≤ H.card := by
    rw [hHcard]
    have hq : 0 < primeProduct P := by
      unfold primeProduct
      apply Finset.prod_pos
      intro p hp
      exact (hprime p hp).pos
    have hphi : 0 < primeUnitCount P := by
      unfold primeUnitCount
      apply Finset.prod_pos
      intro p hp
      have hp2 : 2 ≤ p := (hprime p hp).two_le
      omega
    have hu :=
      (normalized_rootBoxFirstMoment_bounds P K Y hK hprime hlarge).2
    have hqR : (0 : ℝ) < primeProduct P := by exact_mod_cast hq
    have hphiR : (0 : ℝ) < primeUnitCount P := by exact_mod_cast hphi
    have hsmallR : (4 : ℝ) * (K ^ P.card : ℝ) * (Y : ℝ) ≤
        (primeProduct P : ℝ) := by exact_mod_cast hsmall
    have hmain : (K ^ P.card : ℝ) * (Y : ℝ) /
        (primeProduct P : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hqR]
      nlinarith
    have hreal : (4 : ℝ) * (rootBoxFirstMoment P K Y : ℝ) ≤
        (primeUnitCount P : ℝ) := by
      rw [div_le_iff₀ hphiR] at hu
      nlinarith
    exact_mod_cast hreal
  have hfourU : 4 * U.card ≤ H.card := by omega
  have hnohit : finiteNoHit H Y hit = H \ U := by
    rfl
  rw [hnohit]
  have hcarddiff : (H \ U).card = H.card - U.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub]
  rw [hcarddiff]
  omega

/-- If the expected number of hits is at most one quarter, then the exact
unnormalized first moment is at most one quarter of the local-unit universe. -/
theorem four_mul_rootBoxFirstMoment_le (P : Finset ℕ) (K Y : ℕ)
    (hK : 1 ≤ K) (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, K ≤ p)
    (hsmall : 4 * K ^ P.card * Y ≤ primeProduct P) :
    4 * rootBoxFirstMoment P K Y ≤ primeUnitCount P := by
  have hq : 0 < primeProduct P := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p hp
    exact (hprime p hp).pos
  have hphi : 0 < primeUnitCount P := by
    unfold primeUnitCount
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 ≤ p := (hprime p hp).two_le
    omega
  have hu := (normalized_rootBoxFirstMoment_bounds P K Y hK hprime hlarge).2
  have hqR : (0 : ℝ) < primeProduct P := by exact_mod_cast hq
  have hphiR : (0 : ℝ) < primeUnitCount P := by exact_mod_cast hphi
  have hsmallR : (4 : ℝ) * (K ^ P.card : ℝ) * (Y : ℝ) ≤
      (primeProduct P : ℝ) := by exact_mod_cast hsmall
  have hmain : (K ^ P.card : ℝ) * (Y : ℝ) /
      (primeProduct P : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hqR]
    nlinarith
  have : (4 : ℝ) * (rootBoxFirstMoment P K Y : ℝ) ≤
      (primeUnitCount P : ℝ) := by
    rw [div_le_iff₀ hphiR] at hu
    nlinarith
  exact_mod_cast this

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairLattice.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairLattice.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Exact local counts behind the general root-pair congruence lattice

For a prime `p`, a pair of root labels `(A,B)` imposes two independent zero
conditions only when both labels vanish.  In every other case it imposes one
linear condition on the residue pair `(j,l)`.  Thus the local underlying
lattice index is `p²` in the both-zero case and `p` otherwise.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

noncomputable local instance zmodFintypePair (p : ℕ) [NeZero p] :
    Fintype (ZMod p) := Fintype.ofFinite _

/-- Underlying local congruence set for one pair of root labels.  Nonvanishing
conditions on exact labels are deliberately omitted; this is the rank-two
lattice used in the pair-moment argument. -/
noncomputable def localPairCongruenceSet (p A B : ℕ) [NeZero p] :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun jl ↦
    if A = 0 ∧ B = 0 then jl.1 = 0 ∧ jl.2 = 0
    else if A = 0 then jl.1 = 0
    else if B = 0 then jl.2 = 0
    else (A : ZMod p) * jl.2 = (B : ZMod p) * jl.1

/-- Exact-label-compatible local residue pairs.  Relative to the underlying
lattice, every non-both-zero prime removes the origin. -/
noncomputable def localExactPairSet (p A B : ℕ) [NeZero p] :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun jl ↦
    if A = 0 ∧ B = 0 then jl.1 = 0 ∧ jl.2 = 0
    else if A = 0 then jl.1 = 0 ∧ jl.2 ≠ 0
    else if B = 0 then jl.1 ≠ 0 ∧ jl.2 = 0
    else jl.1 ≠ 0 ∧ jl.2 ≠ 0 ∧
      (A : ZMod p) * jl.2 = (B : ZMod p) * jl.1

/-- A positive natural below the modulus has nonzero cast in `ZMod`. -/
theorem natCast_zmod_ne_zero_of_pos_of_lt {p A : ℕ} (hApos : 0 < A)
    (hAlt : A < p) : (A : ZMod p) ≠ 0 := by
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hAlt, ZMod.val_zero] at hv
  omega

/-- In the both-zero-label case there is exactly one local residue pair. -/
theorem card_localPairCongruenceSet_zero_zero (p : ℕ) [NeZero p] :
    (localPairCongruenceSet p 0 0).card = 1 := by
  classical
  have heq : localPairCongruenceSet p 0 0 = {(0, 0)} := by
    ext jl
    simp [localPairCongruenceSet, Prod.ext_iff]
  rw [heq]
  simp

/-- If only the first label is zero, the first coordinate is forced and the
second is free. -/
theorem card_localPairCongruenceSet_zero_nonzero {p B : ℕ} [NeZero p]
    (hB : B ≠ 0) :
    (localPairCongruenceSet p 0 B).card = p := by
  classical
  let s := localPairCongruenceSet p 0 B
  calc
    s.card = (Finset.univ : Finset (ZMod p)).card := by
      apply Finset.card_bij (fun jl _ ↦ jl.2)
      · intro jl hjl
        exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : a.1 = 0 := by
          simpa [s, localPairCongruenceSet, hB] using
            (Finset.mem_filter.mp ha).2
        have hb0 : b.1 = 0 := by
          simpa [s, localPairCongruenceSet, hB] using
            (Finset.mem_filter.mp hb).2
        apply Prod.ext
        · rw [ha0, hb0]
        · exact hab
      · intro l hl
        refine ⟨(0, l), ?_, rfl⟩
        simp [s, localPairCongruenceSet, hB]
    _ = p := by simp [ZMod.card]

/-- If only the second label is zero, the second coordinate is forced and the
first is free. -/
theorem card_localPairCongruenceSet_nonzero_zero {p A : ℕ} [NeZero p]
    (hA : A ≠ 0) :
    (localPairCongruenceSet p A 0).card = p := by
  classical
  let s := localPairCongruenceSet p A 0
  calc
    s.card = (Finset.univ : Finset (ZMod p)).card := by
      apply Finset.card_bij (fun jl _ ↦ jl.1)
      · intro jl hjl
        exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : a.2 = 0 := by
          simpa [s, localPairCongruenceSet, hA] using
            (Finset.mem_filter.mp ha).2
        have hb0 : b.2 = 0 := by
          simpa [s, localPairCongruenceSet, hA] using
            (Finset.mem_filter.mp hb).2
        apply Prod.ext
        · exact hab
        · rw [ha0, hb0]
      · intro j hj
        refine ⟨(j, 0), ?_, rfl⟩
        simp [s, localPairCongruenceSet, hA]
    _ = p := by simp [ZMod.card]

/-- With two nonzero labels below `p`, one coordinate determines the other,
so there are exactly `p` local residue pairs. -/
theorem card_localPairCongruenceSet_nonzero_nonzero {p A B : ℕ} [NeZero p]
    (hp : p.Prime) (hApos : 0 < A) (hAlt : A < p) (hB : B ≠ 0) :
    (localPairCongruenceSet p A B).card = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let s := localPairCongruenceSet p A B
  have hA : A ≠ 0 := Nat.ne_of_gt hApos
  have hAz : (A : ZMod p) ≠ 0 :=
    natCast_zmod_ne_zero_of_pos_of_lt hApos hAlt
  calc
    s.card = (Finset.univ : Finset (ZMod p)).card := by
      apply Finset.card_bij (fun jl _ ↦ jl.1)
      · intro jl hjl
        exact Finset.mem_univ _
      · intro a ha b hb hab
        have harel : (A : ZMod p) * a.2 = (B : ZMod p) * a.1 := by
          simpa [s, localPairCongruenceSet, hA, hB] using
            (Finset.mem_filter.mp ha).2
        have hbrel : (A : ZMod p) * b.2 = (B : ZMod p) * b.1 := by
          simpa [s, localPairCongruenceSet, hA, hB] using
            (Finset.mem_filter.mp hb).2
        apply Prod.ext
        · exact hab
        · apply mul_left_cancel₀ hAz
          rw [harel, hbrel, hab]
      · intro j hj
        let l : ZMod p := (A : ZMod p)⁻¹ * (B : ZMod p) * j
        refine ⟨(j, l), ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [localPairCongruenceSet, hA, hB, and_self, if_false, s]
        dsimp [l]
        field_simp
    _ = p := by simp [ZMod.card]

/-- Uniform local cardinality: one residue pair for two zero labels and `p`
residue pairs in every one-equation case. -/
theorem card_localPairCongruenceSet {p K A B : ℕ} [NeZero p] (hp : p.Prime)
    (hA : A < K) (hB : B < K) (hKp : K < p) :
    (localPairCongruenceSet p A B).card =
      if A = 0 ∧ B = 0 then 1 else p := by
  by_cases hAz : A = 0
  · subst A
    by_cases hBz : B = 0
    · subst B
      simp [card_localPairCongruenceSet_zero_zero]
    · simp [hBz, card_localPairCongruenceSet_zero_nonzero hBz]
  · by_cases hBz : B = 0
    · subst B
      simp [hAz, card_localPairCongruenceSet_nonzero_zero hAz]
    · have hApos : 0 < A := Nat.pos_of_ne_zero hAz
      have hAlt : A < p := hA.trans hKp
      simp [hAz, hBz,
        card_localPairCongruenceSet_nonzero_nonzero hp hApos hAlt hBz]

/-- The nonzero residues modulo `p`. -/
noncomputable def nonzeroZModFinset (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.erase 0

/-- There are exactly `p-1` nonzero residues modulo a positive `p`. -/
theorem card_nonzeroZModFinset (p : ℕ) [NeZero p] :
    (nonzeroZModFinset p).card = p - 1 := by
  classical
  unfold nonzeroZModFinset
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p))]
  simp [ZMod.card]

/-- Exact labels `(0,0)` allow only the origin. -/
theorem card_localExactPairSet_zero_zero (p : ℕ) [NeZero p] :
    (localExactPairSet p 0 0).card = 1 := by
  classical
  have heq : localExactPairSet p 0 0 = {(0, 0)} := by
    ext jl
    simp [localExactPairSet, Prod.ext_iff]
  rw [heq]
  simp

/-- A one-zero exact label pair has `p-1` compatible residue pairs. -/
theorem card_localExactPairSet_zero_nonzero {p B : ℕ} [NeZero p]
    (hB : B ≠ 0) :
    (localExactPairSet p 0 B).card = p - 1 := by
  classical
  let s := localExactPairSet p 0 B
  let u := nonzeroZModFinset p
  calc
    s.card = u.card := by
      apply Finset.card_bij (fun jl _ ↦ jl.2)
      · intro jl hjl
        have hrel : jl.1 = 0 ∧ jl.2 ≠ 0 := by
          simpa [s, localExactPairSet, hB] using
            (Finset.mem_filter.mp hjl).2
        simpa [u, nonzeroZModFinset] using hrel.2
      · intro x hx y hy hxy
        have hxrel : x.1 = 0 ∧ x.2 ≠ 0 := by
          simpa [s, localExactPairSet, hB] using
            (Finset.mem_filter.mp hx).2
        have hyrel : y.1 = 0 ∧ y.2 ≠ 0 := by
          simpa [s, localExactPairSet, hB] using
            (Finset.mem_filter.mp hy).2
        have hx0 : x.1 = 0 := hxrel.1
        have hy0 : y.1 = 0 := hyrel.1
        apply Prod.ext
        · rw [hx0, hy0]
        · exact hxy
      · intro l hl
        have hlne : l ≠ 0 := by
          simpa [u, nonzeroZModFinset] using hl
        refine ⟨(0, l), ?_, rfl⟩
        simp [s, localExactPairSet, hB, hlne]
    _ = p - 1 := card_nonzeroZModFinset p

/-- The symmetric one-zero exact label pair also has `p-1` choices. -/
theorem card_localExactPairSet_nonzero_zero {p A : ℕ} [NeZero p]
    (hA : A ≠ 0) :
    (localExactPairSet p A 0).card = p - 1 := by
  classical
  let s := localExactPairSet p A 0
  let u := nonzeroZModFinset p
  calc
    s.card = u.card := by
      apply Finset.card_bij (fun jl _ ↦ jl.1)
      · intro jl hjl
        have hrel : jl.1 ≠ 0 ∧ jl.2 = 0 := by
          simpa [s, localExactPairSet, hA] using
            (Finset.mem_filter.mp hjl).2
        simpa [u, nonzeroZModFinset] using hrel.1
      · intro x hx y hy hxy
        have hxrel : x.1 ≠ 0 ∧ x.2 = 0 := by
          simpa [s, localExactPairSet, hA] using
            (Finset.mem_filter.mp hx).2
        have hyrel : y.1 ≠ 0 ∧ y.2 = 0 := by
          simpa [s, localExactPairSet, hA] using
            (Finset.mem_filter.mp hy).2
        have hx0 : x.2 = 0 := hxrel.2
        have hy0 : y.2 = 0 := hyrel.2
        apply Prod.ext
        · exact hxy
        · rw [hx0, hy0]
      · intro j hj
        have hjne : j ≠ 0 := by
          simpa [u, nonzeroZModFinset] using hj
        refine ⟨(j, 0), ?_, rfl⟩
        simp [s, localExactPairSet, hA, hjne]
    _ = p - 1 := card_nonzeroZModFinset p

/-- Two nonzero exact labels give one compatible nonzero second coordinate
for each nonzero first coordinate. -/
theorem card_localExactPairSet_nonzero_nonzero {p A B : ℕ} [NeZero p]
    (hp : p.Prime) (hApos : 0 < A) (hAlt : A < p)
    (hBpos : 0 < B) (hBlt : B < p) :
    (localExactPairSet p A B).card = p - 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let s := localExactPairSet p A B
  let u := nonzeroZModFinset p
  have hA : A ≠ 0 := Nat.ne_of_gt hApos
  have hB : B ≠ 0 := Nat.ne_of_gt hBpos
  have hAz : (A : ZMod p) ≠ 0 :=
    natCast_zmod_ne_zero_of_pos_of_lt hApos hAlt
  have hBz : (B : ZMod p) ≠ 0 :=
    natCast_zmod_ne_zero_of_pos_of_lt hBpos hBlt
  calc
    s.card = u.card := by
      apply Finset.card_bij (fun jl _ ↦ jl.1)
      · intro jl hjl
        have hrel : jl.1 ≠ 0 ∧ jl.2 ≠ 0 ∧
            (A : ZMod p) * jl.2 = (B : ZMod p) * jl.1 := by
          simpa [s, localExactPairSet, hA, hB] using
            (Finset.mem_filter.mp hjl).2
        simpa [u, nonzeroZModFinset] using hrel.1
      · intro x hx y hy hxy
        have hxfull : x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
            (A : ZMod p) * x.2 = (B : ZMod p) * x.1 := by
          simpa [s, localExactPairSet, hA, hB] using
            (Finset.mem_filter.mp hx).2
        have hyfull : y.1 ≠ 0 ∧ y.2 ≠ 0 ∧
            (A : ZMod p) * y.2 = (B : ZMod p) * y.1 := by
          simpa [s, localExactPairSet, hA, hB] using
            (Finset.mem_filter.mp hy).2
        have hxrel := hxfull.2.2
        have hyrel := hyfull.2.2
        apply Prod.ext
        · exact hxy
        · apply mul_left_cancel₀ hAz
          rw [hxrel, hyrel, hxy]
      · intro j hj
        have hjne : j ≠ 0 := by
          simpa [u, nonzeroZModFinset] using hj
        let l : ZMod p := (A : ZMod p)⁻¹ * (B : ZMod p) * j
        have hlne : l ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (inv_ne_zero hAz) hBz) hjne
        refine ⟨(j, l), ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [localExactPairSet, hA, hB, and_self, if_false]
        refine ⟨hjne, hlne, ?_⟩
        dsimp [l]
        field_simp
    _ = p - 1 := card_nonzeroZModFinset p

/-- Uniform exact-pair cardinality: one at a both-zero prime and `p-1`
otherwise. -/
theorem card_localExactPairSet {p K A B : ℕ} [NeZero p] (hp : p.Prime)
    (hA : A < K) (hB : B < K) (hKp : K < p) :
    (localExactPairSet p A B).card =
      if A = 0 ∧ B = 0 then 1 else p - 1 := by
  by_cases hAz : A = 0
  · subst A
    by_cases hBz : B = 0
    · subst B
      simp [card_localExactPairSet_zero_zero]
    · simp [hBz, card_localExactPairSet_zero_nonzero hBz]
  · by_cases hBz : B = 0
    · subst B
      simp [hAz, card_localExactPairSet_nonzero_zero hAz]
    · have hApos : 0 < A := Nat.pos_of_ne_zero hAz
      have hBpos : 0 < B := Nat.pos_of_ne_zero hBz
      have hAlt : A < p := hA.trans hKp
      have hBlt : B < p := hB.trans hKp
      simp [hAz, hBz, card_localExactPairSet_nonzero_nonzero hp
        hApos hAlt hBpos hBlt]

/-- Primes at which both members of a label pair vanish. -/
def bothZeroLabelPrimes (P : Finset ℕ) (a b : ℕ → ℕ) : Finset ℕ :=
  P.filter (fun p ↦ a p = 0 ∧ b p = 0)

/-- Product of the both-zero primes. -/
def pairBothZeroProduct (P : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  primeProduct (bothZeroLabelPrimes P a b)

/-- Number of independent exact-label-compatible residue-pair choices. -/
def pairExactResidueCount (P : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  ∏ p ∈ P, if a p = 0 ∧ b p = 0 then 1 else p - 1

/-- Number of unit multipliers compatible with any fixed exact residue pair:
there are `p-1` choices at both-zero primes and one elsewhere. -/
def pairMultiplierCount (P : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  primeUnitCount (bothZeroLabelPrimes P a b)

/-- The exact-pair residue count is the unit-count product outside the
both-zero primes. -/
theorem pairExactResidueCount_eq_sdiffUnitCount
    (P : Finset ℕ) (a b : ℕ → ℕ) :
    pairExactResidueCount P a b =
      primeUnitCount (P \ bothZeroLabelPrimes P a b) := by
  classical
  let Z := bothZeroLabelPrimes P a b
  calc
    pairExactResidueCount P a b =
        ∏ p ∈ P, if a p = 0 ∧ b p = 0 then 1 else p - 1 := rfl
    _ = ∏ p ∈ P \ Z,
          if a p = 0 ∧ b p = 0 then 1 else p - 1 := by
      symm
      apply Finset.prod_subset Finset.sdiff_subset
      intro p hpP hpnot
      have hpZ : p ∈ Z := by
        simp only [Finset.mem_sdiff, not_and, not_not] at hpnot
        exact hpnot hpP
      have hz : a p = 0 ∧ b p = 0 :=
        (Finset.mem_filter.mp hpZ).2
      simp [hz]
    _ = primeUnitCount (P \ Z) := by
      unfold primeUnitCount
      apply Finset.prod_congr rfl
      intro p hp
      have hpnotZ : p ∉ Z := (Finset.mem_sdiff.mp hp).2
      have hz : ¬(a p = 0 ∧ b p = 0) := by
        intro hz
        exact hpnotZ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hz⟩)
      simp [hz]

/-- Exact cancellation of the label-dependent residue and multiplier factors.
Every label pair contributes exactly the full local unit count per complete
`q×q` residue box. -/
theorem pairExactResidueCount_mul_multiplierCount
    (P : Finset ℕ) (a b : ℕ → ℕ) :
    pairExactResidueCount P a b * pairMultiplierCount P a b =
      primeUnitCount P := by
  classical
  rw [pairExactResidueCount_eq_sdiffUnitCount]
  unfold pairMultiplierCount primeUnitCount
  exact Finset.prod_sdiff (s₁ := bothZeroLabelPrimes P a b)
    (s₂ := P) (f := fun p : ℕ ↦ p - 1) (Finset.filter_subset _ _)

/-- Number of independent local residue-pair choices in the underlying
congruence lattice. -/
def pairLatticeResidueCount (P : Finset ℕ) (a b : ℕ → ℕ) : ℕ :=
  ∏ p ∈ P, if a p = 0 ∧ b p = 0 then 1 else p

/-- The local-choice count is the product of exactly the primes outside the
both-zero set. -/
theorem pairLatticeResidueCount_eq_sdiffProduct
    (P : Finset ℕ) (a b : ℕ → ℕ) :
    pairLatticeResidueCount P a b =
      primeProduct (P \ bothZeroLabelPrimes P a b) := by
  classical
  let Z := bothZeroLabelPrimes P a b
  calc
    pairLatticeResidueCount P a b =
        ∏ p ∈ P, if a p = 0 ∧ b p = 0 then 1 else p := rfl
    _ = ∏ p ∈ P \ Z, if a p = 0 ∧ b p = 0 then 1 else p := by
      symm
      apply Finset.prod_subset Finset.sdiff_subset
      intro p hpP hpnot
      have hpZ : p ∈ Z := by
        simp only [Finset.mem_sdiff, not_and, not_not] at hpnot
        exact hpnot hpP
      have hz : a p = 0 ∧ b p = 0 :=
        (Finset.mem_filter.mp hpZ).2
      simp [hz]
    _ = primeProduct (P \ Z) := by
      unfold primeProduct
      apply Finset.prod_congr rfl
      intro p hp
      have hpnotZ : p ∉ Z := (Finset.mem_sdiff.mp hp).2
      have hz : ¬(a p = 0 ∧ b p = 0) := by
        intro hz
        exact hpnotZ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hz⟩)
      simp [hz]

/-- The prime product splits exactly into the both-zero factor and the local
residue-choice count. -/
theorem pairLatticeResidueCount_mul_bothZero
    (P : Finset ℕ) (a b : ℕ → ℕ) :
    pairLatticeResidueCount P a b * pairBothZeroProduct P a b =
      primeProduct P := by
  classical
  rw [pairLatticeResidueCount_eq_sdiffProduct]
  unfold pairBothZeroProduct
  exact Finset.prod_sdiff (s₁ := bothZeroLabelPrimes P a b)
    (s₂ := P) (f := fun p : ℕ ↦ p) (Finset.filter_subset _ _)

/-- Denominator-free determinant identity.  A complete residue square has
`q²` points, while the compatible local choices have cardinality `q/q₀`; the
corresponding lattice index is therefore `q q₀`. -/
theorem pairLattice_fundamental_cell_identity
    (P : Finset ℕ) (a b : ℕ → ℕ) :
    primeProduct P * primeProduct P =
      (primeProduct P * pairBothZeroProduct P a b) *
        pairLatticeResidueCount P a b := by
  have hsplit := pairLatticeResidueCount_mul_bothZero P a b
  calc
    primeProduct P * primeProduct P =
        primeProduct P *
          (pairLatticeResidueCount P a b * pairBothZeroProduct P a b) := by
      rw [hsplit]
    _ = (primeProduct P * pairBothZeroProduct P a b) *
          pairLatticeResidueCount P a b := by ac_rfl

/-- Quotient form of the exact index/determinant `q q₀`. -/
theorem pairLattice_index_eq (P : Finset ℕ) (a b : ℕ → ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    primeProduct P * primeProduct P /
        pairLatticeResidueCount P a b =
      primeProduct P * pairBothZeroProduct P a b := by
  have hcount : 0 < pairLatticeResidueCount P a b := by
    unfold pairLatticeResidueCount
    apply Finset.prod_pos
    intro p hp
    by_cases hz : a p = 0 ∧ b p = 0
    · simp [hz]
    · simp [hz, (hprime p hp).pos]
  rw [pairLattice_fundamental_cell_identity P a b]
  exact Nat.mul_div_cancel _ hcount

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairResidueKernel.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairResidueKernel.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Global pair-residue kernel lattice
-/

open Nat Finset Module Submodule
open scoped Matrix

namespace OpenProofs.Lib.P394Imported

abbrev PrimeResidues (P : Finset ℕ) := ∀ p : {p // p ∈ P}, ZMod p.val

/-- Simultaneous reduction of both integer coordinates at all primes in `P`. -/
def pairCRTLinear (P : Finset ℕ) :
    (Fin 2 → ℤ) →ₗ[ℤ] (PrimeResidues P × PrimeResidues P) where
  toFun := fun x ↦ (zmodPiLinear P (x 0), zmodPiLinear P (x 1))
  map_add' x y := by ext p <;> simp
  map_smul' n x := by ext p <;> simp

@[simp] theorem pairCRTLinear_fst (P : Finset ℕ) (x : Fin 2 → ℤ)
    (p : {p // p ∈ P}) : (pairCRTLinear P x).1 p = (x 0 : ZMod p.val) := rfl

@[simp] theorem pairCRTLinear_snd (P : Finset ℕ) (x : Fin 2 → ℤ)
    (p : {p // p ∈ P}) : (pairCRTLinear P x).2 p = (x 1 : ZMod p.val) := rfl

/-- Coordinatewise CRT makes the pair reduction map surjective. -/
theorem pairCRTLinear_surjective (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) : Function.Surjective (pairCRTLinear P) := by
  intro y
  obtain ⟨j, hj⟩ := zmodPiLinear_surjective P hprime y.1
  obtain ⟨l, hl⟩ := zmodPiLinear_surjective P hprime y.2
  refine ⟨![j, l], ?_⟩
  change (zmodPiLinear P j, zmodPiLinear P l) = y
  exact Prod.ext hj hl

/-- Inclusion of the both-zero prime subtype into the full prime subtype. -/
def bothZeroPrimeIncl (P : Finset ℕ) (a b : ℕ → ℕ)
    (p : {p // p ∈ bothZeroLabelPrimes P a b}) : {p // p ∈ P} :=
  ⟨p.val, (Finset.mem_filter.mp p.property).1⟩

abbrev PairEquationSpace (P : Finset ℕ) (a b : ℕ → ℕ) :=
  PrimeResidues P × PrimeResidues (bothZeroLabelPrimes P a b)

/-- Quotient each local residue pair by its one equation, together with the
second independent coordinate at both-zero primes.  Its kernel is exactly the
underlying pair congruence condition. -/
def pairEquationLinear (P : Finset ℕ) (a b : ℕ → ℕ) :
    (PrimeResidues P × PrimeResidues P) →ₗ[ℤ] PairEquationSpace P a b where
  toFun := fun jl ↦
    (fun p ↦
      let A := a p.val
      let B := b p.val
      if A = 0 ∧ B = 0 then jl.1 p
      else if A = 0 then jl.1 p
      else if B = 0 then jl.2 p
      else (A : ZMod p.val) * jl.2 p - (B : ZMod p.val) * jl.1 p,
     fun p ↦ jl.2 (bothZeroPrimeIncl P a b p))
  map_add' x y := by
    apply Prod.ext
    · funext p
      dsimp
      split_ifs <;> try rfl
      ring
    · funext p
      rfl
  map_smul' n x := by
    apply Prod.ext
    · funext p
      dsimp
      split_ifs <;> try rfl
      simp [smul_eq_mul]
      ring
    · funext p
      rfl

/-- Regard a full-prime subtype element with both-zero labels as an element
of the both-zero prime subtype. -/
def mkBothZeroPrime (P : Finset ℕ) (a b : ℕ → ℕ)
    (p : {p // p ∈ P}) (h : a p.val = 0 ∧ b p.val = 0) :
    {p // p ∈ bothZeroLabelPrimes P a b} :=
  ⟨p.val, by
    unfold bothZeroLabelPrimes
    exact Finset.mem_filter.mpr ⟨p.property, h⟩⟩

/-- The local equation quotient is surjective when labels are below the prime
moduli and every non-both-zero equation has a nonzero coefficient. -/
theorem pairEquationLinear_surjective
    (P : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Function.Surjective (pairEquationLinear P a b) := by
  classical
  intro y
  let j : PrimeResidues P := fun p ↦
    if a p.val = 0 ∧ b p.val = 0 then y.1 p
    else if a p.val = 0 then y.1 p
    else 0
  let l : PrimeResidues P := fun p ↦
    if h : a p.val = 0 ∧ b p.val = 0 then
      y.2 (mkBothZeroPrime P a b p h)
    else if a p.val = 0 then 0
    else if b p.val = 0 then y.1 p
    else ((a p.val : ℕ) : ZMod p.val)⁻¹ * y.1 p
  refine ⟨(j, l), ?_⟩
  apply Prod.ext
  · funext p
    dsimp [pairEquationLinear, j, l]
    by_cases hboth : a p.val = 0 ∧ b p.val = 0
    · simp [hboth]
    · by_cases ha0 : a p.val = 0
      · simp [hboth, ha0]
      · by_cases hb0 : b p.val = 0
        · simp [hboth, ha0, hb0]
        · letI : Fact p.val.Prime := ⟨hprime p.val p.property⟩
          have hapos : 0 < a p.val := Nat.pos_of_ne_zero ha0
          have hap : a p.val < p.val := (ha p.val p.property).trans (hKp p.val p.property)
          have hane : ((a p.val : ℕ) : ZMod p.val) ≠ 0 :=
            natCast_zmod_ne_zero_of_pos_of_lt hapos hap
          simp [j, l, hboth, ha0, hb0, hane]
  · funext p
    have hpzero : a p.val = 0 ∧ b p.val = 0 :=
      (Finset.mem_filter.mp p.property).2
    change l (bothZeroPrimeIncl P a b p) = y.2 p
    have hpzero' :
        a (bothZeroPrimeIncl P a b p).val = 0 ∧
          b (bothZeroPrimeIncl P a b p).val = 0 := by
      simpa [bothZeroPrimeIncl] using hpzero
    simp only [l, mkBothZeroPrime, bothZeroPrimeIncl, dif_pos hpzero]

/-- Compose CRT reduction with the local quotient.  This map's kernel is the
actual underlying pair-congruence lattice. -/
def globalPairEquationLinear (P : Finset ℕ) (a b : ℕ → ℕ) :
    (Fin 2 → ℤ) →ₗ[ℤ] PairEquationSpace P a b :=
  (pairEquationLinear P a b).comp (pairCRTLinear P)

/-- The global pair-equation map is surjective. -/
theorem globalPairEquationLinear_surjective
    (P : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Function.Surjective (globalPairEquationLinear P a b) :=
  (pairEquationLinear_surjective P a b hprime ha hb hKp).comp
    (pairCRTLinear_surjective P hprime)

/-- The simultaneous prime residue space has cardinality the prime product. -/
theorem natCard_primeResidues (P : Finset ℕ) :
    Nat.card (PrimeResidues P) = primeProduct P := by
  classical
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  simpa [primeProduct] using Finset.prod_attach P (fun p ↦ p)

/-- The pair-equation target has cardinality `q q₀₀`. -/
theorem natCard_pairEquationSpace (P : Finset ℕ) (a b : ℕ → ℕ) :
    Nat.card (PairEquationSpace P a b) =
      primeProduct P * pairBothZeroProduct P a b := by
  rw [Nat.card_prod, natCard_primeResidues, natCard_primeResidues]
  rfl

/-- The actual underlying pair-congruence lattice. -/
def globalPairLattice (P : Finset ℕ) (a b : ℕ → ℕ) :
    Submodule ℤ (Fin 2 → ℤ) := LinearMap.ker (globalPairEquationLinear P a b)

/-- The quotient index of the global pair lattice is exactly `q q₀₀`. -/
theorem globalPairLattice_index
    (P : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Nat.card ((Fin 2 → ℤ) ⧸ globalPairLattice P a b) =
      primeProduct P * pairBothZeroProduct P a b := by
  letI : ∀ p : {p // p ∈ P}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val p.property).ne_zero⟩
  letI : ∀ p : {p // p ∈ bothZeroLabelPrimes P a b}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val (Finset.mem_filter.mp p.property).1).ne_zero⟩
  letI : Finite (PairEquationSpace P a b) := inferInstance
  let f := globalPairEquationLinear P a b
  have hf : Function.Surjective f :=
    globalPairEquationLinear_surjective P a b hprime ha hb hKp
  calc
    Nat.card ((Fin 2 → ℤ) ⧸ globalPairLattice P a b) =
        Nat.card (PairEquationSpace P a b) := by
      exact kernel_quotient_natCard_eq f hf
    _ = primeProduct P * pairBothZeroProduct P a b :=
      natCard_pairEquationSpace P a b

/-- The pair lattice has a two-element integer basis. -/
noncomputable def globalPairLatticeBasis
    (P : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Basis (Fin 2) ℤ (globalPairLattice P a b) := by
  letI : ∀ p : {p // p ∈ P}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val p.property).ne_zero⟩
  letI : ∀ p : {p // p ∈ bothZeroLabelPrimes P a b}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val (Finset.mem_filter.mp p.property).1).ne_zero⟩
  letI : Finite (PairEquationSpace P a b) := inferInstance
  let f := globalPairEquationLinear P a b
  have hf : Function.Surjective f :=
    globalPairEquationLinear_surjective P a b hprime ha hb hKp
  exact kernelFinTwoBasis f hf

end OpenProofs.Lib.P394Imported
end

/- Source unit: ForcedPairResidueKernel.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ForcedPairResidueKernel.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Pair-congruence lattices with additional forced local origins
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- Inclusion of a forced-prime subtype into the full prime subtype. -/
def forcedPrimeIncl {P F : Finset ℕ} (hFP : F ⊆ P)
    (p : {p // p ∈ F}) : {p // p ∈ P} := ⟨p.val, hFP p.property⟩

abbrev ForcedPairEquationSpace (P F : Finset ℕ) :=
  PrimeResidues P × PrimeResidues F

/-- At forced primes output both coordinates; elsewhere output the single
root-label equation coordinate. -/
def forcedPairEquationLinear (P F : Finset ℕ) (a b : ℕ → ℕ)
    (hFP : F ⊆ P) :
    (PrimeResidues P × PrimeResidues P) →ₗ[ℤ]
      ForcedPairEquationSpace P F where
  toFun := fun jl ↦
    (fun p ↦
      if p.val ∈ F then jl.1 p
      else if a p.val = 0 then jl.1 p
      else if b p.val = 0 then jl.2 p
      else (a p.val : ZMod p.val) * jl.2 p -
        (b p.val : ZMod p.val) * jl.1 p,
     fun p ↦ jl.2 (forcedPrimeIncl hFP p))
  map_add' x y := by
    apply Prod.ext
    · funext p
      dsimp
      split_ifs <;> try rfl
      ring
    · funext p
      rfl
  map_smul' n x := by
    apply Prod.ext
    · funext p
      dsimp
      split_ifs <;> try rfl
      simp
      ring
    · funext p
      rfl

/-- Regard a full-prime element known to be forced as a forced-prime subtype. -/
def mkForcedPrime {P F : Finset ℕ} (p : {p // p ∈ P}) (hpF : p.val ∈ F) :
    {p // p ∈ F} := ⟨p.val, hpF⟩

/-- The forced local equation quotient is surjective when every both-zero
label prime is forced. -/
theorem forcedPairEquationLinear_surjective
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Function.Surjective (forcedPairEquationLinear P F a b hFP) := by
  classical
  intro y
  let j : PrimeResidues P := fun p ↦
    if p.val ∈ F then y.1 p
    else if a p.val = 0 then y.1 p
    else 0
  let l : PrimeResidues P := fun p ↦
    if hpF : p.val ∈ F then y.2 (mkForcedPrime p hpF)
    else if a p.val = 0 then 0
    else if b p.val = 0 then y.1 p
    else (a p.val : ZMod p.val)⁻¹ * y.1 p
  refine ⟨(j, l), ?_⟩
  apply Prod.ext
  · funext p
    dsimp [forcedPairEquationLinear, j, l]
    by_cases hpF : p.val ∈ F
    · simp [hpF]
    · have hnotboth : ¬(a p.val = 0 ∧ b p.val = 0) := by
        intro hz
        exact hpF (hzeroF (Finset.mem_filter.mpr ⟨p.property, hz⟩))
      by_cases ha0 : a p.val = 0
      · simp [hpF, ha0]
      · by_cases hb0 : b p.val = 0
        · simp [hpF, ha0, hb0]
        · letI : Fact p.val.Prime := ⟨hprime p.val p.property⟩
          have hapos : 0 < a p.val := Nat.pos_of_ne_zero ha0
          have hap : a p.val < p.val :=
            (ha p.val p.property).trans (hKp p.val p.property)
          have hane : (a p.val : ZMod p.val) ≠ 0 :=
            natCast_zmod_ne_zero_of_pos_of_lt hapos hap
          simp [j, l, hpF, ha0, hb0, hane]
  · funext p
    change l (forcedPrimeIncl hFP p) = y.2 p
    have hpF' : (forcedPrimeIncl hFP p).val ∈ F := p.property
    simp only [l, mkForcedPrime, forcedPrimeIncl, dif_pos p.property]

/-- Global forced pair residue map. -/
def globalForcedPairEquationLinear (P F : Finset ℕ) (a b : ℕ → ℕ)
    (hFP : F ⊆ P) :
    (Fin 2 → ℤ) →ₗ[ℤ] ForcedPairEquationSpace P F :=
  (forcedPairEquationLinear P F a b hFP).comp (pairCRTLinear P)

theorem globalForcedPairEquationLinear_surjective
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Function.Surjective (globalForcedPairEquationLinear P F a b hFP) :=
  (forcedPairEquationLinear_surjective P F a b hFP hzeroF hprime ha hb hKp).comp
    (pairCRTLinear_surjective P hprime)

/-- Forced pair lattice. -/
def globalForcedPairLattice (P F : Finset ℕ) (a b : ℕ → ℕ)
    (hFP : F ⊆ P) : Submodule ℤ (Fin 2 → ℤ) :=
  LinearMap.ker (globalForcedPairEquationLinear P F a b hFP)

/-- Its exact quotient index is `(∏P)(∏F)`. -/
theorem globalForcedPairLattice_index
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Nat.card ((Fin 2 → ℤ) ⧸ globalForcedPairLattice P F a b hFP) =
      primeProduct P * primeProduct F := by
  letI : ∀ p : {p // p ∈ P}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val p.property).ne_zero⟩
  letI : ∀ p : {p // p ∈ F}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val (hFP p.property)).ne_zero⟩
  letI : Finite (ForcedPairEquationSpace P F) := inferInstance
  let f := globalForcedPairEquationLinear P F a b hFP
  have hf : Function.Surjective f :=
    globalForcedPairEquationLinear_surjective P F a b hFP hzeroF hprime ha hb hKp
  calc
    Nat.card ((Fin 2 → ℤ) ⧸ globalForcedPairLattice P F a b hFP) =
        Nat.card (ForcedPairEquationSpace P F) := kernel_quotient_natCard_eq f hf
    _ = primeProduct P * primeProduct F := by
      rw [Nat.card_prod, natCard_primeResidues, natCard_primeResidues]

/-- The forced lattice has a two-element integer basis. -/
noncomputable def globalForcedPairLatticeBasis
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p) :
    Basis (Fin 2) ℤ (globalForcedPairLattice P F a b hFP) := by
  letI : ∀ p : {p // p ∈ P}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val p.property).ne_zero⟩
  letI : ∀ p : {p // p ∈ F}, NeZero p.val :=
    fun p ↦ ⟨(hprime p.val (hFP p.property)).ne_zero⟩
  letI : Finite (ForcedPairEquationSpace P F) := inferInstance
  let f := globalForcedPairEquationLinear P F a b hFP
  have hf : Function.Surjective f :=
    globalForcedPairEquationLinear_surjective P F a b hFP hzeroF hprime ha hb hKp
  exact kernelFinTwoBasis f hf

end OpenProofs.Lib.P394Imported
end

/- Source unit: ShearBasis.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ShearBasis.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Elementary swaps and integer shears of a two-element basis
-/

open Module
open scoped Matrix

namespace OpenProofs.Lib.P394Imported

noncomputable def shearLinearEquiv {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) : M ≃ₗ[R] M := by
  let f : M →ₗ[R] M := (b.constr R) ![b 0, b 1 - n • b 0]
  let g : M →ₗ[R] M := (b.constr R) ![b 0, b 1 + n • b 0]
  have hfg : f.comp g = LinearMap.id := by
    apply b.ext
    intro i
    fin_cases i
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
  have hgf : g.comp f = LinearMap.id := by
    apply b.ext
    intro i
    fin_cases i
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
    · simp [f, g, LinearMap.comp_apply, Basis.constr_basis]
  exact {
    __ := f
    invFun := g
    left_inv := LinearMap.ext_iff.mp hgf
    right_inv := LinearMap.ext_iff.mp hfg
  }

/-- Replace the second basis vector by `v - n u`. -/
noncomputable def shearSecondBasis {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) :
    Basis (Fin 2) R M := b.map (shearLinearEquiv b n)

@[simp] theorem shearSecondBasis_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) :
    shearSecondBasis b n 0 = b 0 := by
  simp [shearSecondBasis, shearLinearEquiv, Basis.constr_basis]

@[simp] theorem shearSecondBasis_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) (n : R) :
    shearSecondBasis b n 1 = b 1 - n • b 0 := by
  simp [shearSecondBasis, shearLinearEquiv, Basis.constr_basis]

/-- Swap the two vectors of a two-element basis. -/
noncomputable def swapBasis {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) : Basis (Fin 2) R M :=
  b.reindex (Equiv.swap 0 1)

@[simp] theorem swapBasis_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) :
    swapBasis b 0 = b 1 := by
  simp [swapBasis, Basis.reindex_apply]

@[simp] theorem swapBasis_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Basis (Fin 2) R M) :
    swapBasis b 1 = b 0 := by
  simp [swapBasis, Basis.reindex_apply]

end OpenProofs.Lib.P394Imported
end

/- Source unit: NearestShear.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/NearestShear.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Centered integer remainder by nearest-integer rounding
-/

namespace OpenProofs.Lib.P394Imported

/-- Any integer can be reduced modulo a nonzero integer to absolute value at
most half the modulus. -/
theorem exists_int_shear_natAbs_le_half (x a : ℤ) (ha : a ≠ 0) :
    ∃ n : ℤ, 2 * (x - n * a).natAbs ≤ a.natAbs := by
  let n : ℤ := round ((x : ℝ) / (a : ℝ))
  refine ⟨n, ?_⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hr := abs_sub_round ((x : ℝ) / (a : ℝ))
  have hin : ((x - n * a : ℤ) : ℝ) =
      (a : ℝ) * ((x : ℝ) / (a : ℝ) - (n : ℝ)) := by
    rw [Int.cast_sub, Int.cast_mul]
    field_simp [haR]
  have hid : |((x - n * a : ℤ) : ℝ)| =
      |(a : ℝ)| * |(x : ℝ) / (a : ℝ) - (n : ℝ)| := by
    rw [hin, abs_mul]
  have hreal : 2 * |((x - n * a : ℤ) : ℝ)| ≤ |(a : ℝ)| := by
    rw [hid]
    have haabs : 0 ≤ |(a : ℝ)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hr haabs]
  have hcast : (2 * (x - n * a).natAbs : ℝ) ≤ (a.natAbs : ℝ) := by
    push_cast
    simpa [Int.natCast_natAbs, Int.cast_abs] using hreal
  exact_mod_cast hcast

end OpenProofs.Lib.P394Imported
end

/- Source unit: MinimalIntegralBasis.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/MinimalIntegralBasis.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Existence of a sup-norm reduced basis for an integral rank-two lattice
-/

open Module

namespace OpenProofs.Lib.P394Imported

/-- Integer sup height in dimension two. -/
def intSupHeight2 (x : Fin 2 → ℤ) : ℕ := max (x 0).natAbs (x 1).natAbs

lemma intSupHeight2_pos_iff (x : Fin 2 → ℤ) : 0 < intSupHeight2 x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst x
    simp [intSupHeight2] at h
  · intro hx
    by_contra h
    have hzero : intSupHeight2 x = 0 := Nat.eq_zero_of_not_pos h
    have h0 : x 0 = 0 := by
      apply Int.natAbs_eq_zero.mp
      exact Nat.eq_zero_of_le_zero (le_max_left _ _ |>.trans_eq hzero)
    have h1 : x 1 = 0 := by
      apply Int.natAbs_eq_zero.mp
      exact Nat.eq_zero_of_le_zero (le_max_right _ _ |>.trans_eq hzero)
    apply hx
    funext i
    fin_cases i
    · exact h0
    · exact h1

/-- Among all two-element integer bases of a fixed rank-two module, one has a
minimal first-vector sup height. -/
theorem exists_basis_minimal_first_height
    {M : Type*} [AddCommGroup M] [Module ℤ M]
    (coord : M →ₗ[ℤ] (Fin 2 → ℤ)) (b₀ : Basis (Fin 2) ℤ M)
    (hcoord : Function.Injective coord) :
    ∃ b : Basis (Fin 2) ℤ M,
      (∀ c : Basis (Fin 2) ℤ M,
        intSupHeight2 (coord (b 0)) ≤ intSupHeight2 (coord (c 0))) ∧
      0 < intSupHeight2 (coord (b 0)) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ b : Basis (Fin 2) ℤ M, intSupHeight2 (coord (b 0)) = n
  have hP : ∃ n, P n :=
    ⟨intSupHeight2 (coord (b₀ 0)), b₀, rfl⟩
  let n := Nat.find hP
  obtain ⟨b, hb⟩ := Nat.find_spec hP
  refine ⟨b, ?_, ?_⟩
  · intro c
    rw [hb]
    exact Nat.find_min' hP ⟨c, rfl⟩
  · apply (intSupHeight2_pos_iff (coord (b 0))).mpr
    exact fun hz ↦ (b.ne_zero 0) (hcoord (by simpa using hz))

/-- A minimal first vector followed by one nearest-integer shear gives a basis
whose second vector is no shorter and whose height-realizing coordinate is
reduced by half. -/
theorem exists_supnorm_reduced_integral_basis
    {M : Type*} [AddCommGroup M] [Module ℤ M]
    (coord : M →ₗ[ℤ] (Fin 2 → ℤ)) (b₀ : Basis (Fin 2) ℤ M)
    (hcoord : Function.Injective coord) :
    ∃ b : Basis (Fin 2) ℤ M, ∃ L : ℕ,
      L = intSupHeight2 (coord (b 0)) ∧ 0 < L ∧
      L ≤ intSupHeight2 (coord (b 1)) ∧
      (((coord (b 0) 1).natAbs ≤ (coord (b 0) 0).natAbs ∧
          2 * (coord (b 1) 0).natAbs ≤ L) ∨
       ((coord (b 0) 0).natAbs ≤ (coord (b 0) 1).natAbs ∧
          2 * (coord (b 1) 1).natAbs ≤ L)) := by
  obtain ⟨b, hmin, hLpos⟩ :=
    exists_basis_minimal_first_height coord b₀ hcoord
  let u := coord (b 0)
  let v := coord (b 1)
  let L := intSupHeight2 u
  have hL : 0 < L := by simpa [L, u] using hLpos
  by_cases hcoordCase : (u 1).natAbs ≤ (u 0).natAbs
  · have hu0abs : (u 0).natAbs = L := by
      simp [L, intSupHeight2, max_eq_left hcoordCase]
    have hu0 : u 0 ≠ 0 := by
      intro hz
      rw [hz, Int.natAbs_zero] at hu0abs
      omega
    obtain ⟨n, hn⟩ := exists_int_shear_natAbs_le_half (v 0) (u 0) hu0
    let b' := shearSecondBasis b n
    have hb'0 : coord (b' 0) = u := by simp [b', u]
    have hb'1 : coord (b' 1) = v - n • u := by
      simp [b', u, v]
    have hsecond : L ≤ intSupHeight2 (coord (b' 1)) := by
      have hs := hmin (swapBasis b')
      simpa [L, u, hb'0] using hs
    refine ⟨b', L, ?_, hL, hsecond, Or.inl ⟨?_, ?_⟩⟩
    · simpa [hb'0, L]
    · simpa [hb'0, u] using hcoordCase
    · rw [hb'1]
      change 2 * (v 0 - n * u 0).natAbs ≤ L
      simpa [hu0abs] using hn
  · have hreverse : (u 0).natAbs ≤ (u 1).natAbs := by omega
    have hu1abs : (u 1).natAbs = L := by
      simp [L, intSupHeight2, max_eq_right hreverse]
    have hu1 : u 1 ≠ 0 := by
      intro hz
      rw [hz, Int.natAbs_zero] at hu1abs
      omega
    obtain ⟨n, hn⟩ := exists_int_shear_natAbs_le_half (v 1) (u 1) hu1
    let b' := shearSecondBasis b n
    have hb'0 : coord (b' 0) = u := by simp [b', u]
    have hb'1 : coord (b' 1) = v - n • u := by
      simp [b', u, v]
    have hsecond : L ≤ intSupHeight2 (coord (b' 1)) := by
      have hs := hmin (swapBasis b')
      simpa [L, u, hb'0] using hs
    refine ⟨b', L, ?_, hL, hsecond, Or.inr ⟨?_, ?_⟩⟩
    · simpa [hb'0, L]
    · simpa [hb'0, u] using hreverse
    · rw [hb'1]
      change 2 * (v 1 - n * u 1).natAbs ≤ L
      simpa [hu1abs] using hn

end OpenProofs.Lib.P394Imported
end

/- Source unit: FundamentalCellCount.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/FundamentalCellCount.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Finite packing by translates of a fundamental domain
-/

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace OpenProofs.Lib.P394Imported

/-- A finite collection of lattice translates of a fundamental domain has
measure `|A| μ(F)`.  Consequently, if all those cells lie in `E`, their total
measure is at most `μ(E)`. -/
theorem fundamentalDomain_finset_card_mul_measure_le
    {G α : Type*} [AddGroup G] [AddAction G α]
    [MeasurableSpace α] [MeasurableConstVAdd G α]
    {F E : Set α} {μ : Measure α} [VAddInvariantMeasure G α μ]
    (hF : IsAddFundamentalDomain G F μ) (A : Finset G)
    (hsub : (⋃ g ∈ A, g +ᵥ F) ⊆ E) :
    (A.card : ℝ≥0∞) * μ F ≤ μ E := by
  have hdisj : Set.Pairwise (↑A)
      (fun g h : G ↦ AEDisjoint μ (g +ᵥ F) (h +ᵥ F)) := by
    intro g hg h hA hne
    exact hF.aedisjoint hne
  have hmeasure : μ (⋃ g ∈ A, g +ᵥ F) =
      ∑ g ∈ A, μ (g +ᵥ F) :=
    measure_biUnion_finset₀ hdisj fun g _ ↦ hF.nullMeasurableSet_vadd g
  calc
    (A.card : ℝ≥0∞) * μ F = ∑ g ∈ A, μ (g +ᵥ F) := by
      simp [measure_vadd, nsmul_eq_mul]
    _ = μ (⋃ g ∈ A, g +ᵥ F) := hmeasure.symm
    _ ≤ μ E := measure_mono hsub

/-- Real-valued form when the containing set has finite measure. -/
theorem fundamentalDomain_finset_card_mul_measureReal_le
    {G α : Type*} [AddGroup G] [AddAction G α]
    [MeasurableSpace α] [MeasurableConstVAdd G α]
    {F E : Set α} {μ : Measure α} [VAddInvariantMeasure G α μ]
    (hF : IsAddFundamentalDomain G F μ) (A : Finset G)
    (hsub : (⋃ g ∈ A, g +ᵥ F) ⊆ E) (hE : μ E ≠ ∞) :
    (A.card : ℝ) * μ.real F ≤ μ.real E := by
  have h := fundamentalDomain_finset_card_mul_measure_le hF A hsub
  have ht := ENNReal.toReal_mono hE h
  rw [ENNReal.toReal_mul] at ht
  norm_num at ht
  exact ht

end OpenProofs.Lib.P394Imported
end

/- Source unit: ForwardFace.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ForwardFace.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Pushing a cube coefficient to a forward face
-/

namespace OpenProofs.Lib.P394Imported

/-- Maximum nonnegative time allowed by one coordinate `x + t*a`, capped by
an external time `z` in the stationary case. -/
noncomputable def forwardCap (x a z : ℝ) : ℝ :=
  if 0 < a then (1 - x) / a else if a < 0 then x / (-a) else z

lemma forwardCap_nonneg {x a z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z) :
    0 ≤ forwardCap x a z := by
  unfold forwardCap
  split_ifs with ha ha
  · exact div_nonneg (sub_nonneg.mpr hx1) ha.le
  · exact div_nonneg hx0 (neg_nonneg.mpr ha.le)
  · exact hz

lemma add_mul_mem_Icc_of_le_forwardCap {x a z t : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z)
    (ht0 : 0 ≤ t) (ht : t ≤ forwardCap x a z) :
    0 ≤ x + t * a ∧ x + t * a ≤ 1 := by
  unfold forwardCap at ht
  split_ifs at ht with ha ha
  · constructor
    · positivity
    · apply (le_div_iff₀ ha).mp at ht
      nlinarith
  · have hneg : a < 0 := ha
    constructor
    · have hpos : 0 < -a := neg_pos.mpr hneg
      apply (le_div_iff₀ hpos).mp at ht
      nlinarith
    · have hta : t * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hneg.le
      linarith
  · have ha0 : a = 0 := by linarith
    simp [ha0, hx0, hx1]

lemma add_forwardCap_mul_eq_boundary_or_stationary {x a z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + forwardCap x a z * a = 0 ∨
      x + forwardCap x a z * a = 1 ∨
      (a = 0 ∧ forwardCap x a z = z) := by
  unfold forwardCap
  split_ifs with ha ha
  · right; left
    field_simp [ne_of_gt ha]
    ring
  · left
    field_simp [ne_of_lt ha]
    ring
  · right; right
    have ha0 : a = 0 := by linarith
    exact ⟨ha0, rfl⟩

/-- Starting from `(x,y,z)∈[0,1]³`, move in direction `(a,b,-1)` until either
the last coordinate reaches zero or one of the first two reaches a cube face. -/
theorem exists_forward_face {x y z a b : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) :
    ∃ t : ℝ,
      0 ≤ t ∧ t ≤ z ∧
      (0 ≤ x + t * a ∧ x + t * a ≤ 1) ∧
      (0 ≤ y + t * b ∧ y + t * b ≤ 1) ∧
      (t = z ∨ x + t * a = 0 ∨ x + t * a = 1 ∨
        y + t * b = 0 ∨ y + t * b = 1) := by
  let ca := forwardCap x a z
  let cb := forwardCap y b z
  let t := min z (min ca cb)
  have hca0 : 0 ≤ ca := forwardCap_nonneg hx.1 hx.2 hz.1
  have hcb0 : 0 ≤ cb := forwardCap_nonneg hy.1 hy.2 hz.1
  have ht0 : 0 ≤ t := by exact le_min hz.1 (le_min hca0 hcb0)
  have htz : t ≤ z := min_le_left _ _
  have htca : t ≤ ca := (min_le_right _ _).trans (min_le_left _ _)
  have htcb : t ≤ cb := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, ht0, htz,
    add_mul_mem_Icc_of_le_forwardCap hx.1 hx.2 hz.1 ht0 htca,
    add_mul_mem_Icc_of_le_forwardCap hy.1 hy.2 hz.1 ht0 htcb, ?_⟩
  rcases min_choice z (min ca cb) with ht | ht
  · exact Or.inl ht
  · rcases min_choice ca cb with hca | hcb
    · have htcaeq : t = ca := ht.trans hca
      rcases add_forwardCap_mul_eq_boundary_or_stationary (z := z) hx.1 hx.2 with h0 | h1 | ⟨ha0, hcaz⟩
      · exact Or.inr (Or.inl (by simpa [htcaeq] using h0))
      · exact Or.inr (Or.inr (Or.inl (by simpa [htcaeq] using h1)))
      · exact Or.inl (htcaeq.trans hcaz)
    · have htcbeq : t = cb := ht.trans hcb
      rcases add_forwardCap_mul_eq_boundary_or_stationary (z := z) hy.1 hy.2 with h0 | h1 | ⟨hb0, hcbz⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [htcbeq] using h0))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [htcbeq] using h1))))
      · exact Or.inl (htcbeq.trans hcbz)

end OpenProofs.Lib.P394Imported
end

/- Source unit: ZonotopeCover.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ZonotopeCover.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Low-dimensional zonotope covers preserving the base parallelogram once
-/

open Set
open scoped Pointwise

namespace OpenProofs.Lib.P394Imported

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closed parallelogram generated by two vectors. -/
def para (a b : E) : Set E :=
  {p | ∃ x y : ℝ, x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ p = x • a + y • b}

/-- Three-generator zonotope. -/
def zono3 (a b c : E) : Set E :=
  {p | ∃ x y z : ℝ, x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ z ∈ Set.Icc 0 1 ∧
    p = x • a + y • b + z • c}

/-- Four-generator zonotope. -/
def zono4 (a b c d : E) : Set E :=
  {p | ∃ w x y z : ℝ, w ∈ Set.Icc 0 1 ∧ x ∈ Set.Icc 0 1 ∧
    y ∈ Set.Icc 0 1 ∧ z ∈ Set.Icc 0 1 ∧
    p = w • a + x • b + y • c + z • d}

lemma mem_vadd_para_iff (q a b c : E) :
    q ∈ a +ᵥ para b c ↔
      ∃ x y : ℝ, x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧
        q = a + x • b + y • c := by
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨p, ⟨x, y, hx, hy, rfl⟩, rfl⟩
    exact ⟨x, y, hx, hy, by
      simp only [vadd_eq_add]
      exact (add_assoc _ _ _).symm⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨x • b + y • c, ⟨x, y, hx, hy, rfl⟩, ?_⟩
    simp only [vadd_eq_add]
    exact (add_assoc _ _ _).symm

/-- A 3-zonotope is covered by its base parallelogram and two translates of
each side parallelogram. -/
theorem zono3_subset_five_para {a b c : E} {α β : ℝ}
    (hc : c = α • a + β • b) :
    zono3 a b c ⊆
      para a b ∪ (para b c ∪ ((a +ᵥ para b c) ∪
        (para a c ∪ (b +ᵥ para a c)))) := by
  intro p hp
  rcases hp with ⟨x, y, z, hx, hy, hz, rfl⟩
  obtain ⟨t, ht0, htz, hX, hY, hface⟩ :=
    exists_forward_face hx hy hz (a := α) (b := β)
  let X := x + t * α
  let Y := y + t * β
  let Z := z - t
  have hZ : Z ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr htz, by dsimp [Z]; linarith [hz.2]⟩
  have hrewrite : x • a + y • b + z • c = X • a + Y • b + Z • c := by
    rw [hc]
    dsimp [X, Y, Z]
    simp only [smul_add, add_smul, sub_smul, mul_smul]
    abel
  rw [hrewrite]
  rcases hface with htzEq | hX0 | hX1 | hY0 | hY1
  · have hZ0 : Z = 0 := by dsimp [Z]; linarith
    left
    exact ⟨X, Y, hX, hY, by simp [hZ0]⟩
  · right; left
    exact ⟨Y, Z, hY, hZ, by simp [X, hX0]⟩
  · right; right; left
    rw [mem_vadd_para_iff]
    exact ⟨Y, Z, hY, hZ, by simp [X, hX1, add_assoc]⟩
  · right; right; right; left
    exact ⟨X, Z, hX, hZ, by simp [Y, hY0]⟩
  · right; right; right; right
    rw [mem_vadd_para_iff]
    exact ⟨X, Z, hX, hZ, by simp [Y, hY1, add_assoc, add_comm, add_left_comm]⟩

/-- A 4-zonotope can be pushed either to its 3-generator base or to one of
four translated 3-generator side zonotopes. -/
theorem zono4_subset_five_zono3 {a b c d : E} {α β : ℝ}
    (hd : d = α • a + β • b) :
    zono4 a b c d ⊆
      zono3 a b c ∪ (zono3 b c d ∪ ((a +ᵥ zono3 b c d) ∪
        (zono3 a c d ∪ (b +ᵥ zono3 a c d)))) := by
  intro p hp
  rcases hp with ⟨w, x, y, z, hw, hx, hy, hz, rfl⟩
  obtain ⟨t, ht0, htz, hW, hX, hface⟩ :=
    exists_forward_face hw hx hz (a := α) (b := β)
  let W := w + t * α
  let X := x + t * β
  let Z := z - t
  have hZ : Z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr htz, by dsimp [Z]; linarith [hz.2]⟩
  have hrewrite : w • a + x • b + y • c + z • d =
      W • a + X • b + y • c + Z • d := by
    rw [hd]
    dsimp [W, X, Z]
    simp only [smul_add, add_smul, sub_smul, mul_smul]
    abel
  rw [hrewrite]
  rcases hface with htzEq | hW0 | hW1 | hX0 | hX1
  · have hZ0 : Z = 0 := by dsimp [Z]; linarith
    left
    exact ⟨W, X, y, hW, hX, hy, by simp [hZ0]⟩
  · right; left
    exact ⟨X, y, Z, hX, hy, hZ, by simp [W, hW0]⟩
  · right; right; left
    rw [Set.mem_vadd_set]
    refine ⟨X • b + y • c + Z • d,
      ⟨X, y, Z, hX, hy, hZ, rfl⟩, ?_⟩
    simp [W, hW1, vadd_eq_add, add_assoc]
  · right; right; right; left
    exact ⟨W, y, Z, hW, hy, hZ, by simp [X, hX0]⟩
  · right; right; right; right
    rw [Set.mem_vadd_set]
    refine ⟨W • a + y • c + Z • d,
      ⟨W, y, Z, hW, hy, hZ, rfl⟩, ?_⟩
    simp [X, hX1, vadd_eq_add, add_assoc, add_comm, add_left_comm]

end OpenProofs.Lib.P394Imported
end

/- Source unit: ZonotopeMeasure.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/ZonotopeMeasure.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Measure bounds for two-dimensional zonotopes
-/

open Set MeasureTheory Module
open scoped Pointwise ENNReal Matrix

namespace OpenProofs.Lib.P394Imported

lemma para_eq_parallelepiped (a b : Fin 2 → ℝ) :
    para a b = parallelepiped ![a, b] := by
  ext p
  rw [mem_parallelepiped_iff]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨![x, y], ?_, ?_⟩
    · constructor <;> intro i <;> fin_cases i <;>
        simp [hx.1, hx.2, hy.1, hy.2]
    · simp [Fin.sum_univ_two]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t 0, t 1, ?_, ?_, ?_⟩
    · exact ⟨ht.1 0, ht.2 0⟩
    · exact ⟨ht.1 1, ht.2 1⟩
    · simp [Fin.sum_univ_two]

lemma basisFun_addHaar_eq_volume_fin2 :
    (Pi.basisFun ℝ (Fin 2)).addHaar = volume := by
  rw [Basis.addHaar_def, Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi]

/-- Exact measure of a two-generator parallelogram. -/
theorem volume_para (a b : Fin 2 → ℝ) :
    volume (para a b) =
      ENNReal.ofReal |(Pi.basisFun ℝ (Fin 2)).det ![a, b]| := by
  rw [para_eq_parallelepiped, ← basisFun_addHaar_eq_volume_fin2]
  exact Measure.addHaar_parallelepiped (Pi.basisFun ℝ (Fin 2)) ![a, b]

lemma measure_five_union_le (μ : Measure (Fin 2 → ℝ))
    (A B C D E : Set (Fin 2 → ℝ)) :
    μ (A ∪ (B ∪ (C ∪ (D ∪ E)))) ≤
      μ A + μ B + μ C + μ D + μ E := by
  calc
    μ (A ∪ (B ∪ (C ∪ (D ∪ E)))) ≤ μ A + μ (B ∪ (C ∪ (D ∪ E))) :=
      measure_union_le _ _
    _ ≤ μ A + (μ B + μ (C ∪ (D ∪ E))) := by gcongr; exact measure_union_le _ _
    _ ≤ μ A + (μ B + (μ C + μ (D ∪ E))) := by gcongr; exact measure_union_le _ _
    _ ≤ μ A + (μ B + (μ C + (μ D + μ E))) := by gcongr; exact measure_union_le _ _
    _ = μ A + μ B + μ C + μ D + μ E := by ac_rfl

/-- Measure bound for a three-generator zonotope, retaining its designated
base parallelogram with coefficient one. -/
theorem volume_zono3_le {a b c : Fin 2 → ℝ} {α β : ℝ}
    (hc : c = α • a + β • b) :
    volume (zono3 a b c) ≤
      volume (para a b) + 2 * volume (para b c) + 2 * volume (para a c) := by
  calc
    volume (zono3 a b c) ≤ volume
        (para a b ∪ (para b c ∪ ((a +ᵥ para b c) ∪
          (para a c ∪ (b +ᵥ para a c))))) :=
      measure_mono (zono3_subset_five_para hc)
    _ ≤ volume (para a b) + volume (para b c) + volume (a +ᵥ para b c) +
          volume (para a c) + volume (b +ᵥ para a c) :=
      measure_five_union_le volume _ _ _ _ _
    _ = volume (para a b) + 2 * volume (para b c) +
          2 * volume (para a c) := by
      rw [measure_vadd, measure_vadd]
      ring

/-- Cyclic reordering does not change a three-generator zonotope. -/
lemma zono3_cycle (a b c : Fin 2 → ℝ) : zono3 a b c = zono3 b c a := by
  ext p
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
    exact ⟨y, z, x, hy, hz, hx, by module⟩
  · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
    exact ⟨z, x, y, hz, hx, hy, by module⟩

lemma para_comm (a b : Fin 2 → ℝ) : para a b = para b a := by
  ext p
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨y, x, hy, hx, by module⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨y, x, hy, hx, by module⟩

/-- Four-generator zonotope bound.  The first two generators form the unique
leading parallelogram; all other pair areas have only absolute coefficients. -/
theorem volume_zono4_le
    {a b c d : Fin 2 → ℝ} {α β γ δ η θ κ ξ : ℝ}
    (hdab : d = α • a + β • b) (hcab : c = γ • a + δ • b)
    (hbcd : b = η • c + θ • d) (hacd : a = κ • c + ξ • d) :
    volume (zono4 a b c d) ≤
      volume (para a b) + 6 * volume (para a c) +
        6 * volume (para b c) + 4 * volume (para a d) +
        4 * volume (para b d) + 4 * volume (para c d) := by
  have hcover := zono4_subset_five_zono3 (c := c) hdab
  have hraw : volume (zono4 a b c d) ≤
      volume (zono3 a b c) + 2 * volume (zono3 b c d) +
        2 * volume (zono3 a c d) := by
    calc
      volume (zono4 a b c d) ≤ volume
          (zono3 a b c ∪ (zono3 b c d ∪ ((a +ᵥ zono3 b c d) ∪
            (zono3 a c d ∪ (b +ᵥ zono3 a c d))))) := measure_mono hcover
      _ ≤ volume (zono3 a b c) + volume (zono3 b c d) +
            volume (a +ᵥ zono3 b c d) + volume (zono3 a c d) +
            volume (b +ᵥ zono3 a c d) := measure_five_union_le volume _ _ _ _ _
      _ = volume (zono3 a b c) + 2 * volume (zono3 b c d) +
            2 * volume (zono3 a c d) := by
        rw [measure_vadd, measure_vadd]
        ring
  have habc := volume_zono3_le hcab
  have hbcdBound : volume (zono3 b c d) ≤
      volume (para c d) + 2 * volume (para d b) + 2 * volume (para c b) := by
    rw [zono3_cycle]
    exact volume_zono3_le hbcd
  have hacdBound : volume (zono3 a c d) ≤
      volume (para c d) + 2 * volume (para d a) + 2 * volume (para c a) := by
    rw [zono3_cycle]
    exact volume_zono3_le hacd
  calc
    volume (zono4 a b c d) ≤
        volume (zono3 a b c) + 2 * volume (zono3 b c d) +
          2 * volume (zono3 a c d) := hraw
    _ ≤ (volume (para a b) + 2 * volume (para b c) + 2 * volume (para a c)) +
        2 * (volume (para c d) + 2 * volume (para d b) + 2 * volume (para c b)) +
        2 * (volume (para c d) + 2 * volume (para d a) + 2 * volume (para c a)) := by
      gcongr
    _ = volume (para a b) + 6 * volume (para a c) +
        6 * volume (para b c) + 4 * volume (para a d) +
        4 * volume (para b d) + 4 * volume (para c d) := by
      rw [para_comm d b, para_comm c b, para_comm d a, para_comm c a]
      ring

end OpenProofs.Lib.P394Imported
end

/- Source unit: BasisZonotopeCount.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/BasisZonotopeCount.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Packing square lattice points into the square-plus-cell zonotope
-/

open Set MeasureTheory Module Submodule
open scoped Pointwise ENNReal Matrix

namespace OpenProofs.Lib.P394Imported

/-- Fundamental cells based at lattice points in `[0,Y]²` are contained in the
four-generator zonotope generated by the two square edges and the basis. -/
theorem basis_square_cells_pack_in_zono
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ))
    (A : Finset (span ℤ (Set.range b))) {Y : ℝ}
    (hY : 0 < Y)
    (hpoint : ∀ g ∈ A, ∀ i, 0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ Y) :
    (A.card : ℝ≥0∞) * volume (ZSpan.fundamentalDomain b) ≤
      volume (zono4 ![Y, 0] ![0, Y] (b 0) (b 1)) := by
  let E : Set (Fin 2 → ℝ) := zono4 ![Y, 0] ![0, Y] (b 0) (b 1)
  have hsub : (⋃ g ∈ A, g +ᵥ ZSpan.fundamentalDomain b) ⊆ E := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨g, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hg, hp⟩
    rcases Set.mem_vadd_set.mp hp with ⟨f, hf, rfl⟩
    let w : ℝ := (g : Fin 2 → ℝ) 0 / Y
    let x : ℝ := (g : Fin 2 → ℝ) 1 / Y
    let y : ℝ := b.repr f 0
    let z : ℝ := b.repr f 1
    have hw : w ∈ Set.Icc (0 : ℝ) 1 := by
      exact ⟨div_nonneg (hpoint g hg 0).1 hY.le,
        (div_le_one hY).mpr (hpoint g hg 0).2⟩
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
      exact ⟨div_nonneg (hpoint g hg 1).1 hY.le,
        (div_le_one hY).mpr (hpoint g hg 1).2⟩
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
      have h := ((ZSpan.mem_fundamentalDomain b).mp hf) 0
      exact ⟨h.1, h.2.le⟩
    have hz : z ∈ Set.Icc (0 : ℝ) 1 := by
      have h := ((ZSpan.mem_fundamentalDomain b).mp hf) 1
      exact ⟨h.1, h.2.le⟩
    change (g : Fin 2 → ℝ) + f ∈ E
    refine ⟨w, x, y, z, hw, hx, hy, hz, ?_⟩
    have hgexpand : (g : Fin 2 → ℝ) = w • ![Y, 0] + x • ![0, Y] := by
      ext i
      fin_cases i <;> dsimp [w, x] <;> field_simp <;> ring
    have hfexpand : f = y • b 0 + z • b 1 := by
      have hsum := b.sum_repr f
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    rw [hgexpand, hfexpand]
    abel
  letI : VAddInvariantMeasure (span ℤ (Set.range b))
      (Fin 2 → ℝ) volume :=
    ⟨fun c s _ ↦ measure_preimage_add volume (c : Fin 2 → ℝ) s⟩
  exact fundamentalDomain_finset_card_mul_measure_le
    (ZSpan.isAddFundamentalDomain b volume) A hsub

/-- Combining the packing with the zonotope cover gives a sharp-leading
pair-area inequality for every real basis. -/
theorem basis_square_cells_pack_pair_areas
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ))
    (A : Finset (span ℤ (Set.range b))) {Y : ℝ}
    (hY : 0 < Y)
    (hpoint : ∀ g ∈ A, ∀ i, 0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ Y) :
    (A.card : ℝ≥0∞) * volume (ZSpan.fundamentalDomain b) ≤
      volume (para ![Y, 0] ![0, Y]) +
        6 * volume (para ![Y, 0] (b 0)) +
        6 * volume (para ![0, Y] (b 0)) +
        4 * volume (para ![Y, 0] (b 1)) +
        4 * volume (para ![0, Y] (b 1)) +
        4 * volume (para (b 0) (b 1)) := by
  let a : Fin 2 → ℝ := ![Y, 0]
  let c : Fin 2 → ℝ := ![0, Y]
  let u : Fin 2 → ℝ := b 0
  let v : Fin 2 → ℝ := b 1
  have huac : u = (u 0 / Y) • a + (u 1 / Y) • c := by
    ext i
    fin_cases i <;> dsimp [a, c] <;> field_simp <;> ring
  have hvac : v = (v 0 / Y) • a + (v 1 / Y) • c := by
    ext i
    fin_cases i <;> dsimp [a, c] <;> field_simp <;> ring
  have hcuv : c = (b.repr c 0) • u + (b.repr c 1) • v := by
    have hsum := b.sum_repr c
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm
  have hauv : a = (b.repr a 0) • u + (b.repr a 1) • v := by
    have hsum := b.sum_repr a
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm
  have hpack := basis_square_cells_pack_in_zono b A hY hpoint
  have hzono := volume_zono4_le hvac huac hcuv hauv
  exact hpack.trans (by simpa [a, c, u, v] using hzono)

/-- The fundamental-cell factor in the preceding packing inequality is the
absolute determinant of the basis. -/
theorem volume_fundamentalDomain_eq_det
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)) :
    volume.real (ZSpan.fundamentalDomain b) =
      |(Pi.basisFun ℝ (Fin 2)).det b| := by
  rw [ZSpan.measureReal_fundamentalDomain b volume (Pi.basisFun ℝ (Fin 2))]
  rw [ZSpan.fundamentalDomain_pi_basisFun]
  simp only [measureReal_def]
  rw [Real.volume_pi_Ico_toReal (by intro i; norm_num)]
  simp

lemma basisFun_det_pair (v w : Fin 2 → ℝ) :
    (Pi.basisFun ℝ (Fin 2)).det ![v, w] = v 0 * w 1 - v 1 * w 0 := by
  rw [Pi.basisFun_det]
  change Matrix.det (Matrix.of ![v, w]) = _
  rw [Matrix.det_fin_two]
  norm_num

/-- Real determinant form of `basis_square_cells_pack_pair_areas`. -/
theorem basis_square_card_mul_det_le_pair_dets
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ))
    (A : Finset (span ℤ (Set.range b))) {Y : ℝ}
    (hY : 0 < Y)
    (hpoint : ∀ g ∈ A, ∀ i, 0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ Y) :
    (A.card : ℝ) * |(Pi.basisFun ℝ (Fin 2)).det ![b 0, b 1]| ≤
      |(Pi.basisFun ℝ (Fin 2)).det ![![Y, 0], ![0, Y]]| +
        6 * |(Pi.basisFun ℝ (Fin 2)).det ![![Y, 0], b 0]| +
        6 * |(Pi.basisFun ℝ (Fin 2)).det ![![0, Y], b 0]| +
        4 * |(Pi.basisFun ℝ (Fin 2)).det ![![Y, 0], b 1]| +
        4 * |(Pi.basisFun ℝ (Fin 2)).det ![![0, Y], b 1]| +
        4 * |(Pi.basisFun ℝ (Fin 2)).det ![b 0, b 1]| := by
  have h := basis_square_cells_pack_pair_areas b A hY hpoint
  have htop :
      volume (para ![Y, 0] ![0, Y]) +
        6 * volume (para ![Y, 0] (b 0)) +
        6 * volume (para ![0, Y] (b 0)) +
        4 * volume (para ![Y, 0] (b 1)) +
        4 * volume (para ![0, Y] (b 1)) +
        4 * volume (para (b 0) (b 1)) ≠ ∞ := by
    simp [volume_para, ENNReal.add_ne_top, ENNReal.mul_ne_top]
  have ht := ENNReal.toReal_mono htop h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at ht
  norm_num [volume_para, ENNReal.toReal_add, ENNReal.mul_ne_top] at ht
  have hbmat : Matrix.of (b : Fin 2 → Fin 2 → ℝ) = ![b 0, b 1] := by
    ext i j
    fin_cases i <;> rfl
  rw [hbmat] at ht
  simpa [Pi.basisFun_det, Matrix.det] using ht

/-- Sup height of a real vector in dimension two. -/
def supHeight2 (v : Fin 2 → ℝ) : ℝ := max |v 0| |v 1|

lemma abs_coord_le_supHeight2 (v : Fin 2 → ℝ) (i : Fin 2) :
    |v i| ≤ supHeight2 v := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Coordinate-height form of the sharp-leading basis count. -/
theorem basis_square_card_mul_det_le_height
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ))
    (A : Finset (span ℤ (Set.range b))) {Y : ℝ}
    (hY : 0 < Y)
    (hpoint : ∀ g ∈ A, ∀ i, 0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ Y) :
    (A.card : ℝ) * |(Pi.basisFun ℝ (Fin 2)).det ![b 0, b 1]| ≤
      Y ^ 2 + 12 * Y * supHeight2 (b 0) +
        8 * Y * supHeight2 (b 1) +
        4 * |(Pi.basisFun ℝ (Fin 2)).det ![b 0, b 1]| := by
  have h := basis_square_card_mul_det_le_pair_dets b A hY hpoint
  simp only [basisFun_det_pair] at h ⊢
  have hYabs : |Y| = Y := abs_of_pos hY
  have hu0 := abs_coord_le_supHeight2 (b 0) 0
  have hu1 := abs_coord_le_supHeight2 (b 0) 1
  have hv0 := abs_coord_le_supHeight2 (b 1) 0
  have hv1 := abs_coord_le_supHeight2 (b 1) 1
  norm_num at h
  rw [hYabs] at h
  have hY0 := hY.le
  nlinarith

/-- Reduced-basis consequence: once the first basis vector has height `L`,
the second has height at most `D/L+2L`, and `L²≤D`, the square count has
error `O(Y/L+1)` with no corner term. -/
theorem reduced_basis_square_discrepancy
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ))
    (A : Finset (span ℤ (Set.range b))) {Y D L : ℝ}
    (hY : 0 < Y) (hD : 0 < D) (hL : 0 < L)
    (hdet : |(Pi.basisFun ℝ (Fin 2)).det ![b 0, b 1]| = D)
    (hu : supHeight2 (b 0) ≤ L)
    (hv : supHeight2 (b 1) ≤ D / L + 2 * L)
    (hmink : L ^ 2 ≤ D)
    (hpoint : ∀ g ∈ A, ∀ i, 0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ Y) :
    (A.card : ℝ) ≤ Y ^ 2 / D + 36 * (Y / L) + 4 := by
  have hcount := basis_square_card_mul_det_le_height b A hY hpoint
  rw [hdet] at hcount
  have hY0 := hY.le
  have hL0 := hL.le
  have hD0 := hD.le
  have hND : (A.card : ℝ) * D ≤
      Y ^ 2 + 28 * Y * L + 8 * Y * (D / L) + 4 * D := by
    have hhu := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 12 * Y)
    have hhv := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 8 * Y)
    nlinarith
  have hLD : L / D ≤ 1 / L := by
    apply (div_le_div_iff₀ hD hL).mpr
    field_simp [ne_of_gt hL]
    nlinarith
  have hYL : Y * L / D ≤ Y / L := by
    calc
      Y * L / D = Y * (L / D) := by ring
      _ ≤ Y * (1 / L) := mul_le_mul_of_nonneg_left hLD hY0
      _ = Y / L := by ring
  have hdivide : (A.card : ℝ) ≤
      (Y ^ 2 + 28 * Y * L + 8 * Y * (D / L) + 4 * D) / D := by
    apply (le_div_iff₀ hD).mpr
    simpa [mul_comm] using hND
  calc
    (A.card : ℝ) ≤
        (Y ^ 2 + 28 * Y * L + 8 * Y * (D / L) + 4 * D) / D := hdivide
    _ = Y ^ 2 / D + 28 * (Y * L / D) + 8 * (Y / L) + 4 := by
      field_simp
    _ ≤ Y ^ 2 / D + 36 * (Y / L) + 4 := by nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: SupNormReduction.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/SupNormReduction.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Elementary two-dimensional sup-norm basis reduction
-/

open Module
open scoped Matrix

namespace OpenProofs.Lib.P394Imported

/-- If the first coordinate realizes the height of `u`, the corresponding
coordinate of `v` has been reduced modulo `u`, and `v` is no shorter than `u`,
then the usual reduced-basis and Hermite bounds follow. -/
theorem reduced_pair_bounds_coord_zero
    {u v : Fin 2 → ℝ} {L D : ℝ}
    (hL : 0 < L) (hu : supHeight2 u = L)
    (hucoord : |u 1| ≤ |u 0|)
    (hD : |u 0 * v 1 - u 1 * v 0| = D)
    (hvred : |v 0| ≤ L / 2)
    (hmin : L ≤ supHeight2 v) :
    supHeight2 v ≤ D / L + L / 2 ∧ L ^ 2 ≤ 2 * D := by
  have hu0 : |u 0| = L := by
    simpa [supHeight2, max_eq_left hucoord] using hu
  have hu1 : |u 1| ≤ L := hu0 ▸ hucoord
  have hD0 : 0 ≤ D := by rw [← hD]; positivity
  have hrev : |u 0 * v 1| - |u 1 * v 0| ≤ D := by
    rw [← hD]
    exact abs_sub_abs_le_abs_sub _ _
  rw [abs_mul, abs_mul, hu0] at hrev
  have hcross : L * |v 1| ≤ D + L * (L / 2) := by
    have huv0 : |u 1| * |v 0| ≤ L * (L / 2) :=
      mul_le_mul hu1 hvred (abs_nonneg _) hL.le
    linarith
  have hbound1 : |v 1| ≤ D / L + L / 2 := by
    rw [show D / L + L / 2 = (D + L * (L / 2)) / L by
      field_simp]
    exact (le_div_iff₀ hL).mpr (by simpa [mul_comm] using hcross)
  have hbound0 : |v 0| ≤ D / L + L / 2 := by
    have : 0 ≤ D / L := div_nonneg hD0 hL.le
    linarith
  have hvbound : supHeight2 v ≤ D / L + L / 2 :=
    max_le hbound0 hbound1
  have hv1lower : L ≤ |v 1| := by
    rw [supHeight2, le_max_iff] at hmin
    rcases hmin with h0 | h1
    · nlinarith [hvred]
    · exact h1
  have hmain : L ^ 2 ≤ L * |v 1| := by nlinarith
  have hsmall : |u 1| * |v 0| ≤ L ^ 2 / 2 := by
    nlinarith [mul_le_mul hu1 hvred (abs_nonneg _) hL.le]
  exact ⟨hvbound, by nlinarith⟩

/-- Symmetric version when the second coordinate realizes the height. -/
theorem reduced_pair_bounds_coord_one
    {u v : Fin 2 → ℝ} {L D : ℝ}
    (hL : 0 < L) (hu : supHeight2 u = L)
    (hucoord : |u 0| ≤ |u 1|)
    (hD : |u 0 * v 1 - u 1 * v 0| = D)
    (hvred : |v 1| ≤ L / 2)
    (hmin : L ≤ supHeight2 v) :
    supHeight2 v ≤ D / L + L / 2 ∧ L ^ 2 ≤ 2 * D := by
  have hu1 : |u 1| = L := by
    simpa [supHeight2, max_eq_right hucoord] using hu
  have hu0 : |u 0| ≤ L := hu1 ▸ hucoord
  have hD0 : 0 ≤ D := by rw [← hD]; positivity
  have hrev : |u 1 * v 0| - |u 0 * v 1| ≤ D := by
    rw [← hD, abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  rw [abs_mul, abs_mul, hu1] at hrev
  have hcross : L * |v 0| ≤ D + L * (L / 2) := by
    have huv1 : |u 0| * |v 1| ≤ L * (L / 2) :=
      mul_le_mul hu0 hvred (abs_nonneg _) hL.le
    linarith
  have hbound0 : |v 0| ≤ D / L + L / 2 := by
    rw [show D / L + L / 2 = (D + L * (L / 2)) / L by
      field_simp]
    exact (le_div_iff₀ hL).mpr (by simpa [mul_comm] using hcross)
  have hbound1 : |v 1| ≤ D / L + L / 2 := by
    have : 0 ≤ D / L := div_nonneg hD0 hL.le
    linarith
  have hvbound : supHeight2 v ≤ D / L + L / 2 :=
    max_le hbound0 hbound1
  have hv0lower : L ≤ |v 0| := by
    rw [supHeight2, le_max_iff] at hmin
    rcases hmin with h0 | h1
    · exact h0
    · nlinarith [hvred]
  have hmain : L ^ 2 ≤ L * |v 0| := by nlinarith
  have hsmall : |u 0| * |v 1| ≤ L ^ 2 / 2 := by
    nlinarith [mul_le_mul hu0 hvred (abs_nonneg _) hL.le]
  exact ⟨hvbound, by nlinarith⟩

/-- The factor-two Hermite estimate from the preceding reduction still gives
the required sharp-leading discrepancy. -/
theorem reduced_basis_square_discrepancy_two
    (b : Basis (Fin 2) ℝ (Fin 2 → ℝ))
    (A : Finset (Submodule.span ℤ (Set.range b))) {Y D L : ℝ}
    (hY : 0 < Y) (hD : 0 < D) (hL : 0 < L)
    (hdet : |(Pi.basisFun ℝ (Fin 2)).det ![b 0, b 1]| = D)
    (hu : supHeight2 (b 0) ≤ L)
    (hv : supHeight2 (b 1) ≤ D / L + L / 2)
    (hmink : L ^ 2 ≤ 2 * D)
    (hpoint : ∀ g ∈ A, ∀ i, 0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ Y) :
    (A.card : ℝ) ≤ Y ^ 2 / D + 40 * (Y / L) + 4 := by
  have hcount := basis_square_card_mul_det_le_height b A hY hpoint
  rw [hdet] at hcount
  have hY0 := hY.le
  have hND : (A.card : ℝ) * D ≤
      Y ^ 2 + 16 * Y * L + 8 * Y * (D / L) + 4 * D := by
    have hhu := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 12 * Y)
    have hhv := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 8 * Y)
    nlinarith
  have hLD : L / D ≤ 2 / L := by
    apply (div_le_div_iff₀ hD hL).mpr
    field_simp [ne_of_gt hL]
    nlinarith
  have hYL : Y * L / D ≤ 2 * (Y / L) := by
    calc
      Y * L / D = Y * (L / D) := by ring
      _ ≤ Y * (2 / L) := mul_le_mul_of_nonneg_left hLD hY0
      _ = 2 * (Y / L) := by ring
  have hdivide : (A.card : ℝ) ≤
      (Y ^ 2 + 16 * Y * L + 8 * Y * (D / L) + 4 * D) / D := by
    apply (le_div_iff₀ hD).mpr
    simpa [mul_comm] using hND
  calc
    (A.card : ℝ) ≤
        (Y ^ 2 + 16 * Y * L + 8 * Y * (D / L) + 4 * D) / D := hdivide
    _ = Y ^ 2 / D + 16 * (Y * L / D) + 8 * (Y / L) + 4 := by
      field_simp
    _ ≤ Y ^ 2 / D + 40 * (Y / L) + 4 := by nlinarith

end OpenProofs.Lib.P394Imported
end

/- Source unit: IntegralBasisRealification.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/IntegralBasisRealification.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Realification of a reduced integral two-vector basis
-/

open Module
open scoped Matrix

namespace OpenProofs.Lib.P394Imported

/-- Coordinatewise cast of an integer vector to a real vector. -/
def intVecToReal (x : Fin 2 → ℤ) : Fin 2 → ℝ := fun i ↦ (x i : ℝ)

@[simp] lemma intVecToReal_apply (x : Fin 2 → ℤ) (i : Fin 2) :
    intVecToReal x i = (x i : ℝ) := rfl

lemma supHeight2_intVecToReal (x : Fin 2 → ℤ) :
    supHeight2 (intVecToReal x) = (intSupHeight2 x : ℝ) := by
  simp only [supHeight2, intSupHeight2, intVecToReal_apply]
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- The real family obtained from two integer vectors of nonzero determinant
is a basis of `ℝ²`. -/
noncomputable def realBasisOfIntPair (u v : Fin 2 → ℤ)
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) : Basis (Fin 2) ℝ (Fin 2 → ℝ) := by
  let w : Fin 2 → (Fin 2 → ℝ) := ![intVecToReal u, intVecToReal v]
  have hdetR : Matrix.det (Matrix.of w) ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [w, intVecToReal]
    exact_mod_cast hdet
  have hli : LinearIndependent ℝ w :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdetR
  exact basisOfLinearIndependentOfCardEqFinrank' w hli (by simp)

@[simp] theorem realBasisOfIntPair_zero (u v : Fin 2 → ℤ)
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    realBasisOfIntPair u v hdet 0 = intVecToReal u := by
  unfold realBasisOfIntPair
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

@[simp] theorem realBasisOfIntPair_one (u v : Fin 2 → ℤ)
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    realBasisOfIntPair u v hdet 1 = intVecToReal v := by
  unfold realBasisOfIntPair
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

lemma realBasisOfIntPair_det (u v : Fin 2 → ℤ)
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    |(Pi.basisFun ℝ (Fin 2)).det
      ![realBasisOfIntPair u v hdet 0, realBasisOfIntPair u v hdet 1]| =
      ((u 0 * v 1 - u 1 * v 0).natAbs : ℝ) := by
  rw [realBasisOfIntPair_zero, realBasisOfIntPair_one, basisFun_det_pair]
  simp only [intVecToReal_apply]
  push_cast
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
    ← Int.cast_abs, ← Int.natCast_natAbs]
  norm_num

/-- The output conditions of `exists_supnorm_reduced_integral_basis` imply the
real reduced-pair bounds of F-045. -/
theorem reduced_integral_pair_real_bounds
    (u v : Fin 2 → ℤ) (L : ℕ)
    (hL : L = intSupHeight2 u) (hLpos : 0 < L)
    (hmin : L ≤ intSupHeight2 v)
    (hred : ((u 1).natAbs ≤ (u 0).natAbs ∧ 2 * (v 0).natAbs ≤ L) ∨
      ((u 0).natAbs ≤ (u 1).natAbs ∧ 2 * (v 1).natAbs ≤ L))
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    let b := realBasisOfIntPair u v hdet
    let D : ℝ := ((u 0 * v 1 - u 1 * v 0).natAbs : ℝ)
    supHeight2 (b 1) ≤ D / (L : ℝ) + (L : ℝ) / 2 ∧
      (L : ℝ) ^ 2 ≤ 2 * D := by
  dsimp
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have huheight : supHeight2 (intVecToReal u) = (L : ℝ) := by
    rw [supHeight2_intVecToReal, hL]
  have hminR : (L : ℝ) ≤ supHeight2 (intVecToReal v) := by
    rw [supHeight2_intVecToReal]
    exact_mod_cast hmin
  rw [realBasisOfIntPair_one]
  rcases hred with ⟨hcoord, hvred⟩ | ⟨hcoord, hvred⟩
  · apply reduced_pair_bounds_coord_zero hLR huheight
    · have hcR : ((u 1).natAbs : ℝ) ≤ ((u 0).natAbs : ℝ) := by
        exact_mod_cast hcoord
      simpa [intVecToReal, Nat.cast_natAbs, Int.cast_abs] using hcR
    · simp only [intVecToReal_apply]
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
        ← Int.cast_abs, ← Int.natCast_natAbs]
      norm_num
    · have hvR : (2 : ℝ) * |(v 0 : ℝ)| ≤ (L : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hvred
      change |(v 0 : ℝ)| ≤ (L : ℝ) / 2
      nlinarith
    · exact hminR
  · apply reduced_pair_bounds_coord_one hLR huheight
    · have hcR : ((u 0).natAbs : ℝ) ≤ ((u 1).natAbs : ℝ) := by
        exact_mod_cast hcoord
      simpa [intVecToReal, Nat.cast_natAbs, Int.cast_abs] using hcR
    · simp only [intVecToReal_apply]
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
        ← Int.cast_abs, ← Int.natCast_natAbs]
      norm_num
    · have hvR : (2 : ℝ) * |(v 1 : ℝ)| ≤ (L : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hvred
      change |(v 1 : ℝ)| ≤ (L : ℝ) / 2
      nlinarith
    · exact hminR

end OpenProofs.Lib.P394Imported
end

/- Source unit: IntegralLatticeCount.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/IntegralLatticeCount.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Explicit square count for an abstract full-rank integral lattice
-/

open Module Submodule
open scoped Matrix

namespace OpenProofs.Lib.P394Imported

/-- Coordinatewise cast, as an integer-linear map into real vectors. -/
def intVecCastLinear : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℝ) where
  toFun := intVecToReal
  map_add' x y := by ext i; simp [intVecToReal]
  map_smul' n x := by ext i; simp [intVecToReal]

@[simp] theorem intVecCastLinear_apply (x : Fin 2 → ℤ) :
    intVecCastLinear x = intVecToReal x := rfl

lemma basisFunInt_det_pair (u v : Fin 2 → ℤ) :
    (Pi.basisFun ℤ (Fin 2)).det ![u, v] = u 0 * v 1 - u 1 * v 0 := by
  rw [Pi.basisFun_det]
  change Matrix.det (Matrix.of ![u, v]) = _
  rw [Matrix.det_fin_two]
  norm_num

/-- Every integer basis of a full-rank submodule has determinant magnitude
its quotient index. -/
theorem integral_submodule_basis_det_eq_index
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (b : Basis (Fin 2) ℤ Λ) :
    ((b 0 : Fin 2 → ℤ) 0 * (b 1 : Fin 2 → ℤ) 1 -
      (b 0 : Fin 2 → ℤ) 1 * (b 1 : Fin 2 → ℤ) 0).natAbs =
      Nat.card ((Fin 2 → ℤ) ⧸ Λ) := by
  have h := Submodule.natAbs_det_basis_change
    (Pi.basisFun ℤ (Fin 2)) Λ b
  have hfun : Subtype.val ∘ (b : Fin 2 → Λ) =
      ![(b 0 : Fin 2 → ℤ), (b 1 : Fin 2 → ℤ)] := by
    funext i
    fin_cases i <;> rfl
  rw [hfun, basisFunInt_det_pair] at h
  exact h

/-- A finite set of points in a full-rank integral lattice obeys the explicit
sharp-leading count after choosing the reduced basis furnished by F-047. -/
theorem integral_lattice_square_count
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (b₀ : Basis (Fin 2) ℤ Λ)
    (S : Finset Λ) {Y D : ℕ}
    (hD : 0 < D) (hindex : Nat.card ((Fin 2 → ℤ) ⧸ Λ) = D)
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    ∃ L : ℕ, 0 < L ∧
      (S.card : ℝ) ≤ (Y : ℝ) ^ 2 / (D : ℝ) +
        40 * ((Y : ℝ) / (L : ℝ)) + 4 := by
  let coord : Λ →ₗ[ℤ] (Fin 2 → ℤ) := Λ.subtype
  have hcoord : Function.Injective coord := Subtype.val_injective
  obtain ⟨b, L, hL, hLpos, hmin, hred⟩ :=
    exists_supnorm_reduced_integral_basis coord b₀ hcoord
  let u : Fin 2 → ℤ := coord (b 0)
  let v : Fin 2 → ℤ := coord (b 1)
  have hdetAbs : (u 0 * v 1 - u 1 * v 0).natAbs = D := by
    calc
      (u 0 * v 1 - u 1 * v 0).natAbs =
          Nat.card ((Fin 2 → ℤ) ⧸ Λ) := by
        simpa [u, v, coord] using integral_submodule_basis_det_eq_index Λ b
      _ = D := hindex
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro hz
    rw [hz, Int.natAbs_zero] at hdetAbs
    omega
  let bR := realBasisOfIntPair u v hdet
  have hrealBounds := reduced_integral_pair_real_bounds u v L
    (by simpa [u, coord] using hL) hLpos
    (by simpa [v, coord] using hmin)
    (by simpa [u, v, coord] using hred) hdet
  dsimp at hrealBounds
  rw [hdetAbs] at hrealBounds
  have hdetR :
      |(Pi.basisFun ℝ (Fin 2)).det ![bR 0, bR 1]| = (D : ℝ) := by
    rw [realBasisOfIntPair_det]
    exact_mod_cast hdetAbs
  have huR : supHeight2 (bR 0) = (L : ℝ) := by
    rw [realBasisOfIntPair_zero, supHeight2_intVecToReal]
    exact_mod_cast hL.symm
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  let castΛ : Λ →ₗ[ℤ] (Fin 2 → ℝ) := intVecCastLinear.comp Λ.subtype
  have hbcast : ∀ i, castΛ (b i) = bR i := by
    intro i
    fin_cases i
    · simp [castΛ, bR, u, coord]
    · simp [castΛ, bR, v, coord]
  have hmem (x : Λ) : castΛ x ∈ span ℤ (Set.range bR) := by
    have hsum := congrArg castΛ (b.sum_repr x)
    simp only [map_sum, map_zsmul] at hsum
    simp_rw [hbcast] at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
  let emb : Λ ↪ span ℤ (Set.range bR) :=
    { toFun := fun x ↦ ⟨castΛ x, hmem x⟩
      inj' := by
        intro x y hxy
        apply Subtype.ext
        ext i
        have hi := congrArg (fun z : span ℤ (Set.range bR) ↦ (z : Fin 2 → ℝ) i) hxy
        dsimp [castΛ, intVecCastLinear, intVecToReal] at hi
        exact_mod_cast hi }
  let A : Finset (span ℤ (Set.range bR)) := S.map emb
  have hcard : A.card = S.card := by
    dsimp [A]
    exact Finset.card_map emb
  have hpointR : ∀ g ∈ A, ∀ i,
      0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ (Y : ℝ) := by
    intro g hg i
    rw [Finset.mem_map] at hg
    obtain ⟨x, hxS, rfl⟩ := hg
    change (0 : ℝ) ≤ ((x : Fin 2 → ℤ) i : ℝ) ∧
      ((x : Fin 2 → ℤ) i : ℝ) ≤ (Y : ℝ)
    constructor
    · exact_mod_cast (hpoint x hxS i).1
    · exact_mod_cast (hpoint x hxS i).2
  by_cases hY : Y = 0
  · subst Y
    refine ⟨L, hLpos, ?_⟩
    have hSone : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      apply Subtype.ext
      ext i
      have hx0 := hpoint x hx i
      have hy0 := hpoint y hy i
      fin_cases i <;> omega
    norm_num
    exact_mod_cast hSone.trans (by omega : 1 ≤ 4)
  · have hYposR : (0 : ℝ) < Y := by exact_mod_cast (Nat.pos_of_ne_zero hY)
    have hcount' := reduced_basis_square_discrepancy_two bR A
      hYposR hDR hLR hdetR huR.le hrealBounds.1 hrealBounds.2 hpointR
    refine ⟨L, hLpos, ?_⟩
    rw [← hcard]
    exact hcount'

end OpenProofs.Lib.P394Imported
end

/- Source unit: TrackedIntegralLatticeCount.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/TrackedIntegralLatticeCount.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Integral lattice count retaining the selected reduced first vector
-/

open Module Submodule
open scoped Matrix

namespace OpenProofs.Lib.P394Imported

/-- Count using a specified integral basis satisfying the reduced conditions,
so the selected first vector remains available to later arguments. -/
theorem integral_lattice_square_count_of_reduced
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (b : Basis (Fin 2) ℤ Λ)
    (S : Finset Λ) {Y D L : ℕ}
    (hD : 0 < D) (hindex : Nat.card ((Fin 2 → ℤ) ⧸ Λ) = D)
    (hL : L = intSupHeight2 (b 0 : Fin 2 → ℤ)) (hLpos : 0 < L)
    (hmin : L ≤ intSupHeight2 (b 1 : Fin 2 → ℤ))
    (hred : (((b 0 : Fin 2 → ℤ) 1).natAbs ≤ ((b 0 : Fin 2 → ℤ) 0).natAbs ∧
        2 * ((b 1 : Fin 2 → ℤ) 0).natAbs ≤ L) ∨
      (((b 0 : Fin 2 → ℤ) 0).natAbs ≤ ((b 0 : Fin 2 → ℤ) 1).natAbs ∧
        2 * ((b 1 : Fin 2 → ℤ) 1).natAbs ≤ L))
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    (S.card : ℝ) ≤ (Y : ℝ) ^ 2 / (D : ℝ) +
      40 * ((Y : ℝ) / (L : ℝ)) + 4 := by
  let u : Fin 2 → ℤ := (b 0 : Fin 2 → ℤ)
  let v : Fin 2 → ℤ := (b 1 : Fin 2 → ℤ)
  have hdetAbs : (u 0 * v 1 - u 1 * v 0).natAbs = D := by
    calc
      (u 0 * v 1 - u 1 * v 0).natAbs =
          Nat.card ((Fin 2 → ℤ) ⧸ Λ) := by
        simpa [u, v] using integral_submodule_basis_det_eq_index Λ b
      _ = D := hindex
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro hz
    rw [hz, Int.natAbs_zero] at hdetAbs
    omega
  let bR := realBasisOfIntPair u v hdet
  have hrealBounds := reduced_integral_pair_real_bounds u v L
    (by simpa [u] using hL) hLpos (by simpa [v] using hmin)
    (by simpa [u, v] using hred) hdet
  dsimp at hrealBounds
  rw [hdetAbs] at hrealBounds
  have hdetR :
      |(Pi.basisFun ℝ (Fin 2)).det ![bR 0, bR 1]| = (D : ℝ) := by
    rw [realBasisOfIntPair_det]
    exact_mod_cast hdetAbs
  have huR : supHeight2 (bR 0) = (L : ℝ) := by
    rw [realBasisOfIntPair_zero, supHeight2_intVecToReal]
    exact_mod_cast hL.symm
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  let castΛ : Λ →ₗ[ℤ] (Fin 2 → ℝ) := intVecCastLinear.comp Λ.subtype
  have hbcast : ∀ i, castΛ (b i) = bR i := by
    intro i
    fin_cases i
    · simp [castΛ, bR, u]
    · simp [castΛ, bR, v]
  have hmem (x : Λ) : castΛ x ∈ span ℤ (Set.range bR) := by
    have hsum := congrArg castΛ (b.sum_repr x)
    simp only [map_sum, map_zsmul] at hsum
    simp_rw [hbcast] at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
  let emb : Λ ↪ span ℤ (Set.range bR) :=
    { toFun := fun x ↦ ⟨castΛ x, hmem x⟩
      inj' := by
        intro x y hxy
        apply Subtype.ext
        ext i
        have hi := congrArg (fun z : span ℤ (Set.range bR) ↦ (z : Fin 2 → ℝ) i) hxy
        dsimp [castΛ, intVecCastLinear, intVecToReal] at hi
        exact_mod_cast hi }
  let A : Finset (span ℤ (Set.range bR)) := S.map emb
  have hcard : A.card = S.card := by
    dsimp [A]
    exact Finset.card_map emb
  have hpointR : ∀ g ∈ A, ∀ i,
      0 ≤ (g : Fin 2 → ℝ) i ∧ (g : Fin 2 → ℝ) i ≤ (Y : ℝ) := by
    intro g hg i
    rw [Finset.mem_map] at hg
    obtain ⟨x, hxS, rfl⟩ := hg
    change (0 : ℝ) ≤ ((x : Fin 2 → ℤ) i : ℝ) ∧
      ((x : Fin 2 → ℤ) i : ℝ) ≤ (Y : ℝ)
    constructor
    · exact_mod_cast (hpoint x hxS i).1
    · exact_mod_cast (hpoint x hxS i).2
  by_cases hY : Y = 0
  · subst Y
    have hSone : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      apply Subtype.ext
      ext i
      have hx0 := hpoint x hx i
      have hy0 := hpoint y hy i
      fin_cases i <;> omega
    norm_num
    exact_mod_cast hSone.trans (by omega : 1 ≤ 4)
  · have hYposR : (0 : ℝ) < Y := by exact_mod_cast (Nat.pos_of_ne_zero hY)
    have hcount := reduced_basis_square_discrepancy_two bR A
      hYposR hDR hLR hdetR huR.le hrealBounds.1 hrealBounds.2 hpointR
    rw [← hcard]
    exact hcount

/-- Existence form retaining both the reduced integral basis and its height. -/
theorem integral_lattice_square_count_tracked
    (Λ : Submodule ℤ (Fin 2 → ℤ)) (b₀ : Basis (Fin 2) ℤ Λ)
    (S : Finset Λ) {Y D : ℕ}
    (hD : 0 < D) (hindex : Nat.card ((Fin 2 → ℤ) ⧸ Λ) = D)
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    ∃ b : Basis (Fin 2) ℤ Λ, ∃ L : ℕ,
      L = intSupHeight2 (b 0 : Fin 2 → ℤ) ∧ 0 < L ∧
      L ≤ intSupHeight2 (b 1 : Fin 2 → ℤ) ∧
      ((((b 0 : Fin 2 → ℤ) 1).natAbs ≤ ((b 0 : Fin 2 → ℤ) 0).natAbs ∧
          2 * ((b 1 : Fin 2 → ℤ) 0).natAbs ≤ L) ∨
       (((b 0 : Fin 2 → ℤ) 0).natAbs ≤ ((b 0 : Fin 2 → ℤ) 1).natAbs ∧
          2 * ((b 1 : Fin 2 → ℤ) 1).natAbs ≤ L)) ∧
      (S.card : ℝ) ≤ (Y : ℝ) ^ 2 / (D : ℝ) +
        40 * ((Y : ℝ) / (L : ℝ)) + 4 := by
  let coord : Λ →ₗ[ℤ] (Fin 2 → ℤ) := Λ.subtype
  obtain ⟨b, L, hL, hLpos, hmin, hred⟩ :=
    exists_supnorm_reduced_integral_basis coord b₀ Subtype.val_injective
  have hL' : L = intSupHeight2 (b 0 : Fin 2 → ℤ) := by simpa [coord] using hL
  have hmin' : L ≤ intSupHeight2 (b 1 : Fin 2 → ℤ) := by simpa [coord] using hmin
  have hred' :
      ((((b 0 : Fin 2 → ℤ) 1).natAbs ≤ ((b 0 : Fin 2 → ℤ) 0).natAbs ∧
          2 * ((b 1 : Fin 2 → ℤ) 0).natAbs ≤ L) ∨
       (((b 0 : Fin 2 → ℤ) 0).natAbs ≤ ((b 0 : Fin 2 → ℤ) 1).natAbs ∧
          2 * ((b 1 : Fin 2 → ℤ) 1).natAbs ≤ L)) := by
    simpa [coord] using hred
  refine ⟨b, L, hL', hLpos, hmin', hred', ?_⟩
  exact integral_lattice_square_count_of_reduced Λ b S hD hindex
    hL' hLpos hmin' hred' hpoint

end OpenProofs.Lib.P394Imported
end

/- Source unit: PairLatticeCount.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/PairLatticeCount.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# Explicit count for actual pair/Möbius lattices
-/

open Nat Finset Module Submodule

namespace OpenProofs.Lib.P394Imported

/-- Every finite set of points of the forced pair lattice in `[0,Y]²` obeys
the sharp-leading reduced-basis count with determinant `(∏P)(∏F)`. -/
theorem forced_pair_lattice_square_count
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K Y : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p)
    (S : Finset (globalForcedPairLattice P F a b hFP))
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    ∃ L : ℕ, 0 < L ∧
      (S.card : ℝ) ≤ (Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct F : ℕ) : ℝ) +
        40 * ((Y : ℝ) / (L : ℝ)) + 4 := by
  have hprodP : 0 < primeProduct P := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p hp
    exact (hprime p hp).pos
  have hprodF : 0 < primeProduct F := by
    unfold primeProduct
    apply Finset.prod_pos
    intro p hp
    exact (hprime p (hFP hp)).pos
  apply integral_lattice_square_count
    (globalForcedPairLattice P F a b hFP)
    (globalForcedPairLatticeBasis P F a b hFP hzeroF hprime ha hb hKp)
    S (by positivity)
    (globalForcedPairLattice_index P F a b hFP hzeroF hprime ha hb hKp)
    hpoint

/-- Tracked version retaining the selected reduced pair-lattice basis vector. -/
theorem forced_pair_lattice_square_count_tracked
    (P F : Finset ℕ) (a b : ℕ → ℕ) {K Y : ℕ}
    (hFP : F ⊆ P)
    (hzeroF : bothZeroLabelPrimes P a b ⊆ F)
    (hprime : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, a p < K) (hb : ∀ p ∈ P, b p < K)
    (hKp : ∀ p ∈ P, K < p)
    (S : Finset (globalForcedPairLattice P F a b hFP))
    (hpoint : ∀ x ∈ S, ∀ i,
      0 ≤ (x : Fin 2 → ℤ) i ∧ (x : Fin 2 → ℤ) i ≤ (Y : ℤ)) :
    ∃ c : Basis (Fin 2) ℤ (globalForcedPairLattice P F a b hFP), ∃ L : ℕ,
      L = intSupHeight2 (c 0 : Fin 2 → ℤ) ∧ 0 < L ∧
      L ≤ intSupHeight2 (c 1 : Fin 2 → ℤ) ∧
      (((((c 0 : Fin 2 → ℤ) 1).natAbs ≤ ((c 0 : Fin 2 → ℤ) 0).natAbs ∧
          2 * ((c 1 : Fin 2 → ℤ) 0).natAbs ≤ L) ∨
       (((c 0 : Fin 2 → ℤ) 0).natAbs ≤ ((c 0 : Fin 2 → ℤ) 1).natAbs ∧
          2 * ((c 1 : Fin 2 → ℤ) 1).natAbs ≤ L)) ∧
      (S.card : ℝ) ≤ (Y : ℝ) ^ 2 /
          ((primeProduct P * primeProduct F : ℕ) : ℝ) +
        40 * ((Y : ℝ) / (L : ℝ)) + 4) := by
  have hprodP : 0 < primeProduct P := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hprodF : 0 < primeProduct F := by
    unfold primeProduct
    exact Finset.prod_pos fun p hp ↦ (hprime p (hFP hp)).pos
  exact integral_lattice_square_count_tracked
    (globalForcedPairLattice P F a b hFP)
    (globalForcedPairLatticeBasis P F a b hFP hzeroF hprime ha hb hKp)
    S (by positivity)
    (globalForcedPairLattice_index P F a b hFP hzeroF hprime ha hb hKp)
    hpoint

end OpenProofs.Lib.P394Imported
end

/- Source unit: MixedRatio.lean -/
section
/- Adapted from Will Blair, MIT License, commit4f915a323443bfb1709a6805a013812016dca88a.
   Original path: starfleet/erdos-394/Research/MixedRatio.lean.
   Local namespace and imports isolated; see README.md and LICENSE. -/

/-!
# A rational-line obstruction for mixed CRT root pairs

The product below packages the elementary observation used to control short
vectors in pair-correlation lattices: if each prime divisor of a squarefree
modulus chooses one of finitely many slopes, then either the vector lies on one
of those rational lines or it cannot be too short.
-/

open Nat Finset

namespace OpenProofs.Lib.P394Imported

/-- All label pairs below `K`, except the identically zero pair. -/
def nonzeroLabelPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range K) ×ˢ (Finset.range K)).erase (0, 0)

/-- Product of all absolute cross-differences `|A*l-B*j|` for labels below K. -/
def ratioDifferenceProduct (K j l : ℕ) : ℕ :=
  ∏ ab ∈ nonzeroLabelPairs K, Nat.dist (ab.1 * l) (ab.2 * j)

/-- A squarefree modulus whose every prime factor divides one of the cross
Differences divides their total product. -/
theorem squarefree_dvd_ratioDifferenceProduct {q K j l : ℕ} (hq : Squarefree q)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ q →
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Nat.dist (A * l) (B * j)) :
    q ∣ ratioDifferenceProduct K j l := by
  rw [← Nat.prod_primeFactors_of_squarefree hq]
  apply Finset.prod_dvd_of_isRelPrime
  · simpa only [UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]
      using (UniqueFactorizationMonoid.pairwise_primeFactors_isRelPrime (a := q))
  · intro p hpq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    obtain ⟨A, hAK, B, hBK, hAB, hpdiv⟩ := hlocal p hp hpd
    apply hpdiv.trans
    unfold ratioDifferenceProduct
    exact Finset.dvd_prod_of_mem (s := nonzeroLabelPairs K) (a := (A, B))
      (fun ab : ℕ × ℕ ↦ Nat.dist (ab.1 * l) (ab.2 * j))
      (by
        simp only [nonzeroLabelPairs, Finset.mem_erase, ne_eq,
          Prod.mk.injEq, Finset.mem_product, Finset.mem_range]
        refine ⟨?_, hAK, hBK⟩
        rintro ⟨hA, hB⟩
        exact hAB.elim (fun ha ↦ ha hA) (fun hb ↦ hb hB))

/-- Each cross-difference is bounded by `K*M` when both coordinates are at
most `M` and both labels are below `K`. -/
theorem ratioDifference_le {K M j l A B : ℕ} (hj : j ≤ M) (hl : l ≤ M)
    (hAK : A < K) (hBK : B < K) :
    Nat.dist (A * l) (B * j) ≤ K * M := by
  have hAl : A * l ≤ K * M := by nlinarith
  have hBj : B * j ≤ K * M := by nlinarith
  rw [Nat.dist_eq_max_sub_min]
  omega

/-- The product of cross-differences has the elementary height bound
`(K*M)^(K^2)`. -/
theorem ratioDifferenceProduct_le {K M j l : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hj : j ≤ M) (hl : l ≤ M) :
    ratioDifferenceProduct K j l ≤ (K * M) ^ (K * K) := by
  unfold ratioDifferenceProduct
  calc
    (∏ ab ∈ nonzeroLabelPairs K, Nat.dist (ab.1 * l) (ab.2 * j))
        ≤ (K * M) ^ (nonzeroLabelPairs K).card := by
          apply Finset.prod_le_pow_card
          intro ab hab
          simp only [nonzeroLabelPairs, Finset.mem_erase, Finset.mem_product,
            Finset.mem_range] at hab
          exact ratioDifference_le hj hl hab.2.1 hab.2.2
    _ ≤ (K * M) ^ (K * K) := by
      apply Nat.pow_le_pow_right (mul_pos hK hM)
      calc
        (nonzeroLabelPairs K).card
            ≤ ((Finset.range K) ×ˢ (Finset.range K)).card := Finset.card_erase_le
        _ = K * K := by simp

/-- If the squarefree modulus is larger than the height bound, local slope
compatibility forces one exact rational slope over the integers. -/
theorem exists_exact_ratio_of_large_squarefree {q K M j l : ℕ}
    (hq : Squarefree q) (hK : 0 < K) (hM : 0 < M)
    (hj : j ≤ M) (hl : l ≤ M)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ q →
      ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧
        p ∣ Nat.dist (A * l) (B * j))
    (hlarge : (K * M) ^ (K * K) < q) :
    ∃ A < K, ∃ B < K, (A ≠ 0 ∨ B ≠ 0) ∧ A * l = B * j := by
  by_contra h
  push Not at h
  have hprod_pos : 0 < ratioDifferenceProduct K j l := by
    apply Finset.prod_pos
    intro ab hab
    simp only [nonzeroLabelPairs, Finset.mem_erase, Finset.mem_product,
      Finset.mem_range] at hab
    have habnz : ab.1 ≠ 0 ∨ ab.2 ≠ 0 := by
      by_contra hz
      push Not at hz
      apply hab.1
      ext <;> simp_all
    have hne : ab.1 * l ≠ ab.2 * j :=
      h ab.1 hab.2.1 ab.2 hab.2.2 habnz
    exact Nat.dist_pos_of_ne hne
  have hqdvd : q ∣ ratioDifferenceProduct K j l :=
    squarefree_dvd_ratioDifferenceProduct hq hlocal
  have hqle : q ≤ ratioDifferenceProduct K j l := Nat.le_of_dvd hprod_pos hqdvd
  have hprod_le : ratioDifferenceProduct K j l ≤ (K * M) ^ (K * K) :=
    ratioDifferenceProduct_le hK hM hj hl
  omega

end OpenProofs.Lib.P394Imported
end
