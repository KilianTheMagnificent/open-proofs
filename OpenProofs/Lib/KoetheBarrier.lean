import OpenProofs.Lib.KoethePoint
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! A bounded forward shift is nilpotent if one fixed power kills regularly
spaced blocks of basis vectors as wide as the shift. -/

namespace OpenProofs.Lib.KoetheBarrier

open KoethePoint

variable {F : Type*} [Field F]

private noncomputable abbrev basisVector (n : ℕ) : PointSpace F := Finsupp.single n 1

/-- The image of basis vector n is supported in the next D positions. -/
def ForwardBand (T : Module.End F (PointSpace F)) (D : ℕ) : Prop :=
  ∀ n i, i ∈ (T (basisVector n)).support → n < i ∧ i ≤ n + D

theorem power_persists (T : Module.End F (PointSpace F)) (v : PointSpace F)
    {a b : ℕ} (hab : a ≤ b) (h : (T^a) v = 0) : (T^b) v = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_comm, pow_add, Module.End.mul_apply, h, map_zero]

private theorem kills_vector (U : Module.End F (PointSpace F)) (v : PointSpace F)
    (h : ∀ i ∈ v.support, U (basisVector i) = 0) : U v = 0 := by
  classical
  have hv : v = ∑ i ∈ v.support, v i • basisVector i := by
    ext j
    simp [basisVector, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finsupp.mem_support_iff]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, h i hi, smul_zero]

private theorem before_barrier (T : Module.End F (PointSpace F)) {D K s : ℕ}
    (hband : ForwardBand T D) (hK : ∀ j < D, (T ^ K) (basisVector (s+j)) = 0)
    (d : ℕ) : ∀ n, n < s + D → s ≤ n + d → (T ^ (K+d)) (basisVector n) = 0 := by
  induction d with
  | zero =>
    intro n hn hsn
    have hsn' : s ≤ n := by omega
    simpa [Nat.add_sub_of_le hsn'] using hK (n-s) (by omega)
  | succ d ih =>
    intro n hn hsn
    by_cases h : s ≤ n
    · have hk := hK (n - s) (by omega)
      rw [Nat.add_sub_of_le h] at hk
      exact power_persists T _ (by omega) hk
    · rw [← Nat.add_assoc, pow_succ, Module.End.mul_apply]
      apply kills_vector
      intro i hi
      obtain ⟨hlo,hhi⟩ := hband n i hi
      exact ih i (by omega) (by omega)

/-- One uniform bound works for every basis vector, including those in the gaps. -/
theorem nilpotent_of_periodic_barriers (T : Module.End F (PointSpace F)) {D K P : ℕ}
    (hD : 0 < D) (hP : 0 < P) (hb : ForwardBand T D)
    (hkill : ∀ m j, j < D → (T ^ K) (basisVector (m*P+j)) = 0) :
    T ^ (K+P) = 0 := by
  apply Finsupp.basisSingleOne.ext
  intro n
  change (T ^ (K+P)) (basisVector n) = 0
  have hmod := Nat.mod_lt n hP
  have hdiv := Nat.div_add_mod n P
  rw [Nat.mul_comm P] at hdiv
  apply before_barrier T hb (hkill (n/P+1)) P
  · rw [Nat.add_mul, one_mul]; omega
  · rw [Nat.add_mul, one_mul]; omega

end OpenProofs.Lib.KoetheBarrier
