import FormalConjectures.Paper.MonochromaticQuantumGraph
import Mathlib.Algebra.Module.Submodule.Union

/-! Test vectors for the fixed-root contraction. -/

noncomputable section
namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

abbrev TripleVector := Fin 3 → ℂ

def evaluateAt (x v : TripleVector) : ℂ := ∑ c, x c * v c

theorem evaluateAdd (x u v : TripleVector) :
    evaluateAt x (fun i => u i + v i) = evaluateAt x u + evaluateAt x v := by
  simp [evaluateAt, mul_add, Finset.sum_add_distrib]

theorem evaluateLeft (x v : TripleVector) (r : ℂ) :
    evaluateAt x (fun i => r * v i) = r * evaluateAt x v := by
  unfold evaluateAt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem evaluateRight (x v : TripleVector) (r : ℂ) :
    evaluateAt x (fun i => v i * r) = evaluateAt x v * r := by
  simp [evaluateAt, Finset.sum_mul, mul_assoc]

theorem evaluateSingle (x : TripleVector) (j : Fin 3) :
    evaluateAt x (fun i => if i = j then 1 else 0) = x j := by
  simp [evaluateAt, mul_ite]

theorem evaluateSwap (x y : TripleVector) (F : Fin 3 → Fin 3 → ℂ) :
    evaluateAt x (fun r => evaluateAt y (F r)) = evaluateAt y (fun t => evaluateAt x (fun r => F r t)) := by
  simp only [evaluateAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring

/-- One root test sees every nonzero column and has no zero coordinates. -/
theorem genericRootTest {I : Type} [Finite I] (col : I → TripleVector) :
    ∃ x : TripleVector, (∀ i, x i ≠ 0) ∧ ∀ i, col i ≠ 0 → evaluateAt x (col i) ≠ 0 := by
  classical
  let cols : Fin 3 ⊕ {i : I // col i ≠ 0} → TripleVector :=
    Sum.elim (fun k => Pi.single k 1) (fun i => col i)
  have hn (i) : cols i ≠ 0 := by
    rcases i with k | i
    · intro h
      have eq := congrFun h k
      simp [cols] at eq
    · exact i.property
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) cols hn
  let x (k : Fin 3) := f (Pi.single k 1)
  have expansion (v : TripleVector) : evaluateAt x v = f v := by
    have hv : v = ∑ k, v k • Pi.single k (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    conv_rhs => rw [hv, map_sum]
    simp only [evaluateAt, map_smul, smul_eq_mul, x, mul_comm (v _)]
  exact ⟨x, fun k => hf (.inl k), fun i hi => (expansion _).symm ▸ hf (.inr ⟨i, hi⟩)⟩

/-- Two distinct nonzero entries in a row leave a vector with all coordinates nonzero in its kernel. -/
theorem fullSupportKernel (row : TripleVector) (a b : Fin 3)
    (hab : a ≠ b) (ha : row a ≠ 0) (hb : row b ≠ 0) :
    ∃ y : TripleVector, evaluateAt y row = 0 ∧ ∀ i, y i ≠ 0 := by
  classical
  let sub := LinearMap.ker (dotProductBilin ℂ ℂ row)
  have ortho (i : Fin 3) : ∃ y ∈ sub, (LinearMap.proj i : TripleVector →ₗ[ℂ] ℂ) y ≠ 0 := by
    obtain ⟨j, hij, hj⟩ : ∃ j, i ≠ j ∧ row j ≠ 0 := by
      by_cases hi : i = a
      · exact ⟨b, hi ▸ hab, hb⟩
      · exact ⟨a, hi, ha⟩
    refine ⟨Pi.single i (row j) - Pi.single j (row i), ?_, ?_⟩
    · change dotProduct row (Pi.single i (row j) - Pi.single j (row i)) = 0
      rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]
    · simpa [Pi.single_apply, hij, hij.symm] using hj
  obtain ⟨y, hy, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists sub (fun i : Fin 3 => LinearMap.proj i) ortho
  exact ⟨y, (dotProduct_comm y row).trans hy, h⟩

/-- Using a nonzero pivot coordinate, tune one of the other coordinates independently. -/
theorem isolatedCoordinate (row : TripleVector) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : row k ≠ 0) :
    ∃ z : TripleVector, evaluateAt z row = 0 ∧ z i ≠ 0 ∧ z j = 0 := by
  refine ⟨Pi.single i (row k) - Pi.single k (row i), ?_, ?_, ?_⟩
  · change dotProduct (Pi.single i (row k) - Pi.single k (row i)) row = 0
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self]
  · simpa [Pi.single_apply, hik, hik.symm] using hk
  · simp [hij.symm, hjk]

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
