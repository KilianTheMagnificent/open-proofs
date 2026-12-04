import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-!
# A perfect-square lower bound for two-increasing triples

Upstream: `Arxiv.«1609.08688».maximalLength_ge_of_isSquare`.

For n = m * m, enumerate (i, j, k) in lexicographic order over Fin m cubed,
using the triple (m*i+j+1, m*i+k+1, m*j+k+1). The first differing index
makes two coordinates strictly increase. All coordinates lie in [1, n],
and the list has length m cubed. The pigeonhole bound on the first two
coordinates supplies the boundedness needed to compare this witness with
the supremum defining maximalLength.
-/

open Arxiv.«1609.08688»

namespace OpenProofs.Arxiv.«1609.08688»
namespace SquareConstruction

def squareWitnessEntry (m : ℕ) (i j k : Fin m) : Fin 3 → ℕ :=
  ![m * i.val + j.val + 1, m * i.val + k.val + 1, m * j.val + k.val + 1]

def squareWitnessList (m : ℕ) : List (Fin 3 → ℕ) :=
  (List.ofFn fun i : Fin m => i).flatMap fun i =>
    (List.ofFn fun j : Fin m => j).flatMap fun j =>
      List.ofFn fun k : Fin m => squareWitnessEntry m i j k

theorem squareCode_lt {m a b c d : ℕ} (hab : a < b) (hc : c < m) :
    m * a + c < m * b + d := by
  have h := Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr hab)
  nlinarith

theorem squareWitnessIncreasing (m : ℕ) : IsIncreasing₂ (squareWitnessList m) := by
  unfold IsIncreasing₂ squareWitnessList
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_ofFn.mpr
      intro k l hkl
      refine ⟨1, 2, by decide, ?_, ?_⟩ <;> simpa [squareWitnessEntry] using hkl
    · apply List.pairwise_ofFn.mpr
      intro j j' hjj' x hx y hy
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hy
      refine ⟨0, 2, by decide, ?_, ?_⟩
      · simpa [squareWitnessEntry] using hjj'
      · simpa [squareWitnessEntry] using squareCode_lt hjj' k.isLt (d := k'.val)
  · apply List.pairwise_ofFn.mpr
    intro i i' hii' x hx y hy
    obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j', _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hy
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · simpa [squareWitnessEntry] using squareCode_lt hii' j.isLt (d := j'.val)
    · simpa [squareWitnessEntry] using squareCode_lt hii' k.isLt (d := k'.val)

theorem squareWitnessBounds (m : ℕ) : ∀ a ∈ squareWitnessList m, Set.range a ⊆ Set.Icc 1 (m * m) := by
  intro a ha z hz
  obtain ⟨i, _, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, _, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨t, rfl⟩ := hz
  have h (u v : Fin m) : m * u.val + v.val < m * m := by
    simpa using squareCode_lt u.isLt v.isLt (d := 0)
  have h1 := h i j
  have h2 := h i k
  have h3 := h j k
  fin_cases t <;> simp [squareWitnessEntry, Set.mem_Icc] <;> omega

theorem squareWitnessLength (m : ℕ) : (squareWitnessList m).length = m ^ 3 := by
  simp [squareWitnessList, List.length_flatMap, List.map_ofFn, List.sum_ofFn, pow_succ, Nat.mul_comm]

end SquareConstruction

open SquareConstruction in
theorem maximalLength_ge_of_isSquare {n : ℕ} (h : IsSquare n) :
    n.sqrt ^ 3 ≤ maximalLength n := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.sqrt_eq]
  by_cases hm : 2 ≤ m
  · have hbounded : BddAbove {List.length s | (s : List (Fin 3 → ℕ))
        (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 (m * m)) (_ : IsIncreasing₂ s)} := by
      refine ⟨(m * m) ^ 2, ?_⟩
      rintro _ ⟨s, hrange, hinc, rfl⟩
      by_contra! hlen
      obtain ⟨i, j, hij, h0, h1⟩ := exists_pair_of_mem_Icc (by nlinarith : 2 ≤ m * m)
        hrange hlen
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge)
          (List.pairwise_iff_get.1 hinc i j hij)
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le)
          (List.pairwise_iff_get.1 hinc j i hji)
    unfold maximalLength
    rw [← squareWitnessLength m]
    exact le_csSup hbounded ⟨squareWitnessList m, squareWitnessBounds m, squareWitnessIncreasing m, rfl⟩
  · interval_cases m <;> simp [maximalLength_zero, maximalLength_one]

end OpenProofs.Arxiv.«1609.08688»
