import OpenProofs.Lib.MonotoneProgressionBoundaries
import OpenProofs.Lib.MonotoneProgressionCriterion
import OpenProofs.Lib.MonotoneProgressionEnumeration

/-!
An integer permutation avoiding every monotone five-term arithmetic progression.

The recursive construction follows Theorem1 of S. Adenwalla,
https://arxiv.org/abs/2211.04451. The initial sixteen integers form one block;
all later blocks use alternating residue orders and the adjacent-block exclusion.
-/

namespace OpenProofs.Lib.MonotoneProgressionPermutations
open List

lemma mpp_enum_four (i j k l : ℕ) (hij : i < j) (_hjk : j < k) (hkl : k < l)
    (hn : 0 < mpp_level (mpp_enumerate i))
    (heij : mpp_level (mpp_enumerate i) = mpp_level (mpp_enumerate j))
    (hek : mpp_level (mpp_enumerate k) = mpp_level (mpp_enumerate i) + 1)
    (hel : mpp_level (mpp_enumerate l) = mpp_level (mpp_enumerate i) + 1) :
    ¬ (mpp_enumerate i + mpp_enumerate k = 2 * mpp_enumerate j ∧
      mpp_enumerate j + mpp_enumerate l = 2 * mpp_enumerate k) := by
  have hp : [i, j].Pairwise (fun a b => a < b) := by simp [hij]
  have hq : [k, l].Pairwise (fun a b => a < b) := by simp [hkl]
  have hs := mpp_enum_block_sublist (mpp_level (mpp_enumerate i)) [i, j] hp
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> omega)
  have ht := mpp_enum_block_sublist (mpp_level (mpp_enumerate i) + 1) [k, l] hq
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> omega)
  have hs' : [mpp_enumerate i, mpp_enumerate j] <+ mpp_blocks (mpp_level (mpp_enumerate i)) := by
    simpa [mpp_whole_block, Nat.ne_of_gt hn] using hs
  have ht' : [mpp_enumerate k, mpp_enumerate l] <+ mpp_blocks (mpp_level (mpp_enumerate i) + 1) := by
    simpa [mpp_whole_block] using ht
  exact mpp_blocks_adjacent _ _ _ _ _ hs' ht'

lemma mpp_permutation_no_five : ¬ HasMonotoneAP mpp_permutation 5 := by
  exact mpp_no_five_of_blocks mpp_enumerate (fun i => mpp_level (mpp_enumerate i))
    mpp_level_mono (fun i => mpp_level_upper _) (fun i hi => mpp_level_lower _ hi)
    mpp_enum_three mpp_enum_four

lemma mpp_bound_four :
    sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ≤ 4 :=
  mpp_upper 4 mpp_permutation mpp_permutation_no_five

end OpenProofs.Lib.MonotoneProgressionPermutations
