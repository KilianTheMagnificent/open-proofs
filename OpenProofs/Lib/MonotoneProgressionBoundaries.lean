import OpenProofs.Lib.MonotoneProgressionPermutations

/-! Ordered residue groups and the exclusion of four terms across adjacent blocks. -/

namespace OpenProofs.Lib.MonotoneProgressionPermutations
open List

lemma mpp_subpairs (L : List ℤ) : L.Pairwise (fun a b => [a, b] <+ L) := by
  exact List.pairwise_iff_forall_sublist.mpr (fun h => h)

lemma mpp_pair_indices (L : List ℤ) (hL : L.Nodup) :
    L.Pairwise (fun a b => L.idxOf a < L.idxOf b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [hL.idxOf_getElem] using hij

lemma mpp_groups_pairs (R X : List ℤ) (hR : R.Nodup)
    (hbound : ∀ r ∈ R, 0 ≤ r ∧ r < 8) :
    (mpp_groups R X).Pairwise (fun a b =>
      (a % 8 = b % 8 → [a / 8, b / 8] <+ X) ∧
      (a % 8 ≠ b % 8 → [a % 8, b % 8] <+ R)) := by
  rw [mpp_groups, List.pairwise_flatMap]
  constructor
  · intro r hr
    have hrb := hbound r hr
    rw [List.pairwise_map]
    apply (mpp_subpairs X).imp
    intro x y hxy
    have hxm : (8 * x + r) % 8 = r := by omega
    have hym : (8 * y + r) % 8 = r := by omega
    have hxd : (8 * x + r) / 8 = x := by omega
    have hyd : (8 * y + r) / 8 = y := by omega
    simp only [hxm, hym, hxd, hyd]
    exact ⟨fun _ => hxy, fun h => (h rfl).elim⟩
  · apply (hR.and (mpp_subpairs R)).imp_of_mem
    intro r s hr hs hrs a ha b hb
    have hrb := hbound r hr
    have hsb := hbound s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    have hxm : (8 * x + r) % 8 = r := by omega
    have hym : (8 * y + s) % 8 = s := by omega
    simp only [hxm, hym]
    exact ⟨fun he => (hrs.1 he).elim, fun _ => hrs.2⟩

def mpp_resrank (z : ℤ) : ℕ := mpp_residues.idxOf (z % 8)

lemma mpp_resrank_four_small : ∀ a d : Fin 8, d ≠ 0 →
    (mpp_resrank a.val < mpp_resrank ((a.val : ℤ) + d.val) ∧
      mpp_resrank ((a.val : ℤ) + 2 * d.val) < mpp_resrank ((a.val : ℤ) + 3 * d.val)) ∨
    (mpp_resrank ((a.val : ℤ) + d.val) < mpp_resrank a.val ∧
      mpp_resrank ((a.val : ℤ) + 3 * d.val) < mpp_resrank ((a.val : ℤ) + 2 * d.val)) := by
  decide

lemma mpp_resrank_four (a d : ℤ) (hd : d % 8 ≠ 0) :
    (mpp_resrank a < mpp_resrank (a + d) ∧
      mpp_resrank (a + 2 * d) < mpp_resrank (a + 3 * d)) ∨
    (mpp_resrank (a + d) < mpp_resrank a ∧
      mpp_resrank (a + 3 * d) < mpp_resrank (a + 2 * d)) := by
  let x : Fin 8 := ⟨(a % 8).toNat, by omega⟩
  let y : Fin 8 := ⟨(d % 8).toNat, by omega⟩
  have hy : y ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    dsimp [y] at hh
    omega
  have hxv : (x.val : ℤ) = a % 8 := by dsimp [x]; omega
  have hyv : (y.val : ℤ) = d % 8 := by dsimp [y]; omega
  have h := mpp_resrank_four_small x y hy
  rw [hxv, hyv] at h
  have he (k : ℤ) : mpp_resrank (a + k * d) = mpp_resrank (a % 8 + k * (d % 8)) := by
    simp [mpp_resrank, Int.add_emod, Int.mul_emod]
  have he0 : mpp_resrank a = mpp_resrank (a % 8) := by simp [mpp_resrank]
  have he1 : mpp_resrank (a + d) = mpp_resrank (a % 8 + d % 8) := by simpa using he 1
  rwa [← he0, ← he1, ← he 2, ← he 3] at h

lemma mpp_base_sorted : mpp_base.Pairwise (fun a b =>
    a % 8 ≠ b % 8 → mpp_resrank a < mpp_resrank b) := by
  norm_num [mpp_base, mpp_resrank, mpp_residues, List.pairwise_cons]

lemma mpp_residues_sorted : mpp_residues.Pairwise (fun a b => mpp_resrank a < mpp_resrank b) := by
  norm_num [mpp_resrank, mpp_residues, List.pairwise_cons]

lemma mpp_order_sorted (n : ℕ) : (mpp_order n).Pairwise (fun a b =>
    if n % 2 = 0 then mpp_resrank b < mpp_resrank a else mpp_resrank a < mpp_resrank b) := by
  unfold mpp_order
  split
  · simpa only [if_pos ‹_›, List.pairwise_reverse] using mpp_residues_sorted
  · simpa only [if_neg ‹_›] using mpp_residues_sorted

lemma mpp_blocks_sorted (n : ℕ) : (mpp_blocks n).Pairwise (fun a b =>
    a % 8 ≠ b % 8 →
      if n % 2 = 0 then mpp_resrank a < mpp_resrank b else mpp_resrank b < mpp_resrank a) := by
  cases n with
  | zero => exact mpp_base_sorted
  | succ n =>
    apply (mpp_groups_pairs (mpp_order n) (mpp_blocks n) (mpp_order_nodup n)
      (fun r hr => (mpp_order_mem n r).mp hr)).imp
    intro a b h hn
    have hs := List.pairwise_iff_forall_sublist.mp (mpp_order_sorted n) (h.2 hn)
    simp only [mpp_resrank, Int.emod_emod] at hs ⊢
    by_cases he : n % 2 = 0
    · have he' : (n + 1) % 2 ≠ 0 := by omega
      simpa only [if_pos he, if_neg he'] using hs
    · have he' : (n + 1) % 2 = 0 := by omega
      simpa only [if_neg he, if_pos he'] using hs

lemma mpp_cross_mod (n : ℕ) (a b c d : ℤ)
    (hab : [a, b] <+ mpp_blocks n) (hcd : [c, d] <+ mpp_blocks (n + 1))
    (h1 : a + c = 2 * b) (h2 : b + d = 2 * c) (hmod : (b - a) % 8 ≠ 0) : False := by
  have hnab : a % 8 ≠ b % 8 := by omega
  have hncd : c % 8 ≠ d % 8 := by omega
  have hsab := List.pairwise_iff_forall_sublist.mp (mpp_blocks_sorted n) hab hnab
  have hscd := List.pairwise_iff_forall_sublist.mp (mpp_blocks_sorted (n + 1)) hcd hncd
  have hor := mpp_resrank_four a (b - a) hmod
  rw [show a + (b - a) = b by omega, show a + 2 * (b - a) = c by omega,
    show a + 3 * (b - a) = d by omega] at hor
  by_cases he : n % 2 = 0
  · have he' : (n + 1) % 2 ≠ 0 := by omega
    simp only [if_pos he, if_neg he'] at hsab hscd
    rcases hor with hh | hh <;> omega
  · have he' : (n + 1) % 2 = 0 := by omega
    simp only [if_neg he, if_pos he'] at hsab hscd
    rcases hor with hh | hh <;> omega

lemma mpp_blocks_adjacent (n : ℕ) (a b c d : ℤ)
    (hab : [a, b] <+ mpp_blocks n) (hcd : [c, d] <+ mpp_blocks (n + 1)) :
    ¬ (a + c = 2 * b ∧ b + d = 2 * c) := by
  induction n generalizing a b c d with
  | zero =>
    rintro ⟨h1, h2⟩
    by_cases hmod : (b - a) % 8 = 0
    · have ha : a ∈ mpp_base := hab.subset (by simp)
      have hb : b ∈ mpp_base := hab.subset (by simp)
      let i : Fin 14 := ⟨mpp_base.idxOf a, List.idxOf_lt_length_of_mem ha⟩
      let j : Fin 14 := ⟨mpp_base.idxOf b, List.idxOf_lt_length_of_mem hb⟩
      have hi : mpp_base.get i = a := List.idxOf_get _
      have hj : mpp_base.get j = b := List.idxOf_get _
      have hij : i < j := List.pairwise_iff_forall_sublist.mp
        (mpp_pair_indices mpp_base (mpp_blocks_nodup 0)) hab
      have he := mpp_base_adjacent i j hij
      dsimp only at he
      rw [hi, hj] at he
      have hc : c = 2 * b - a := by omega
      have hd : d = 3 * b - 2 * a := by omega
      subst c
      subst d
      apply he hmod (hcd.subset (by simp)) (hcd.subset (by simp))
      exact List.pairwise_iff_forall_sublist.mp (mpp_pair_indices _ (mpp_blocks_nodup 1)) hcd
    · exact mpp_cross_mod 0 a b c d hab hcd h1 h2 hmod
  | succ n ih =>
    rintro ⟨h1, h2⟩
    by_cases hmod : (b - a) % 8 = 0
    · have hp := List.pairwise_iff_forall_sublist.mp
        (mpp_groups_pairs (mpp_order n) (mpp_blocks n) (mpp_order_nodup n)
          (fun r hr => (mpp_order_mem n r).mp hr)) hab
      have hq := List.pairwise_iff_forall_sublist.mp
        (mpp_groups_pairs (mpp_order (n + 1)) (mpp_blocks (n + 1)) (mpp_order_nodup (n + 1))
          (fun r hr => (mpp_order_mem (n + 1) r).mp hr)) hcd
      have hp' := hp.1 (show a % 8 = b % 8 by omega)
      have hq' := hq.1 (show c % 8 = d % 8 by omega)
      exact ih _ _ _ _ hp' hq' ⟨by omega, by omega⟩
    · exact mpp_cross_mod (n + 1) a b c d hab hcd h1 h2 hmod

end OpenProofs.Lib.MonotoneProgressionPermutations
