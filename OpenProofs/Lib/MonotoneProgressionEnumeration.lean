import OpenProofs.Lib.MonotoneProgressionPermutations

/-! A coherent enumeration of the integer blocks and its increasing block levels. -/

namespace OpenProofs.Lib.MonotoneProgressionPermutations
open List

def mpp_initial : List ℤ := [0] ++ mpp_base ++ [-1]

lemma mpp_initial_mem (z : ℤ) : z ∈ mpp_initial ↔ -8 ≤ z ∧ z < 8 := by
  norm_num [mpp_initial, mpp_base]
  omega

lemma mpp_initial_free : mpp_initial.Triplewise (fun a b c => a + c ≠ 2 * b) := by
  norm_num [mpp_initial, mpp_base, List.triplewise_cons, List.pairwise_cons]

lemma mpp_initial_nodup : mpp_initial.Nodup := by
  norm_num [mpp_initial, mpp_base]

noncomputable def mpp_prefix : ℕ → List ℤ
  | 0 => mpp_initial
  | n + 1 => mpp_prefix n ++ mpp_blocks (n + 1)

lemma mpp_prefix_mem (n : ℕ) (z : ℤ) :
    z ∈ mpp_prefix n ↔ -8 ^ (n + 1) ≤ z ∧ z < 8 ^ (n + 1) := by
  induction n with
  | zero => simpa [mpp_prefix] using mpp_initial_mem z
  | succ n ih =>
    have hp : (0 : ℤ) < 8 ^ (n + 1) := pow_pos (by norm_num) _
    rw [mpp_prefix, List.mem_append, ih, mpp_blocks_mem]
    simp only [mpp_band, pow_succ]
    simp only [pow_succ] at hp
    omega

lemma mpp_prefix_nodup (n : ℕ) : (mpp_prefix n).Nodup := by
  induction n with
  | zero => exact mpp_initial_nodup
  | succ n ih =>
    rw [mpp_prefix, List.nodup_append]
    refine ⟨ih, mpp_blocks_nodup _, ?_⟩
    intro a ha b hb he
    have ha' := (mpp_prefix_mem n a).mp ha
    have hb' := (mpp_blocks_mem (n + 1) b).mp hb
    dsimp [mpp_band] at hb'
    omega

lemma mpp_prefix_large (n : ℕ) : n < (mpp_prefix n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hb : 0 < (mpp_blocks (n + 1)).length := by rw [mpp_blocks_length]; positivity
    simp only [mpp_prefix, List.length_append]
    omega

lemma mpp_prefix_mono {n m : ℕ} (h : n ≤ m) : mpp_prefix n <+: mpp_prefix m := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step m h ih => exact ih.trans ⟨mpp_blocks (m + 1), rfl⟩

noncomputable def mpp_enumerate (i : ℕ) : ℤ := (mpp_prefix i)[i]'(mpp_prefix_large i)

lemma mpp_enum_eq (i N : ℕ) (hi : i < (mpp_prefix N).length) :
    mpp_enumerate i = (mpp_prefix N)[i] := by
  by_cases h : i ≤ N
  · exact (mpp_prefix_mono h).getElem (mpp_prefix_large i)
  · exact ((mpp_prefix_mono (by omega : N ≤ i)).getElem hi).symm

lemma mpp_enum_injective : Function.Injective mpp_enumerate := by
  intro i j he
  have hi : i < (mpp_prefix (max i j)).length := lt_of_le_of_lt (le_max_left _ _) (mpp_prefix_large _)
  have hj : j < (mpp_prefix (max i j)).length := lt_of_le_of_lt (le_max_right _ _) (mpp_prefix_large _)
  have hget : (mpp_prefix (max i j))[i]'hi = (mpp_prefix (max i j))[j]'hj := by
    rw [← mpp_enum_eq i _ hi, ← mpp_enum_eq j _ hj]
    exact he
  exact (List.getElem_inj (mpp_prefix_nodup _)).mp hget

lemma mpp_cover (z : ℤ) : ∃ N, z ∈ mpp_prefix N := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |z| (by norm_num : (1 : ℤ) < 8)
  have hp : (8 : ℤ) ^ n ≤ 8 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb := abs_lt.mp hn
  exact ⟨n, (mpp_prefix_mem n z).mpr ⟨by omega, by omega⟩⟩

lemma mpp_enum_surjective : Function.Surjective mpp_enumerate := by
  intro z
  obtain ⟨N, hz⟩ := mpp_cover z
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz
  exact ⟨i, (mpp_enum_eq i N hi).trans he⟩

noncomputable def mpp_permutation : ℕ ≃ ℤ :=
  Equiv.ofBijective mpp_enumerate ⟨mpp_enum_injective, mpp_enum_surjective⟩

lemma mpp_enum_mem_iff (i N : ℕ) :
    mpp_enumerate i ∈ mpp_prefix N ↔ i < (mpp_prefix N).length := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hi
    have hij : j = i := mpp_enum_injective ((mpp_enum_eq j N hj).trans he)
    omega
  · intro hi
    rw [mpp_enum_eq i N hi]
    exact List.getElem_mem hi

noncomputable def mpp_level (z : ℤ) : ℕ := Nat.find (mpp_cover z)

lemma mpp_level_mem (z : ℤ) : z ∈ mpp_prefix (mpp_level z) := Nat.find_spec (mpp_cover z)

lemma mpp_level_le {z : ℤ} {N : ℕ} (h : z ∈ mpp_prefix N) : mpp_level z ≤ N :=
  Nat.find_min' (mpp_cover z) h

lemma mpp_level_mono : Monotone (fun i => mpp_level (mpp_enumerate i)) := by
  intro i j hij
  have hj := (mpp_enum_mem_iff j _).mp (mpp_level_mem (mpp_enumerate j))
  apply mpp_level_le
  exact (mpp_enum_mem_iff i _).mpr (lt_of_le_of_lt hij hj)

lemma mpp_level_upper (z : ℤ) : |z| ≤ 8 ^ (mpp_level z + 1) := by
  have hh := (mpp_prefix_mem _ z).mp (mpp_level_mem z)
  exact abs_le.mpr ⟨hh.1, hh.2.le⟩

lemma mpp_level_lower (z : ℤ) (hn : mpp_level z ≠ 0) : 8 ^ mpp_level z ≤ |z| := by
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  by_contra hh
  have hb : |z| < 8 ^ (n + 1) := by rw [he] at hh; exact lt_of_not_ge hh
  have hz := abs_lt.mp hb
  have hm := mpp_level_le ((mpp_prefix_mem n z).mpr ⟨hz.1.le, hz.2⟩)
  omega


lemma mpp_enum_sublist (N : ℕ) (L : List ℕ) (hp : L.Pairwise (fun i j => i < j))
    (hb : ∀ i ∈ L, i < (mpp_prefix N).length) :
    L.map mpp_enumerate <+ mpp_prefix N := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let g : Fin (L.map mpp_enumerate).length → Fin (mpp_prefix N).length := fun i =>
    ⟨L.get ⟨i.val, by simpa using i.isLt⟩, hb _ (List.get_mem _ _)⟩
  have hg : StrictMono g := by
    intro i j hij
    exact hp.rel_get_of_lt (a := ⟨i.val, by simpa using i.isLt⟩)
      (b := ⟨j.val, by simpa using j.isLt⟩) hij
  refine ⟨OrderEmbedding.ofStrictMono g hg, ?_⟩
  intro i
  simp only [List.get_eq_getElem, List.getElem_map]
  exact mpp_enum_eq _ N _

lemma mpp_sublist_right {L A B : List ℤ} (hs : L <+ A ++ B)
    (hno : ∀ z ∈ L, z ∉ A) : L <+ B := by
  obtain ⟨L1, L2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hs
  have hnil : L1 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    exact hno z (List.mem_append_left _ hz) (h1.subset hz)
  simpa only [hnil, List.nil_append] using h2

lemma mpp_sub_triple {L K : List ℤ} {p : ℤ → ℤ → ℤ → Prop}
    (hs : L <+ K) (hp : K.Triplewise p) : L.Triplewise p := by
  revert hp
  induction hs with
  | slnil => intro _; exact .nil
  | cons a hs ih => intro hp; exact ih (List.triplewise_cons.mp hp).2
  | cons_cons a hs ih =>
    intro hp
    have hh := List.triplewise_cons.mp hp
    exact .cons (hh.1.sublist hs) (ih hh.2)

noncomputable def mpp_whole_block (N : ℕ) : List ℤ := if N = 0 then mpp_initial else mpp_blocks N

lemma mpp_whole_free (N : ℕ) :
    (mpp_whole_block N).Triplewise (fun a b c => a + c ≠ 2 * b) := by
  unfold mpp_whole_block
  split
  · exact mpp_initial_free
  · exact mpp_blocks_free N

lemma mpp_enum_block_sublist (N : ℕ) (L : List ℕ) (hp : L.Pairwise (fun i j => i < j))
    (hlev : ∀ i ∈ L, mpp_level (mpp_enumerate i) = N) :
    L.map mpp_enumerate <+ mpp_whole_block N := by
  have hs : L.map mpp_enumerate <+ mpp_prefix N := by
    apply mpp_enum_sublist N L hp
    intro i hi
    apply (mpp_enum_mem_iff i N).mp
    rw [← hlev i hi]
    exact mpp_level_mem _
  cases N with
  | zero => exact hs
  | succ n =>
    change L.map mpp_enumerate <+ mpp_blocks (n + 1)
    apply mpp_sublist_right hs
    intro z hz hzold
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have he := hlev i hi
    have hm := mpp_level_le hzold
    omega

lemma mpp_enum_three (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (heij : mpp_level (mpp_enumerate i) = mpp_level (mpp_enumerate j))
    (hejk : mpp_level (mpp_enumerate j) = mpp_level (mpp_enumerate k)) :
    mpp_enumerate i + mpp_enumerate k ≠ 2 * mpp_enumerate j := by
  have hp : [i, j, k].Pairwise (fun a b => a < b) := by simp [hij, hjk, lt_trans hij hjk]
  have hs := mpp_enum_block_sublist (mpp_level (mpp_enumerate i)) [i, j, k] hp
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> omega)
  have hh := mpp_sub_triple hs (mpp_whole_free _)
  exact List.triplewise_triple.mp hh

end OpenProofs.Lib.MonotoneProgressionPermutations
