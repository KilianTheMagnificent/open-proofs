import FormalConjectures.ErdosProblems.«195»
import Mathlib.Data.List.Triplewise

/-! Arithmetic-progression avoidance, truncation, and finite block constructions. -/

namespace OpenProofs.Lib.MonotoneProgressionPermutations
open List

lemma mpp_length_mono {f : ℕ → ℤ} {m k : ℕ} (hm : m ≤ k)
    (h : HasMonotoneAP f k) : HasMonotoneAP f m := by
  obtain ⟨l, ⟨a, d, hAP⟩, hp⟩ := h
  have hr : List.range m <+ List.range k := List.range_sublist.mpr hm
  rcases hAP with hf | hrvs
  · have hs : (List.range m).map (fun n => a + n • d) <+ l.map f := by
      rw [hf]
      exact hr.map _
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp hs
    exact ⟨l', ⟨a, d, Or.inl he.symm⟩, hp.sublist hl'⟩
  · have hs : (List.range m).reverse.map (fun n => a + n • d) <+ l.map f := by
      rw [hrvs]
      exact hr.reverse.map _
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp hs
    exact ⟨l', ⟨a, d, Or.inr he.symm⟩, hp.sublist hl'⟩

lemma mpp_upper (b : ℕ) (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f (b + 1)) :
    sSup {k : ℕ | ∀ g : ℕ ≃ ℤ, HasMonotoneAP g k} ≤ b := by
  apply csSup_le
  · exact ⟨0, fun g => ⟨[], by simp [List.IsAPOfLength], by simp⟩⟩
  intro k hk
  by_contra hn
  exact hf (mpp_length_mono (by omega) (hk f))

def mpp_base : List ℤ := [-8, -4, 4, -6, 2, -2, 6, -7, 1, -3, 5, -5, 3, 7]
def mpp_residues : List ℤ := [0, 4, 2, 6, 1, 5, 3, 7]

lemma mpp_base_free : mpp_base.Triplewise (fun a b c => a + c ≠ 2 * b) := by
  norm_num [mpp_base, List.triplewise_cons, List.pairwise_cons]

lemma mpp_residues_free :
    mpp_residues.Triplewise (fun a b c => (a + c - 2 * b) % 8 ≠ 0) := by
  norm_num [mpp_residues, List.triplewise_cons, List.pairwise_cons]

lemma mpp_residues_reverse_free :
    mpp_residues.reverse.Triplewise (fun a b c => (a + c - 2 * b) % 8 ≠ 0) := by
  rw [List.triplewise_reverse]
  exact mpp_residues_free.imp (by intros a b c h; rw [add_comm]; exact h)

noncomputable def mpp_bits : ℕ → List ℤ
  | 0 => [0]
  | n + 1 => (mpp_bits n).map (fun x => 2 * x) ++
      (mpp_bits n).map (fun x => 2 * x + 1)

lemma mpp_bits_mem (n : ℕ) (z : ℤ) : z ∈ mpp_bits n ↔ 0 ≤ z ∧ z < 2 ^ n := by
  induction n generalizing z with
  | zero => simp [mpp_bits]; omega
  | succ n ih =>
    simp only [mpp_bits, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨x, ⟨hx0, hx1⟩, rfl⟩ | ⟨x, ⟨hx0, hx1⟩, rfl⟩) <;>
        rw [pow_succ] <;> omega
    · rintro ⟨hz0, hz1⟩
      rw [pow_succ] at hz1
      by_cases he : z % 2 = 0
      · left
        exact ⟨z / 2, ⟨by omega, by omega⟩, by omega⟩
      · right
        exact ⟨z / 2, ⟨by omega, by omega⟩, by omega⟩

lemma mpp_bits_free (n : ℕ) :
    (mpp_bits n).Triplewise (fun a b c => a + c ≠ 2 * b) := by
  induction n with
  | zero => simp [mpp_bits]
  | succ n ih =>
    rw [mpp_bits, List.triplewise_append]
    refine ⟨ih.map (by intros a b c h he; apply h; omega),
      ih.map (by intros a b c h he; apply h; omega), ?_, ?_⟩
    · rintro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      apply List.pairwise_of_forall_mem_list
      rintro b hb c hc
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
      omega
    · rintro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      apply List.pairwise_of_forall_mem_list
      rintro b hb c hc
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
      omega

lemma mpp_bits_nodup (n : ℕ) : (mpp_bits n).Nodup := by
  induction n with
  | zero => simp [mpp_bits]
  | succ n ih =>
    rw [mpp_bits, List.nodup_append]
    refine ⟨List.Nodup.map (f := fun x : ℤ => 2 * x) (by intros a b h; change 2 * a = 2 * b at h; omega) ih,
      List.Nodup.map (f := fun x : ℤ => 2 * x + 1) (by intros a b h; change 2 * a + 1 = 2 * b + 1 at h; omega) ih, ?_⟩
    rintro a ha b hb he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    omega


def mpp_groups (R X : List ℤ) : List ℤ :=
  R.flatMap (fun r => X.map (fun x => 8 * x + r))

lemma mpp_groups_free (R X : List ℤ) (hR : R.Nodup)
    (hbound : ∀ r ∈ R, 0 ≤ r ∧ r < 8)
    (hmod : R.Triplewise (fun a b c => (a + c - 2 * b) % 8 ≠ 0))
    (hX : X.Triplewise (fun a b c => a + c ≠ 2 * b)) :
    (mpp_groups R X).Triplewise (fun a b c => a + c ≠ 2 * b) := by
  induction R with
  | nil => simp [mpp_groups]
  | cons r R ih =>
    have hnd := List.nodup_cons.mp hR
    have hm := List.triplewise_cons.mp hmod
    have hr := hbound r (by simp)
    have ht : ∀ s ∈ R, 0 ≤ s ∧ s < 8 := fun s hs => hbound s (by simp [hs])
    change ((X.map (fun x => 8 * x + r)) ++ mpp_groups R X).Triplewise _
    rw [List.triplewise_append]
    refine ⟨hX.map (by intros a b c h he; apply h; omega), ih hnd.2 ht hm.2, ?_, ?_⟩
    · rintro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      rw [mpp_groups, List.pairwise_flatMap]
      constructor
      · intro s hs
        have hsbound := ht s hs
        have hrs : r ≠ s := fun he => hnd.1 (he ▸ hs)
        apply List.pairwise_of_forall_mem_list
        rintro b hb c hc he
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
        omega
      · apply hm.1.imp
        rintro s t hst b hb c hc he
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
        omega
    · rintro a ha
      obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
      have hsbound := ht s hs
      have hrs : r ≠ s := fun he => hnd.1 (he ▸ hs)
      apply List.pairwise_of_forall_mem_list
      rintro b hb c hc he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
      omega

lemma mpp_groups_nodup (R X : List ℤ) (hR : R.Nodup)
    (hbound : ∀ r ∈ R, 0 ≤ r ∧ r < 8) (hX : X.Nodup) :
    (mpp_groups R X).Nodup := by
  change (mpp_groups R X).Pairwise (fun a b => a ≠ b)
  rw [mpp_groups, List.pairwise_flatMap]
  constructor
  · intro r _
    exact List.Nodup.map (f := fun x : ℤ => 8 * x + r)
      (by intros a b h; change 8 * a + r = 8 * b + r at h; omega) hX
  · apply hR.imp_of_mem
    intro r s hr hs hne a ha b hb he
    have hrb := hbound r hr
    have hsb := hbound s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    omega


lemma mpp_groups_mem (R X : List ℤ)
    (hR : ∀ r, r ∈ R ↔ 0 ≤ r ∧ r < 8) (z : ℤ) :
    z ∈ mpp_groups R X ↔ z / 8 ∈ X := by
  constructor
  · rintro hz
    obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hrb := (hR r).mp hr
    have he : (8 * x + r) / 8 = x := by omega
    rwa [he]
  · intro hz
    apply List.mem_flatMap.mpr
    refine ⟨z % 8, (hR _).mpr ⟨by omega, by omega⟩, ?_⟩
    exact List.mem_map.mpr ⟨z / 8, hz, by omega⟩

def mpp_order (n : ℕ) : List ℤ :=
  if n % 2 = 0 then mpp_residues.reverse else mpp_residues

lemma mpp_order_mem (n : ℕ) (r : ℤ) : r ∈ mpp_order n ↔ 0 ≤ r ∧ r < 8 := by
  unfold mpp_order
  split <;> simp [mpp_residues] <;> omega

lemma mpp_order_nodup (n : ℕ) : (mpp_order n).Nodup := by
  unfold mpp_order
  split <;> norm_num [mpp_residues]

lemma mpp_order_free (n : ℕ) :
    (mpp_order n).Triplewise (fun a b c => (a + c - 2 * b) % 8 ≠ 0) := by
  unfold mpp_order
  split
  · exact mpp_residues_reverse_free
  · exact mpp_residues_free

noncomputable def mpp_blocks : ℕ → List ℤ
  | 0 => mpp_base
  | n + 1 => mpp_groups (mpp_order n) (mpp_blocks n)

def mpp_band (n : ℕ) (z : ℤ) : Prop :=
  (-8 ^ (n + 1) ≤ z ∧ z < -8 ^ n) ∨ (8 ^ n ≤ z ∧ z < 8 ^ (n + 1))

lemma mpp_blocks_mem (n : ℕ) (z : ℤ) : z ∈ mpp_blocks n ↔ mpp_band n z := by
  induction n generalizing z with
  | zero => norm_num [mpp_blocks, mpp_base, mpp_band]; omega
  | succ n ih =>
    rw [mpp_blocks, mpp_groups_mem _ _ (mpp_order_mem n), ih]
    simp only [mpp_band, pow_succ]
    omega

lemma mpp_blocks_free (n : ℕ) :
    (mpp_blocks n).Triplewise (fun a b c => a + c ≠ 2 * b) := by
  induction n with
  | zero => exact mpp_base_free
  | succ n ih =>
    exact mpp_groups_free _ _ (mpp_order_nodup n)
      (fun r hr => (mpp_order_mem n r).mp hr) (mpp_order_free n) ih

lemma mpp_blocks_nodup (n : ℕ) : (mpp_blocks n).Nodup := by
  induction n with
  | zero => norm_num [mpp_blocks, mpp_base]
  | succ n ih =>
    exact mpp_groups_nodup _ _ (mpp_order_nodup n)
      (fun r hr => (mpp_order_mem n r).mp hr) ih

lemma mpp_groups_length (R X : List ℤ) : (mpp_groups R X).length = R.length * X.length := by
  induction R with
  | nil => simp [mpp_groups]
  | cons r R ih =>
      simp only [mpp_groups, List.flatMap_cons, List.length_append,
        List.length_map, List.length_cons] at *
      rw [ih]
      ring

lemma mpp_blocks_length (n : ℕ) : (mpp_blocks n).length = 14 * 8 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : (mpp_order n).length = 8 := by
      unfold mpp_order
      split <;> rfl
    rw [mpp_blocks, mpp_groups_length, hlen, ih, pow_succ]
    ring

def mpp_rank (r : Fin 8) : ℕ := mpp_residues.idxOf (r.val : ℤ)

lemma mpp_rank_four : ∀ a d : Fin 8, d ≠ 0 →
    (mpp_rank a < mpp_rank (a + d) ↔
      mpp_rank (a + 2 * d) < mpp_rank (a + 3 * d)) := by
  decide

set_option maxRecDepth 20000 in
lemma mpp_base_adjacent : ∀ i j : Fin 14, i < j →
    let a := mpp_base.get i
    let b := mpp_base.get j
    (b - a) % 8 = 0 →
    2 * b - a ∈ mpp_blocks 1 → 3 * b - 2 * a ∈ mpp_blocks 1 →
    ¬ (mpp_blocks 1).idxOf (2 * b - a) < (mpp_blocks 1).idxOf (3 * b - 2 * a) := by
  decide

end OpenProofs.Lib.MonotoneProgressionPermutations
