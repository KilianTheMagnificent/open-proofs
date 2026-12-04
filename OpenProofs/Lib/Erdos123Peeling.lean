import FormalConjectures.ErdosProblems.«123»

/-! Subset sums in consecutive base-five windows. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter Submonoid
open scoped Pointwise

def smooth (x : ℕ) : Prop := ∃ i j k : ℕ, x = 2^i * 3^j * 5^k

def rep (ε : ℝ) (Y n : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ x ∈ A, smooth x ∧ Y ≤ x ∧ (x : ℝ) < (1 + ε) * Y) ∧ A.sum id = n

def residues (s : Finset ℕ) : Finset (ZMod 5) :=
  s.powerset.image (fun D => ((D.sum id : ℕ) : ZMod 5))

theorem residue_mem {r : ZMod 5} {s : Finset ℕ} :
    r ∈ residues s ↔ ∃ D ⊆ s, ((D.sum id : ℕ) : ZMod 5) = r := by
  simp [residues]

theorem residue_growth (r : ZMod 5) (R : Finset (ZMod 5)) (hr : r ≠ 0)
    (hR : R.Nonempty) (h : R.card < 5) : R.card < (R ∪ R.image (r + ·)).card := by
  revert h hR hr R r
  decide

theorem residue_count (s : Finset ℕ) (hu : ∀ x ∈ s, (x : ZMod 5) ≠ 0) :
    min 5 (s.card + 1) ≤ (residues s).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residues]
  | @insert a s ha ih =>
    have ih' := ih (fun x hx => hu x (mem_insert_of_mem hx))
    let R := residues s
    have hn : R.Nonempty := ⟨0, residue_mem.mpr ⟨∅, by simp, by simp⟩⟩
    have hs : R ∪ R.image ((a : ZMod 5) + ·) ⊆ residues (insert a s) := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨D,hD,he⟩ := residue_mem.mp h
        exact residue_mem.mpr ⟨D, hD.trans (subset_insert _ _), he⟩
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
        obtain ⟨D,hD,rfl⟩ := residue_mem.mp hw
        have hnD : a ∉ D := fun h => ha (hD h)
        exact residue_mem.mpr ⟨insert a D, insert_subset_insert _ hD, by simp [sum_insert hnD]⟩
    have h1 := card_le_card hs
    have h2 := card_le_card (show R ⊆ R ∪ R.image ((a : ZMod 5) + ·) from subset_union_left)
    change min 5 (s.card + 1) ≤ R.card at ih'
    rw [card_insert_of_notMem ha]
    by_cases hc : R.card < 5
    · have h3 := residue_growth (a : ZMod 5) R (hu a (mem_insert_self _ _)) hn hc
      omega
    · omega

theorem pick_residue {s : Finset ℕ} (hs : 4 ≤ s.card)
    (hu : ∀ x ∈ s, (x : ZMod 5) ≠ 0) (n : ℕ) :
    ∃ D ⊆ s, D.sum id % 5 = n % 5 := by
  have hc := residue_count s hu
  have he : residues s = univ := by
    apply Finset.eq_univ_of_card
    simp only [ZMod.card]
    have h := card_le_univ (residues s)
    simp only [ZMod.card] at h
    omega
  have hm : (n : ZMod 5) ∈ residues s := he ▸ mem_univ _
  obtain ⟨D,hD,h⟩ := residue_mem.mp hm
  exact ⟨D,hD, by simpa only [ZMod.val_natCast] using congrArg ZMod.val h⟩

theorem greedy {F : Finset ℕ} {W L H n : ℕ} (_hw : 0 < W)
    (hx : ∀ x ∈ F, W ≤ x ∧ x ≤ 2*W) (hc : 26 ≤ F.card)
    (hLH : L + 7*W ≤ H) (hl : L + 5*W ≤ n) (hh : n ≤ H + 26*W) :
    ∃ C ⊆ F, L + 5*W + C.sum id ≤ n ∧ n ≤ H + C.sum id := by
  classical
  let family := F.powerset.filter (fun D => L + 5*W + D.sum id ≤ n)
  have hfamily : family.Nonempty := ⟨∅, by simpa [family] using hl⟩
  obtain ⟨C,hC,hmax⟩ := family.exists_max_image Finset.card hfamily
  have hC' := mem_filter.mp hC
  have hCF := mem_powerset.mp hC'.1
  refine ⟨C,hCF,hC'.2,?_⟩
  by_contra! hbad
  have hall : F ⊆ C := by
    intro x hxF
    by_contra hxC
    have hupper := (hx x hxF).2
    have hi : insert x C ∈ family := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hxF hCF),?_⟩
      rw [sum_insert hxC, id_eq]
      change L + 5*W + (x+C.sum id) ≤ n
      omega
    have h := hmax _ hi
    rw [card_insert_of_notMem hxC] at h
    omega
  have hEq := Subset.antisymm hCF hall
  subst C
  have hsum := F.card_nsmul_le_sum id W (fun x h => (hx x h).1)
  have hmul := Nat.mul_le_mul_right W hc
  simp only [nsmul_eq_mul] at hsum
  change F.card * W ≤ F.sum id at hsum
  omega

theorem combine {ε : ℝ} {Y m : ℕ} {D : Finset ℕ}
    (h : rep ε Y m) (hD : ∀ x ∈ D, smooth x ∧ 5*Y ≤ x ∧
      (x : ℝ) < (1+ε)*(5*Y) ∧ ¬5 ∣ x) :
    rep ε (5*Y) (5*m + D.sum id) := by
  classical
  obtain ⟨A,hA,hs⟩ := h
  let T := A.image (5 * ·)
  have hd : Disjoint T D := by
    apply disjoint_left.mpr
    intro x ht hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact (hD _ hx).2.2.2 (dvd_mul_right _ _)
  refine ⟨T ∪ D, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ht | h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      obtain ⟨⟨i,j,k,hk⟩,hl,hh⟩ := hA a ha
      refine ⟨⟨i,j,k+1,by rw [hk,pow_succ]; ring⟩, by omega, ?_⟩
      push_cast
      linarith [mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 5)]
    · exact ⟨(hD _ h).1,(hD _ h).2.1,by simpa using (hD _ h).2.2.1⟩
  · rw [sum_union hd]
    congr 1
    change (A.image (5 * ·)).sum id = 5*m
    rw [sum_image (by intro a ha b hb h; change 5*a=5*b at h; omega), ← hs, mul_sum]
    rfl

end OpenProofs.Lib.Erdos123Snug
