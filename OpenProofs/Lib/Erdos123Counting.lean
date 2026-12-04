import OpenProofs.Lib.Erdos123Reduction
import OpenProofs.Lib.Erdos123Fourier

/-! Frequency estimates sufficient for a positive subset-sum count. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Filter

noncomputable def band (ε : ℝ) (Y : ℕ) : Finset ℕ := by
  classical exact (range (2*Y+1)).filter (fun x => smooth x ∧ Y ≤ x ∧ (x:ℝ) < (1+ε)*Y)

theorem band_mem {ε : ℝ} {Y x : ℕ} (he : ε ≤ 1) :
    x ∈ band ε Y ↔ smooth x ∧ Y ≤ x ∧ (x:ℝ) < (1+ε)*Y := by
  classical
  unfold band
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [mem_range]
  have hle : (1+ε)*(Y:ℝ) ≤ 2*Y := by gcongr; linarith
  have := h.2.2.trans_le hle
  exact Nat.lt_succ_of_lt (by exact_mod_cast this)

theorem band_card {ε : ℝ} (h : ℕ) :
    (band ε (2^h)).card ≤ (h+2)^3 := by
  classical
  let S := range (h+2)
  let T := (S ×ˢ S) ×ˢ S
  let f := fun x : (ℕ × ℕ) × ℕ => 2^x.1.1*3^x.1.2*5^x.2
  have hsub : band ε (2^h) ⊆ T.image f := by
    intro x hx
    obtain ⟨hb,⟨i,j,k,hx⟩,_⟩ := mem_filter.mp hx
    have hx' : x ≤ 2^(h+1) := by simpa [pow_succ,Nat.mul_comm] using Nat.le_of_lt_succ (mem_range.mp hb)
    have hi : 2^i ≤ x := by rw [hx]; exact Nat.le_of_dvd (by positivity) ⟨3^j*5^k,by ring⟩
    have hj : 3^j ≤ x := by rw [hx]; exact Nat.le_of_dvd (by positivity) ⟨2^i*5^k,by ring⟩
    have hk : 5^k ≤ x := by rw [hx]; exact Nat.le_of_dvd (by positivity) ⟨2^i*3^j,by ring⟩
    have hE (l : ℕ) (hl : 2^l ≤ x) : l ∈ S :=
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hl.trans hx')))
    exact mem_image.mpr ⟨((i,j),k),mem_product.mpr ⟨mem_product.mpr
      ⟨hE _ hi,hE _ ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans hj)⟩,
      hE _ ((Nat.pow_le_pow_left (by decide : 2 ≤ 5) k).trans hk)⟩,hx.symm⟩
  apply (card_le_card hsub).trans (card_image_le.trans ?_)
  simp [T,S,pow_succ]

theorem term_zero (B : Finset ℕ) (n : ℕ) : term B n 0 = 1 := by simp [term]

theorem term_decay (B : Finset ℕ) (n : ℕ) (α : ℝ) :
    |term B n α| ≤ Real.exp (-2 * ∑ x ∈ B, (distInt (α*x))^2) := by
  rw [term,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans
  exact cos_product_decay B α

theorem term_near_zero {B : Finset ℕ} {n Y : ℕ} {α : ℝ}
    (hx : ∀ x ∈ B, x ≤ 2*Y) (hn : |((B.sum id : ℕ):ℝ)-2*n| ≤ 15*Y)
    (ha : |α| *Y ≤ 1/100) : 0 ≤ term B n α := by
  have hcos {t : ℝ} (h : |t| ≤ 1/2) : 0 ≤ Real.cos (Real.pi*t) := by
    apply Real.cos_nonneg_of_mem_Icc
    apply abs_le.mp
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  apply mul_nonneg
  · apply prod_nonneg
    intro x h
    apply hcos
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
    have hx' : (x:ℝ) ≤ 2*Y := by exact_mod_cast hx x h
    linarith [mul_le_mul_of_nonneg_left hx' (abs_nonneg α)]
  · rw [mul_assoc]
    apply hcos
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left hn (abs_nonneg α)]

theorem represent_of_positive {B : Finset ℕ} {n M : ℕ} [NeZero M]
    (hB : B.sum id < M) (hn : n < M) (hs : 0 < ∑ k : ZMod M, term B n (freq k)) :
    ∃ D ⊆ B, D.sum id = n := by
  classical
  by_contra! hh
  have hf : B.powerset.filter (fun D => D.sum id = n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    simpa using hh
  have he := congrArg Complex.re (fourier_count B n hB hn)
  rw [hf,card_empty,Nat.cast_zero,mul_zero,Complex.zero_re,Complex.re_sum] at he
  simp_rw [twist_re] at he
  rw [← mul_sum] at he
  exact (mul_pos (by positivity) hs).ne' he

theorem positive_of_errors {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → ℝ}
    (main sec : Finset ι) (z : ι) (hz : z ∈ main) (h0 : F z = 1)
    (hpos : ∀ i ∈ main, 0 ≤ F i)
    {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g)
    (hs : ∀ i ∈ sec, i ∉ main → |F i| ≤ e)
    (ht : ∀ i, i ∉ sec → i ∉ main → |F i| ≤ g)
    (hbudget : (sec.card:ℝ)*e + (Fintype.card ι:ℝ)*g < 1) :
    0 < ∑ i, F i := by
  classical
  let f := fun i => (if i ∈ main then (if i = z then (1:ℝ) else 0) else 0) -
    (if i ∈ sec then e else 0) - g
  have hle (i : ι) : f i ≤ F i := by
    dsimp [f]
    by_cases hm : i ∈ main
    · rw [if_pos hm]
      by_cases hi : i = z
      · subst i; simp [h0]; split_ifs <;> linarith
      · rw [if_neg hi]; split_ifs <;> linarith [hpos i hm]
    · rw [if_neg hm]
      by_cases hi : i ∈ sec
      · rw [if_pos hi]; linarith [(abs_le.mp (hs i hi hm)).1]
      · rw [if_neg hi]; linarith [(abs_le.mp (ht i hi hm)).1]
  apply lt_of_lt_of_le _ (sum_le_sum (fun i _ => hle i))
  simp only [f,sum_sub_distrib]
  rw [← sum_filter,← sum_filter]
  have hone : main.filter (fun i => i = z) = {z} := by ext i; simp; grind
  simp [hone]
  linarith

end OpenProofs.Lib.Erdos123Snug
