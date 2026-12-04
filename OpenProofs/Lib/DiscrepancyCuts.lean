import FormalConjectures.ErdosProblems.«1028»
/-! Rectangular cuts and signed cuts controlled by induced discrepancy. -/
open Finset
namespace OpenProofs.Lib.DiscrepancyCuts

def balance (f : ℕ → ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A.filter (fun b => a < b), f a b

def cut (f : ℕ → ℕ → ℝ) (A B : Finset ℕ) : ℝ := ∑ a ∈ A, ∑ b ∈ B, f a b

theorem balance_union (f : ℕ → ℕ → ℝ) (A B : Finset ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    balance f (A ∪ B) = balance f A + balance f B + cut f A B := by
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (lt_irrefl a) (hsep a ha a hb)
  simp only [balance, sum_filter, cut]
  rw [sum_union hd]
  simp_rw [sum_union hd, sum_add_distrib]
  have hAB : (∑ a ∈ A, ∑ b ∈ B, if a < b then f a b else 0) = ∑ a ∈ A, ∑ b ∈ B, f a b := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [if_pos (hsep a ha b hb)]
  have hBA : (∑ b ∈ B, ∑ a ∈ A, if b < a then f b a else 0) = 0 := by
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro a ha
    rw [if_neg (not_lt.mpr (hsep a ha b hb).le)]
  rw [hAB, hBA]
  ring

theorem cut_bound (f : ℕ → ℕ → ℝ) (G A B : Finset ℕ) (M : ℝ)
    (hbound : ∀ X ⊆ G, |balance f X| ≤ M)
    (hA : A ⊆ G) (hB : B ⊆ G) (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    |cut f A B| ≤ 3 * M := by
  have hU := abs_le.mp (hbound (A ∪ B) (union_subset hA hB))
  have hAA := abs_le.mp (hbound A hA)
  have hBB := abs_le.mp (hbound B hB)
  rw [balance_union f A B hsep] at hU
  apply abs_le.mpr
  constructor <;> linarith

theorem split_sign_sum {α : Type*} [DecidableEq α] (A : Finset α) (s v : α → ℝ)
    (hs : ∀ a ∈ A, s a = 1 ∨ s a = -1) :
    (∑ a ∈ A, s a * v a) =
      (∑ a ∈ A.filter (fun a => s a = 1), v a) -
      (∑ a ∈ A.filter (fun a => s a ≠ 1), v a) := by
  classical
  simp only [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rcases hs a ha with h | h <;> norm_num [h]

theorem signed_cut_bound (f : ℕ → ℕ → ℝ) (G A B : Finset ℕ) (M : ℝ)
    (hbound : ∀ X ⊆ G, |balance f X| ≤ M)
    (hA : A ⊆ G) (hB : B ⊆ G) (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (s t : ℕ → ℝ) (hs : ∀ a ∈ A, s a = 1 ∨ s a = -1)
    (ht : ∀ b ∈ B, t b = 1 ∨ t b = -1) :
    (∑ a ∈ A, ∑ b ∈ B, s a * f a b * t b) ≤ 12 * M := by
  classical
  let Ap := A.filter (fun a => s a = 1)
  let Am := A.filter (fun a => s a ≠ 1)
  let Bp := B.filter (fun b => t b = 1)
  let Bm := B.filter (fun b => t b ≠ 1)
  have hsplit : (∑ a ∈ A, ∑ b ∈ B, s a * f a b * t b) =
      cut f Ap Bp - cut f Ap Bm - cut f Am Bp + cut f Am Bm := by
    have hrow : ∀ a, (∑ b ∈ B, f a b * t b) =
        (∑ b ∈ Bp, f a b) - (∑ b ∈ Bm, f a b) := by
      intro a
      simpa only [mul_comm] using split_sign_sum B t (f a) ht
    calc
      _ = ∑ a ∈ A, s a * (∑ b ∈ B, f a b * t b) := by simp only [mul_sum, mul_assoc]
      _ = (∑ a ∈ Ap, ∑ b ∈ B, f a b * t b) -
          (∑ a ∈ Am, ∑ b ∈ B, f a b * t b) := split_sign_sum A s _ hs
      _ = _ := by simp_rw [hrow, sum_sub_distrib]; dsimp [cut]; ring
  have hcut : ∀ U ⊆ A, ∀ V ⊆ B, |cut f U V| ≤ 3 * M := by
    intro U hU V hV
    exact cut_bound f G U V M hbound (hU.trans hA) (hV.trans hB)
      (fun a ha b hb => hsep a (hU ha) b (hV hb))
  have hpp := abs_le.mp (hcut Ap (filter_subset _ _) Bp (filter_subset _ _))
  have hpm := abs_le.mp (hcut Ap (filter_subset _ _) Bm (filter_subset _ _))
  have hmp := abs_le.mp (hcut Am (filter_subset _ _) Bp (filter_subset _ _))
  have hmm := abs_le.mp (hcut Am (filter_subset _ _) Bm (filter_subset _ _))
  rw [hsplit]
  linarith


theorem absolute_rows_bound (f : ℕ → ℕ → ℝ) (G A B : Finset ℕ) (M : ℝ)
    (hbound : ∀ X ⊆ G, |balance f X| ≤ M)
    (hA : A ⊆ G) (hB : B ⊆ G) (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (s : ℕ → ℝ) (hs : ∀ a ∈ A, s a = 1 ∨ s a = -1) :
    (∑ b ∈ B, |∑ a ∈ A, s a * f a b|) ≤ 12 * M := by
  classical
  let Z (b : ℕ) := ∑ a ∈ A, s a * f a b
  let t (b : ℕ) : ℝ := if 0 ≤ Z b then 1 else -1
  have ht : ∀ b ∈ B, t b = 1 ∨ t b = -1 := by
    intro b _
    dsimp [t]
    split <;> simp
  have habs : ∀ b, |Z b| = Z b * t b := by
    intro b
    dsimp [t]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  calc
    _ = ∑ b ∈ B, (∑ a ∈ A, s a * f a b) * t b := by
      apply sum_congr rfl
      intro b _
      exact habs b
    _ = ∑ a ∈ A, ∑ b ∈ B, s a * f a b * t b := by
      simp only [sum_mul]
      rw [sum_comm]
    _ ≤ 12 * M := signed_cut_bound f G A B M hbound hA hB hsep s t hs ht

end OpenProofs.Lib.DiscrepancyCuts

