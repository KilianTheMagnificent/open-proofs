import FormalConjectures.OEIS.«92243»
import OpenProofs.Lib.A92243Enumeration

/-! The tally on a prefix of the prime sequence equals the upstream signed sum. -/

namespace OpenProofs.Lib.A92243

private theorem sign_step (a b c : ℕ) :
    ((up a b c : ℤ) - (down a b c : ℤ)) =
      (((c-b : ℕ) : ℤ) - ((b-a : ℕ) : ℤ)).sign := by
  rcases lt_trichotomy (b-a) (c-b) with h | h | h
  · simp [up, down, h, Nat.not_lt_of_ge h.le, Int.sign_eq_one_of_pos (by omega :
      0 < ((c-b : ℕ) : ℤ) - ((b-a : ℕ) : ℤ))]
  · simp [up, down, h]
  · simp [up, down, h, Nat.not_lt_of_ge h.le, Int.sign_eq_neg_one_of_neg (by omega :
      ((c-b : ℕ) : ℤ) - ((b-a : ℕ) : ℤ) < 0)]

private theorem score_step (n : ℕ) :
    OeisA92243.a (n+2) = OeisA92243.a (n+1) +
        ((OeisA92243.primeGap (n+2) : ℤ) - (OeisA92243.primeGap (n+1) : ℤ)).sign := by
  have hsum : OeisA92243.a (n+1) =
      ∑ k ∈ Finset.Icc 2 (n+1),
        ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k-1) : ℤ)).sign := by
    cases n with
    | zero => simp [OeisA92243.a, Finset.Icc_eq_empty_of_lt]
    | succ n => simp [OeisA92243.a]
  rw [hsum, OeisA92243.a, if_neg (by omega)]
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

theorem primePrefix_score (n : ℕ) :
    ∃ x y : ℕ, summary (primePrefix (n+2)) =
        .many (n+2) (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime 1)
          (Nat.nth Nat.Prime n) (Nat.nth Nat.Prime (n+1)) x y ∧
      (x : ℤ) - (y : ℤ) = OeisA92243.a (n+1) := by
  induction n with
  | zero => exact ⟨0,0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,hs,hscore⟩ := ih
    let p := Nat.nth Nat.Prime
    refine ⟨x+up (p n) (p (n+1)) (p (n+2)), y+down (p n) (p (n+1)) (p (n+2)), ?_, ?_⟩
    · change summary ((List.range ((n+2)+1)).map p) = _
      rw [List.range_succ, List.map_append, summary_append]
      change merge (summary (primePrefix (n+2))) (.single (p (n+2))) = _
      rw [hs]; rfl
    · rw [score_step]
      have h := sign_step (p n) (p (n+1)) (p (n+2))
      change _ = OeisA92243.a (n+1) + (((p (n+2) - p (n+1) : ℕ) : ℤ) -
        ((p (n+1) - p n : ℕ) : ℤ)).sign
      omega

end OpenProofs.Lib.A92243
