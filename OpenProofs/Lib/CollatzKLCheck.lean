import Mathlib
import OpenProofs.Lib.CollatzKLDefs

/-!
# Kernel checker for Krasikov–Lagarias weight certificates

A weight certificate modulo `3 * M3` for the difference-inequality method is a function `w` with,
for every residue `r < 3 * M3`,

`D * w r ≤ A2 * w (2 r mod 3 M3) + A32 * d r`,

where `d r` is the minimum of `w` over the three lifts of `q = ((2 r - 1) mod 3 M3) / 3` when
`r ≡ 2 (mod 3)` and `0` otherwise.  `OpenProofs.Lib.CollatzKLDefs` defines a boolean check of one
residue and a range check evaluated by the kernel in blocks; this file proves their soundness.  It is independent of the Collatz
development; `OpenProofs.Lib.CollatzReachPow` turns a valid certificate into a lower bound for the
number of integers that reach `1`.
-/

namespace OpenProofs.Lib.CollatzKLCheck

lemma klMin_eq (a b : ℕ) : klMin a b = min a b := by
  unfold klMin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, cond_true, Nat.min_eq_left h]
  · have hb : Nat.ble a b = false := by
      rw [Bool.eq_false_iff]
      intro hb
      exact h (Nat.le_of_ble_eq_true hb)
    rw [hb, cond_false, Nat.min_eq_right (Nat.le_of_not_le h)]

lemma klChk_sound (M3 D A2 A32 Wmax : ℕ) (w : ℕ → ℕ) (r : ℕ)
    (h : klChk M3 D A2 A32 Wmax w r = true) :
    w r ≤ Wmax ∧ D * w r ≤ A2 * w ((2 * r) % (3 * M3)) +
      A32 * (if r % 3 = 2 then
        min (w (((2 * r - 1) % (3 * M3)) / 3))
          (min (w (((2 * r - 1) % (3 * M3)) / 3 + M3))
            (w (((2 * r - 1) % (3 * M3)) / 3 + 2 * M3)))
        else 0) := by
  unfold klChk at h
  by_cases h0 : r % 3 = 0
  · have hb : Nat.beq (r % 3) 0 = true := by rw [h0]; rfl
    rw [hb, cond_true] at h
    have hw : w r = 0 := Nat.eq_of_beq_eq_true h
    rw [hw]
    exact ⟨Nat.zero_le _, by rw [Nat.mul_zero]; exact Nat.zero_le _⟩
  · have hb : Nat.beq (r % 3) 0 = false := by
      rw [Bool.eq_false_iff]
      intro hb
      exact h0 (Nat.eq_of_beq_eq_true hb)
    rw [hb, cond_false, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Nat.le_of_ble_eq_true h1, ?_⟩
    have h2' := Nat.le_of_ble_eq_true h2
    by_cases h2r : r % 3 = 2
    · have hb2 : Nat.beq (r % 3) 2 = true := by rw [h2r]; rfl
      rw [hb2, cond_true, klMin_eq, klMin_eq] at h2'
      rw [if_pos h2r]
      exact h2'
    · have hb2 : Nat.beq (r % 3) 2 = false := by
        rw [Bool.eq_false_iff]
        intro hb2
        exact h2r (Nat.eq_of_beq_eq_true hb2)
      rw [hb2, cond_false] at h2'
      rw [if_neg h2r]
      exact h2'

lemma klRange_succ (P : ℕ → Bool) (lo cnt : ℕ) :
    klRange P lo (cnt + 1) = (P (lo + cnt) && klRange P lo cnt) := rfl

lemma klRange_sound (P : ℕ → Bool) (lo : ℕ) : ∀ cnt : ℕ, klRange P lo cnt = true →
    ∀ i < cnt, P (lo + i) = true := by
  intro cnt
  induction cnt with
  | zero => intro _ i hi; omega
  | succ cnt ih =>
    intro h i hi
    rw [klRange_succ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

/-- Block certificates for every block give the property on the whole range. -/
lemma kl_all_of_blocks (P : ℕ → Bool) (B nb : ℕ) (hB : 0 < B)
    (h : ∀ b < nb, klRange P (B * b) B = true) : ∀ r < B * nb, P r = true := by
  intro r hr
  have hb : r / B < nb := by
    rw [Nat.div_lt_iff_lt_mul hB, Nat.mul_comm]
    exact hr
  have hi : r % B < B := Nat.mod_lt _ hB
  have hs := klRange_sound P (B * (r / B)) B (h _ hb) _ hi
  rw [Nat.div_add_mod] at hs
  exact hs

end OpenProofs.Lib.CollatzKLCheck
