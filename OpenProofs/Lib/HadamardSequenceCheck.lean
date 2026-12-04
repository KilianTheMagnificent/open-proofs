import OpenProofs.Lib.HadamardPanel
import OpenProofs.Lib.HadamardBorder
import Mathlib.Algebra.BigOperators.ModEq

/-! Cyclic sign-sequence certificates using shifts, exclusive-or, and an integer remainder. -/

namespace OpenProofs.Lib.Hadamard

def signTotal (m w : ℕ) : ℤ := (wideCode 11 m w + m) % 2047 - m

theorem signTotal_eq {m : ℕ} (hm : m ≤ 1000) (w : ℕ) :
    signTotal m w = ∑ j : Fin m, coord w j := by
  let s := ∑ j : Fin m, coord w j
  have hs : |s| ≤ m := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp [coord, apply_ite abs]
  have hcode : wideCode 11 m w ≡ s [ZMOD 2047] := by
    rw [wideCode_eq 11 m w (by decide)]
    apply Int.ModEq.sum
    intro j _
    have hb : (2048:ℤ) ≡ 1 [ZMOD 2047] := by decide
    simpa [coord] using (hb.pow (j:ℕ)).mul_left (coord w j)
  have he := hcode.add_right (m:ℤ)
  change (wideCode 11 m w + m) % 2047 = (s+m) % 2047 at he
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  change (wideCode 11 m w + m) % 2047 - m = s
  rw [he, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def cyclicWord (m t w : ℕ) : ℕ :=
  let v := w % 2^(11*m)
  (v ||| (v <<< (11*m))) >>> (11*t)

theorem cyclic_bit {m : ℕ} (x t : Fin m) (w : ℕ) :
    (cyclicWord m t w).testBit (11*x) = w.testBit (11*(↑(x+t) : ℕ)) := by
  simp only [cyclicWord, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Fin.val_add]
  rw [Nat.add_comm (11*(t:ℕ)) (11*x)]
  by_cases hh : (x:ℕ)+t < m
  · have h₁ : 11*(x:ℕ)+11*t < 11*m := by omega
    simp [Nat.mod_eq_of_lt hh, h₁, not_le.mpr h₁, Nat.mul_add]
  · have h₁ : 11*m ≤ 11*(x:ℕ)+11*t := by omega
    have h₂ : 11*(x:ℕ)+11*t-11*m < 11*m := by omega
    have hmod : ((x:ℕ)+t)%m = x+t-m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [h₁, not_lt.mpr h₁, h₂, hmod, Nat.mul_sub, Nat.mul_add]

def pafValue (m t w : ℕ) : ℤ := -signTotal m (w ^^^ cyclicWord m t w)

theorem pafValue_eq {m : ℕ} [NeZero m] (hm : m ≤ 1000) (t : Fin m) (w : ℕ) :
    pafValue m t w = paf (fun x : Fin m => coord w x) t := by
  rw [pafValue, signTotal_eq hm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [coord, Nat.testBit_xor, cyclic_bit]
  cases w.testBit (11*x) <;> cases w.testBit (11*(↑(x+t) : ℕ)) <;> decide

def checkShifts (m a b c d : ℕ) (target : ℤ) : Bool :=
  (List.range m).all fun t => t == 0 ||
    pafValue m t a + pafValue m t b + pafValue m t c + pafValue m t d == target

def checkGS (m a b c d : ℕ) : Bool := checkShifts m a b c d 0

def checkBGS (m a b c d : ℕ) : Bool :=
  checkShifts m a b c d (-4) && signTotal m a == 2 && signTotal m b == 0 &&
    signTotal m c == 0 && signTotal m d == 0

theorem shifts_sound {m : ℕ} [NeZero m] (hm : m ≤ 1000) (a b c d : ℕ) (v : ℤ)
    (h : checkShifts m a b c d v = true) (t : Fin m) (ht : t ≠ 0) :
    paf (fun x : Fin m => coord a x) t + paf (fun x : Fin m => coord b x) t +
      paf (fun x : Fin m => coord c x) t + paf (fun x : Fin m => coord d x) t = v := by
  have ht' : (t:ℕ) ≠ 0 := fun h => ht (Fin.ext h)
  have ht'' := List.all_eq_true.mp h t (List.mem_range.mpr t.isLt)
  simpa [ht', pafValue_eq hm t] using ht''

theorem coord_sign (w x : ℕ) : Sign (coord w x) := by
  cases hv : w.testBit (11*x) <;> simp [coord, Sign, hv]

theorem checkGS_sound {m : ℕ} [NeZero m] (hm : m ≤ 1000) (a b c d : ℕ)
    (h : checkGS m a b c d = true) : OrthogonalSigns (4*m) := by
  simpa using goethals_seidel (G := Fin m) _ _ _ _ (fun x => coord_sign a x) (fun x => coord_sign b x)
    (fun x => coord_sign c x) (fun x => coord_sign d x) (shifts_sound hm a b c d 0 h)

theorem checkBGS_sound {m : ℕ} [NeZero m] (hm : m ≤ 1000) (a b c d : ℕ)
    (h : checkBGS m a b c d = true) : OrthogonalSigns (4*m+4) := by
  simp only [checkBGS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp,ha⟩,hb⟩,hc⟩,hd⟩ := h
  simp only [signTotal_eq hm] at ha hb hc hd
  simpa using bordered_goethals_seidel (G := Fin m) _ _ _ _
    (fun x => coord_sign a x) (fun x => coord_sign b x)
    (fun x => coord_sign c x) (fun x => coord_sign d x) ha hb hc hd (shifts_sound hm a b c d (-4) hp)

end OpenProofs.Lib.Hadamard
