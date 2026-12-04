import FormalConjectures.OpenQuantumProblems.«35»
import OpenProofs.Lib.AME7Constructions

/-!
# Odd-Dimension `AME(7, q)` and Steane Code Infrastructure

Provides the cyclic quadratic-phase `AME(7, q)` construction for all odd `q ≥ 3` on `C̄_7`
(`ame7os_exists_odd`) and the `[7, 3, 4]` Steane simplex code / Fano-plane lemmas used by
`OpenProofs/Results/OpenQuantumProblems/P35_ame_7_exists_iff.lean` for twice-odd dimensions.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.Lib

/- ### General `ZMod q` additive character and shift arithmetic -/

noncomputable def ame7os_ζ (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

lemma ame7os_ζ_pow {q : ℕ} (hq : 0 < q) : (ame7os_ζ q) ^ q = 1 := by
  rw [ame7os_ζ, ← Complex.exp_nat_mul]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (q : ℕ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

lemma ame7os_norm_ζ (q : ℕ) : ‖ame7os_ζ q‖ = 1 := by
  have h : 2 * Real.pi * Complex.I / (q : ℂ) = ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ame7os_ζ, h]
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def ame7os_char (q : ℕ) (p : ZMod q) : ℂ :=
  (ame7os_ζ q) ^ p.val

lemma ame7os_char_zero (q : ℕ) : ame7os_char q 0 = 1 := by
  simp [ame7os_char]

lemma ame7os_char_add {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    ame7os_char q (a + b) = ame7os_char q a * ame7os_char q b := by
  haveI : NeZero q := ⟨by omega⟩
  symm
  calc
    ame7os_char q a * ame7os_char q b = (ame7os_ζ q) ^ (a.val + b.val) :=
      (pow_add (ame7os_ζ q) a.val b.val).symm
    _ = (ame7os_ζ q) ^ (q * ((a.val + b.val) / q) + (a.val + b.val) % q) := by
          rw [Nat.div_add_mod]
    _ = ((ame7os_ζ q) ^ q) ^ ((a.val + b.val) / q) * (ame7os_ζ q) ^ ((a.val + b.val) % q) := by
          rw [pow_add, pow_mul]
    _ = ame7os_char q (a + b) := by
          rw [ame7os_ζ_pow hq, one_pow, one_mul, ame7os_char, ZMod.val_add]

lemma ame7os_norm_char (q : ℕ) (p : ZMod q) : ‖ame7os_char q p‖ = 1 := by
  rw [ame7os_char, norm_pow, ame7os_norm_ζ, one_pow]

lemma ame7os_char_mul_star_self (q : ℕ) (p : ZMod q) :
    ame7os_char q p * star (ame7os_char q p) = 1 := by
  simpa [RCLike.star_def, ame7os_norm_char] using (RCLike.mul_conj (ame7os_char q p))

lemma ame7os_star_char {q : ℕ} (hq : 0 < q) (p : ZMod q) :
    star (ame7os_char q p) = ame7os_char q (-p) := by
  have h1 : ame7os_char q p * star (ame7os_char q p) = 1 := ame7os_char_mul_star_self q p
  have h2 : ame7os_char q (-p) * ame7os_char q p = 1 := by
    rw [← ame7os_char_add hq, neg_add_cancel, ame7os_char_zero]
  linear_combination ame7os_char q (-p) * h1 - star (ame7os_char q p) * h2

lemma ame7os_char_ne_one {q : ℕ} (hq : 0 < q) {p : ZMod q} (hp : p ≠ 0) :
    ame7os_char q p ≠ 1 := by
  haveI : NeZero q := ⟨by omega⟩
  intro heq
  have hval_pos : 0 < p.val := Nat.pos_of_ne_zero fun h0 => hp (by
    rw [← ZMod.natCast_zmod_val p, h0, Nat.cast_zero])
  have hval_lt : p.val < q := p.val_lt
  rw [ame7os_char, ame7os_ζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi0) Complex.I_ne_zero
  have hmul : (((p.val : ℂ) / (q : ℂ)) - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination hn
  have hsub : (p.val : ℂ) / (q : ℂ) - (n : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hpi
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : (p.val : ℂ) = (q : ℂ) * (n : ℂ) := by
    field_simp at hsub
    linear_combination hsub
  have hreal : (p.val : ℝ) = (q : ℝ) * (n : ℝ) := by exact_mod_cast hC
  have hint : (p.val : ℤ) = (q : ℤ) * n := by exact_mod_cast hreal
  have hn_pos : 0 < n := by nlinarith
  nlinarith

private lemma ame7os_zmod_two_mul_eq_zero {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    {x : ZMod q} (hx : (2 : ZMod q) * x = 0) : x = 0 := by
  haveI : NeZero q := ⟨by omega⟩
  have h0 : ((2 * x.val : ℕ) : ZMod q) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hx
  have hdvd : q ∣ 2 * x.val := (ZMod.natCast_eq_zero_iff (2 * x.val) q).mp h0
  rcases hodd with ⟨k, rfl⟩
  rcases hdvd with ⟨m, hm⟩
  have hlt : x.val < 2 * k + 1 := x.val_lt
  have hm2 : m = 0 ∨ m = 1 := by
    have : m < 2 := by nlinarith
    omega
  have hval : x.val = 0 := by
    rcases hm2 with rfl | rfl <;> omega
  rw [← ZMod.natCast_zmod_val x, hval, Nat.cast_zero]

def ame7os_goodDet (d : ℤ) : Bool :=
  d == 1 || d == -1 || d == 2 || d == -2

lemma ame7os_goodDet_mul_eq_zero {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    {d : ℤ} (hd : ame7os_goodDet d = true) {x : ZMod q} (hx : (d : ZMod q) * x = 0) :
    x = 0 := by
  have hcases : d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
    unfold ame7os_goodDet at hd
    simp only [Bool.or_eq_true, beq_iff_eq] at hd
    rcases hd with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hcases with rfl | rfl | rfl | rfl
  · simpa using hx
  · simpa using hx
  · exact ame7os_zmod_two_mul_eq_zero hq hodd (by simpa using hx)
  · apply ame7os_zmod_two_mul_eq_zero hq hodd
    have hx' : (-(2 : ZMod q)) * x = 0 := by simpa using hx
    linear_combination -hx'

lemma ame7os_goodDet_ne_zero {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    {d : ℤ} (hd : ame7os_goodDet d = true) : (d : ZMod q) ≠ 0 := by
  intro h0
  have h1 : (1 : ZMod q) = 0 := ame7os_goodDet_mul_eq_zero hq hodd hd (by rw [h0, zero_mul])
  haveI : NeZero q := ⟨by omega⟩
  have h1' : ((1 : ℕ) : ZMod q) = 0 := by simpa using h1
  have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h1'
  have hle : q ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

def ame7os_finShift (q : ℕ) (hq : 0 < q) (δ : ZMod q) : Equiv.Perm (Fin q) where
  toFun a :=
    haveI : NeZero q := ⟨by omega⟩
    ⟨((a.1 : ZMod q) + δ).val, ZMod.val_lt _⟩
  invFun a :=
    haveI : NeZero q := ⟨by omega⟩
    ⟨((a.1 : ZMod q) - δ).val, ZMod.val_lt _⟩
  left_inv a := by
    haveI : NeZero q := ⟨by omega⟩
    apply Fin.ext
    dsimp only
    rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
    exact ZMod.val_natCast_of_lt a.isLt
  right_inv a := by
    haveI : NeZero q := ⟨by omega⟩
    apply Fin.ext
    dsimp only
    rw [ZMod.natCast_zmod_val, sub_add_cancel]
    exact ZMod.val_natCast_of_lt a.isLt

lemma ame7os_finShift_zero (q : ℕ) (hq : 0 < q) (a : Fin q) :
    ame7os_finShift q hq 0 a = a := by
  haveI : NeZero q := ⟨by omega⟩
  apply Fin.ext
  dsimp only [ame7os_finShift, Equiv.coe_fn_mk]
  rw [add_zero]
  exact ZMod.val_natCast_of_lt a.isLt

lemma ame7os_natCast_finShift (q : ℕ) (hq : 0 < q) (δ : ZMod q) (a : Fin q) :
    (((ame7os_finShift q hq δ a).1 : ℕ) : ZMod q) = (a.1 : ZMod q) + δ := by
  haveI : NeZero q := ⟨by omega⟩
  dsimp only [ame7os_finShift, Equiv.coe_fn_mk]
  exact ZMod.natCast_zmod_val _

/- ### Complement of 7-cycle `C̄_7` and 15-entry certified `3 × 3` minors -/

def ame7os_gamma7Int (i j : Fin 7) : ℤ :=
  match (j.1 + 7 - i.1) % 7 with
  | 2 | 3 | 4 | 5 => 1
  | _ => 0

def ame7os_gamma7 (q : ℕ) (i j : Fin 7) : ZMod q :=
  (ame7os_gamma7Int i j : ZMod q)

private lemma ame7os_gamma7Int_self (i : Fin 7) : ame7os_gamma7Int i i = 0 := by
  revert i; decide

private lemma ame7os_gamma7Int_symm (i j : Fin 7) : ame7os_gamma7Int i j = ame7os_gamma7Int j i := by
  revert i j; decide

private lemma ame7os_gamma7Int_shift (t i j : Fin 7) :
    ame7os_gamma7Int (ame7c_shift7 t i) (ame7c_shift7 t j) = ame7os_gamma7Int i j := by
  revert t i j; decide

lemma ame7os_gamma7_self (q : ℕ) (i : Fin 7) : ame7os_gamma7 q i i = 0 := by
  simp [ame7os_gamma7, ame7os_gamma7Int_self]

lemma ame7os_gamma7_symm (q : ℕ) (i j : Fin 7) : ame7os_gamma7 q i j = ame7os_gamma7 q j i := by
  simp [ame7os_gamma7, ame7os_gamma7Int_symm]

private def ame7os_det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private lemma ame7os_det3_intCast (q : ℕ) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) :
    ame7c_det3 (a00 : ZMod q) a01 a02 a10 a11 a12 a20 a21 a22 =
      ((ame7os_det3Int a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ZMod q) := by
  dsimp only [ame7c_det3, ame7os_det3Int]
  push_cast
  ring

private def ame7os_witC7Ord (x y : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  match x.1, y.1 with
  | 1, 2 => (3, 4, 6) | 1, 3 => (2, 4, 5) | 1, 4 => (2, 3, 6)
  | 1, 5 => (2, 3, 4) | 1, 6 => (2, 3, 5) | 2, 3 => (4, 5, 6)
  | 2, 4 => (1, 3, 5) | 2, 5 => (6, 1, 3) | 2, 6 => (1, 3, 4)
  | 3, 4 => (5, 6, 2) | 3, 5 => (4, 6, 1) | 3, 6 => (1, 2, 5)
  | 4, 5 => (6, 1, 2) | 4, 6 => (1, 2, 3) | _, _ => (1, 2, 4)

private def ame7os_witC7 (a b : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if a.1 < b.1 then ame7os_witC7Ord a b else ame7os_witC7Ord b a

private lemma ame7os_c7_inv0 (a b : Fin 7) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (ame7os_witC7 a b).1 ≠ 0 ∧ (ame7os_witC7 a b).1 ≠ a ∧ (ame7os_witC7 a b).1 ≠ b ∧
    (ame7os_witC7 a b).2.1 ≠ 0 ∧ (ame7os_witC7 a b).2.1 ≠ a ∧ (ame7os_witC7 a b).2.1 ≠ b ∧
    (ame7os_witC7 a b).2.2 ≠ 0 ∧ (ame7os_witC7 a b).2.2 ≠ a ∧ (ame7os_witC7 a b).2.2 ≠ b ∧
    ame7os_goodDet (ame7os_det3Int
      (ame7os_gamma7Int (ame7os_witC7 a b).1 0) (ame7os_gamma7Int (ame7os_witC7 a b).1 a) (ame7os_gamma7Int (ame7os_witC7 a b).1 b)
      (ame7os_gamma7Int (ame7os_witC7 a b).2.1 0) (ame7os_gamma7Int (ame7os_witC7 a b).2.1 a) (ame7os_gamma7Int (ame7os_witC7 a b).2.1 b)
      (ame7os_gamma7Int (ame7os_witC7 a b).2.2 0) (ame7os_gamma7Int (ame7os_witC7 a b).2.2 a) (ame7os_gamma7Int (ame7os_witC7 a b).2.2 b)) = true := by
  revert a b ha hb hab; decide

private lemma ame7os_c7_invertible (s0 s1 s2 : Fin 7)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    ∃ r0 r1 r2 : Fin 7,
      (r0 ≠ s0 ∧ r0 ≠ s1 ∧ r0 ≠ s2) ∧
      (r1 ≠ s0 ∧ r1 ≠ s1 ∧ r1 ≠ s2) ∧
      (r2 ≠ s0 ∧ r2 ≠ s1 ∧ r2 ≠ s2) ∧
      ame7os_goodDet (ame7os_det3Int
        (ame7os_gamma7Int r0 s0) (ame7os_gamma7Int r0 s1) (ame7os_gamma7Int r0 s2)
        (ame7os_gamma7Int r1 s0) (ame7os_gamma7Int r1 s1) (ame7os_gamma7Int r1 s2)
        (ame7os_gamma7Int r2 s0) (ame7os_gamma7Int r2 s1) (ame7os_gamma7Int r2 s2)) = true := by
  let a := ame7c_unShift7 s0 s1
  let b := ame7c_unShift7 s0 s2
  have ha : a ≠ 0 := fun h => h01 (ame7c_unShift7_inj s0 (ame7c_unShift7_self s0 |>.trans h.symm))
  have hb : b ≠ 0 := fun h => h02 (ame7c_unShift7_inj s0 (ame7c_unShift7_self s0 |>.trans h.symm))
  have hab : a ≠ b := fun h => h12 (ame7c_unShift7_inj s0 h)
  have h := ame7os_c7_inv0 a b ha hb hab
  let q0 := (ame7os_witC7 a b).1
  let q1 := (ame7os_witC7 a b).2.1
  let q2 := (ame7os_witC7 a b).2.2
  have hs0 : ame7c_shift7 s0 0 = s0 := by rw [← ame7c_unShift7_self s0, ame7c_shift7_unShift7]
  have hs1 : ame7c_shift7 s0 a = s1 := ame7c_shift7_unShift7 s0 s1
  have hs2 : ame7c_shift7 s0 b = s2 := ame7c_shift7_unShift7 s0 s2
  have hg0 : ∀ x : Fin 7, ame7os_gamma7Int (ame7c_shift7 s0 x) s0 = ame7os_gamma7Int x 0 :=
    fun x => by rw [← ame7os_gamma7Int_shift s0 x 0, hs0]
  have hg1 : ∀ x : Fin 7, ame7os_gamma7Int (ame7c_shift7 s0 x) s1 = ame7os_gamma7Int x a :=
    fun x => by rw [← ame7os_gamma7Int_shift s0 x a, hs1]
  have hg2 : ∀ x : Fin 7, ame7os_gamma7Int (ame7c_shift7 s0 x) s2 = ame7os_gamma7Int x b :=
    fun x => by rw [← ame7os_gamma7Int_shift s0 x b, hs2]
  refine ⟨ame7c_shift7 s0 q0, ame7c_shift7 s0 q1, ame7c_shift7 s0 q2, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun e => h.1 (ame7c_shift7_inj s0 (e.trans hs0.symm)),
      fun e => h.2.1 (ame7c_shift7_inj s0 (e.trans hs1.symm)),
      fun e => h.2.2.1 (ame7c_shift7_inj s0 (e.trans hs2.symm))⟩
  · refine ⟨fun e => h.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs0.symm)),
      fun e => h.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs1.symm)),
      fun e => h.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs2.symm))⟩
  · refine ⟨fun e => h.2.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs0.symm)),
      fun e => h.2.2.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs1.symm)),
      fun e => h.2.2.2.2.2.2.2.2.1 (ame7c_shift7_inj s0 (e.trans hs2.symm))⟩
  · simp only [hg0, hg1, hg2]
    exact h.2.2.2.2.2.2.2.2.2

private lemma ame7os_exists_nonzero_form_c7 {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (π : Equiv.Perm (Fin 7)) (d : Fin 7 → ZMod q)
    (hd_supp : ∀ i, ¬ (π i).1 < 3 → d i = 0) (hd_ne : ∃ i, d i ≠ 0) :
    ∃ k : Fin 7, ¬ (π k).1 < 3 ∧ ∑ m : Fin 7, ame7os_gamma7 q k m * d m ≠ 0 := by
  let s0 : Fin 7 := π.symm 0
  let s1 : Fin 7 := π.symm 1
  let s2 : Fin 7 := π.symm 2
  have h01 : s0 ≠ s1 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have h02 : s0 ≠ s2 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have h12 : s1 ≠ s2 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have hmem : ∀ i : Fin 7, i ≠ s0 → i ≠ s1 → i ≠ s2 → ¬ (π i).1 < 3 := by
    intro i hi0 hi1 hi2 hlt
    have h0 : (π i).1 ≠ 0 := fun h => hi0 (π.injective (by simp [s0]; exact Fin.ext h))
    have h1 : (π i).1 ≠ 1 := fun h => hi1 (π.injective (by simp [s1]; exact Fin.ext h))
    have h2 : (π i).1 ≠ 2 := fun h => hi2 (π.injective (by simp [s2]; exact Fin.ext h))
    omega
  have hsum : ∀ k : Fin 7, ∑ m : Fin 7, ame7os_gamma7 q k m * d m =
      ame7os_gamma7 q k s0 * d s0 + ame7os_gamma7 q k s1 * d s1 + ame7os_gamma7 q k s2 * d s2 := by
    intro k
    refine ame7c_sum_fin7_of_three s0 s1 s2 h01 h02 h12 _ fun i hi0 hi1 hi2 => ?_
    rw [hd_supp i (hmem i hi0 hi1 hi2), mul_zero]
  obtain ⟨r0, r1, r2, hr0', hr1', hr2', hdet⟩ := ame7os_c7_invertible s0 s1 s2 h01 h02 h12
  have hr0 : ¬ (π r0).1 < 3 := hmem r0 hr0'.1 hr0'.2.1 hr0'.2.2
  have hr1 : ¬ (π r1).1 < 3 := hmem r1 hr1'.1 hr1'.2.1 hr1'.2.2
  have hr2 : ¬ (π r2).1 < 3 := hmem r2 hr2'.1 hr2'.2.1 hr2'.2.2
  by_contra hall
  have hzero_all : ∀ k : Fin 7, ¬ (π k).1 < 3 → ∑ m : Fin 7, ame7os_gamma7 q k m * d m = 0 :=
    fun k hk => by_contra fun hne => hall ⟨k, hk, hne⟩
  have h0 : ame7os_gamma7 q r0 s0 * d s0 + ame7os_gamma7 q r0 s1 * d s1 + ame7os_gamma7 q r0 s2 * d s2 = 0 := by
    rw [← hsum r0]; exact hzero_all r0 hr0
  have h1 : ame7os_gamma7 q r1 s0 * d s0 + ame7os_gamma7 q r1 s1 * d s1 + ame7os_gamma7 q r1 s2 * d s2 = 0 := by
    rw [← hsum r1]; exact hzero_all r1 hr1
  have h2 : ame7os_gamma7 q r2 s0 * d s0 + ame7os_gamma7 q r2 s1 * d s1 + ame7os_gamma7 q r2 s2 * d s2 = 0 := by
    rw [← hsum r2]; exact hzero_all r2 hr2
  have hcr := ame7c_cramer3
    (ame7os_gamma7 q r0 s0) (ame7os_gamma7 q r0 s1) (ame7os_gamma7 q r0 s2)
    (ame7os_gamma7 q r1 s0) (ame7os_gamma7 q r1 s1) (ame7os_gamma7 q r1 s2)
    (ame7os_gamma7 q r2 s0) (ame7os_gamma7 q r2 s1) (ame7os_gamma7 q r2 s2)
    (d s0) (d s1) (d s2) h0 h1 h2
  have hcast := ame7os_det3_intCast q
    (ame7os_gamma7Int r0 s0) (ame7os_gamma7Int r0 s1) (ame7os_gamma7Int r0 s2)
    (ame7os_gamma7Int r1 s0) (ame7os_gamma7Int r1 s1) (ame7os_gamma7Int r1 s2)
    (ame7os_gamma7Int r2 s0) (ame7os_gamma7Int r2 s1) (ame7os_gamma7Int r2 s2)
  have hv0 : d s0 = 0 := ame7os_goodDet_mul_eq_zero hq hodd hdet (by rw [← hcast]; exact hcr.1)
  have hv1 : d s1 = 0 := ame7os_goodDet_mul_eq_zero hq hodd hdet (by rw [← hcast]; exact hcr.2.1)
  have hv2 : d s2 = 0 := ame7os_goodDet_mul_eq_zero hq hodd hdet (by rw [← hcast]; exact hcr.2.2)
  rcases hd_ne with ⟨i, hi⟩
  by_cases hi0 : i = s0
  · exact hi (hi0 ▸ hv0)
  · by_cases hi1 : i = s1
    · exact hi (hi1 ▸ hv1)
    · by_cases hi2 : i = s2
      · exact hi (hi2 ▸ hv2)
      · exact hi (hd_supp i (hmem i hi0 hi1 hi2))

/- ### Quadratic form `Q`, multi-coordinate shift, and `AME(7, q)` for all odd `q ≥ 3` -/

def ame7os_Q (q : ℕ) (w : Config 7 q) : ZMod q :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
    ame7os_gamma7 q i j * ((w i).1 : ZMod q) * ((w j).1 : ZMod q)

def ame7os_QZ (q : ℕ) (v : Fin 7 → ZMod q) : ZMod q :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
    ame7os_gamma7 q i j * v i * v j

def ame7os_shiftVec (q : ℕ) (hq : 0 < q) (v : Fin 7 → ZMod q) (w : Config 7 q) : Config 7 q :=
  fun i => ame7os_finShift q hq (v i) (w i)

lemma ame7os_Q_shiftVec (q : ℕ) (hq : 0 < q) (v : Fin 7 → ZMod q) (w : Config 7 q) :
    ame7os_Q q (ame7os_shiftVec q hq v w) =
      ame7os_Q q w + ame7os_QZ q v +
        ∑ i : Fin 7, ∑ j : Fin 7, ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q) := by
  have hexp :
      ame7os_Q q (ame7os_shiftVec q hq v w) =
        ame7os_Q q w + ame7os_QZ q v +
          ((∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q)) +
           (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              ame7os_gamma7 q i j * v j * ((w i).1 : ZMod q))) := by
    unfold ame7os_Q ame7os_QZ
    simp only [ame7os_shiftVec, ame7os_natCast_finShift]
    have hring : ∀ i j : Fin 7,
        ame7os_gamma7 q i j * (((w i).1 : ZMod q) + v i) * (((w j).1 : ZMod q) + v j) =
          (ame7os_gamma7 q i j * ((w i).1 : ZMod q) * ((w j).1 : ZMod q) +
           ame7os_gamma7 q i j * v i * v j) +
          (ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q) +
           ame7os_gamma7 q i j * v j * ((w i).1 : ZMod q)) := fun i j => by ring
    simp_rw [hring, Finset.sum_add_distrib]
  rw [hexp]
  congr 1
  have h1 :
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q)) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i < j then ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have h2 :
      (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          ame7os_gamma7 q i j * v j * ((w i).1 : ZMod q)) =
        ∑ i : Fin 7, ∑ j : Fin 7, if j < i then ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q) else 0 := by
    calc
      _ = ∑ i : Fin 7, ∑ j : Fin 7, if i < j then ame7os_gamma7 q i j * v j * ((w i).1 : ZMod q) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_filter]
      _ = ∑ j : Fin 7, ∑ i : Fin 7, if i < j then ame7os_gamma7 q i j * v j * ((w i).1 : ZMod q) else 0 :=
            Finset.sum_comm
      _ = ∑ i : Fin 7, ∑ j : Fin 7, if j < i then ame7os_gamma7 q i j * v i * ((w j).1 : ZMod q) else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [ame7os_gamma7_symm q j i]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · simp [ame7os_gamma7_self]
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp [hgt, hnot]

def ame7os_shiftConfig4 (q : ℕ) (hq : 0 < q) (π : Equiv.Perm (Fin 7))
    (v : Fin 7 → ZMod q) : Equiv.Perm (Config 4 q) where
  toFun z j := ame7os_finShift q hq (v (π.symm ⟨3 + j.1, by omega⟩)) (z j)
  invFun z j := (ame7os_finShift q hq (v (π.symm ⟨3 + j.1, by omega⟩))).symm (z j)
  left_inv z := by funext j; exact (ame7os_finShift q hq _).symm_apply_apply (z j)
  right_inv z := by funext j; exact (ame7os_finShift q hq _).apply_symm_apply (z j)

lemma ame7os_permute_combine_shiftVec (q : ℕ) (hq : 0 < q) (π : Equiv.Perm (Fin 7))
    (v : Fin 7 → ZMod q) (hv : ∀ i : Fin 7, (π i).1 < 3 → v i = 0)
    (x : Config 3 q) (z : Config 4 q) :
    permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x (ame7os_shiftConfig4 q hq π v z)) =
      ame7os_shiftVec q hq v (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z)) := by
  funext i
  by_cases hlt : (π i).1 < 3
  · simp only [permuteConfig, combineFirst, dif_pos hlt, ame7os_shiftVec, hv i hlt,
      ame7os_finShift_zero]
  · have harg : π.symm ⟨3 + ((π i).1 - 3), by omega⟩ = i := by
      have hEq : (⟨3 + ((π i).1 - 3), by omega⟩ : Fin 7) = π i := Fin.ext (by dsimp only; omega)
      rw [hEq, Equiv.symm_apply_apply]
    simp only [permuteConfig, combineFirst, dif_neg hlt, ame7os_shiftVec, ame7os_shiftConfig4,
      Equiv.coe_fn_mk, harg]

noncomputable def ame7os_S00 (q : ℕ) (π : Equiv.Perm (Fin 7))
    (x y : Config 3 q) : ℂ :=
  ∑ z : Config 4 q,
    ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
      star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))

lemma ame7os_S00_eq {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (π : Equiv.Perm (Fin 7)) (x y : Config 3 q) :
    ame7os_S00 q π x y = if x = y then ((q : ℂ) ^ 4) else 0 := by
  have hq0 : 0 < q := by omega
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    calc
      ame7os_S00 q π x x = ∑ _z : Config 4 q, (1 : ℂ) := by
        unfold ame7os_S00
        exact Finset.sum_congr rfl fun z _ => ame7os_char_mul_star_self q _
      _ = (Fintype.card (Config 4 q) : ℂ) := by simp [Finset.sum_const]
      _ = ((q : ℂ) ^ 4) := by rw [card_config]; push_cast; rfl
  · rw [if_neg hxy]
    have hne_i : ∃ i : Fin 3, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hne_i with ⟨i₀, hi₀⟩
    let d : Fin 7 → ZMod q := fun m =>
      if h : (π m).1 < 3 then ((x ⟨(π m).1, h⟩).1 : ZMod q) - ((y ⟨(π m).1, h⟩).1 : ZMod q) else 0
    have hd_supp : ∀ m, ¬ (π m).1 < 3 → d m = 0 := fun m hm => by simp [d, hm]
    have hd_ne : ∃ m, d m ≠ 0 := by
      let m₀ : Fin 7 := π.symm ⟨i₀.1, by omega⟩
      refine ⟨m₀, ?_⟩
      have hlt : (π m₀).1 < 3 := by simp [m₀, i₀.isLt]
      have hidx : (⟨(π m₀).1, hlt⟩ : Fin 3) = i₀ := Fin.ext (by simp [m₀])
      simp only [d, dif_pos hlt, hidx]
      intro hzero
      have heqZ : ((x i₀).1 : ZMod q) = ((y i₀).1 : ZMod q) := sub_eq_zero.mp hzero
      have hval : (x i₀).1 = (y i₀).1 := by
        have := congrArg ZMod.val heqZ
        rwa [ZMod.val_natCast_of_lt (x i₀).isLt, ZMod.val_natCast_of_lt (y i₀).isLt] at this
      exact hi₀ (Fin.ext hval)
    obtain ⟨k, hk, hform⟩ := ame7os_exists_nonzero_form_c7 hq hodd π d hd_supp hd_ne
    let v : Fin 7 → ZMod q := fun i => if i = k then 1 else 0
    have hv : ∀ i : Fin 7, (π i).1 < 3 → v i = 0 := fun i hi => by
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [v, hik]
    let c : ZMod q := ∑ m : Fin 7, ame7os_gamma7 q k m * d m
    have hshift : ame7os_S00 q π x y = ame7os_char q c * ame7os_S00 q π x y := by
      calc
        ame7os_S00 q π x y
            = ∑ z : Config 4 q,
                ame7os_char q (ame7os_Q q (permuteConfig π
                  (combineFirst (n := 7) (d := q) 3 (by decide) x (ame7os_shiftConfig4 q hq0 π v z)))) *
                star (ame7os_char q (ame7os_Q q (permuteConfig π
                  (combineFirst (n := 7) (d := q) 3 (by decide) y (ame7os_shiftConfig4 q hq0 π v z))))) := by
              unfold ame7os_S00
              exact (Equiv.sum_comp (ame7os_shiftConfig4 q hq0 π v) _).symm
        _ = ∑ z : Config 4 q,
              ame7os_char q c *
                (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
                  star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [ame7os_permute_combine_shiftVec q hq0 π v hv x z,
                ame7os_permute_combine_shiftVec q hq0 π v hv y z,
                ame7os_star_char hq0, ame7os_star_char hq0,
                ← ame7os_char_add hq0, ← ame7os_char_add hq0, ← ame7os_char_add hq0]
              congr 1
              rw [ame7os_Q_shiftVec q hq0 v, ame7os_Q_shiftVec q hq0 v]
              have hlin :
                  (∑ i : Fin 7, ∑ j : Fin 7, ame7os_gamma7 q i j * v i *
                      ((permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z) j).1 : ZMod q)) -
                  (∑ i : Fin 7, ∑ j : Fin 7, ame7os_gamma7 q i j * v i *
                      ((permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z) j).1 : ZMod q)) = c := by
                rw [← Finset.sum_sub_distrib]
                have hinner : ∀ i : Fin 7,
                    (∑ j : Fin 7, ame7os_gamma7 q i j * v i *
                        ((permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z) j).1 : ZMod q)) -
                    (∑ j : Fin 7, ame7os_gamma7 q i j * v i *
                        ((permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z) j).1 : ZMod q)) =
                    if i = k then c else 0 := by
                  intro i
                  by_cases hik : i = k
                  · subst hik
                    rw [if_pos rfl, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [v, if_pos rfl, mul_one]
                    by_cases hj : (π j).1 < 3
                    · simp only [d, dif_pos hj, permuteConfig, combineFirst]; ring
                    · simp only [d, dif_neg hj, permuteConfig, combineFirst, mul_zero]; ring
                  · rw [if_neg hik]
                    simp [v, hik]
                simp_rw [hinner, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
              linear_combination hlin
        _ = ame7os_char q c * ame7os_S00 q π x y := by
              rw [← Finset.mul_sum]; rfl
    have hmul : (1 - ame7os_char q c) * ame7os_S00 q π x y = 0 := by
      linear_combination hshift
    have hne1 : 1 - ame7os_char q c ≠ 0 := sub_ne_zero.mpr (ame7os_char_ne_one hq0 hform).symm
    exact (mul_eq_zero.mp hmul).resolve_left hne1

private noncomputable def ame7os_stateOdd (q : ℕ) : StateVector 7 q :=
  mkStateVector fun w =>
    ame7os_char q (ame7os_Q q w) * (((Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ)

theorem ame7os_exists_odd {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) : ExistsAME 7 q := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ((Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) ^ 2 = ((q : ℝ) ^ 7)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ame7os_stateOdd q, ?_, ?_⟩
  · have hnorm_sq : ‖ame7os_stateOdd q‖ ^ 2 = 1 := by
      calc
        ‖ame7os_stateOdd q‖ ^ 2 = ∑ w : Config 7 q, ‖ame7os_stateOdd q w‖ ^ 2 := by
          simpa using (EuclideanSpace.norm_sq_eq (ame7os_stateOdd q))
        _ = ∑ _w : Config 7 q, ((q : ℝ) ^ 7)⁻¹ := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [ame7os_stateOdd, mkStateVector_apply, norm_mul, ame7os_norm_char, one_mul,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq]
        _ = (Fintype.card (Config 7 q) : ℝ) * ((q : ℝ) ^ 7)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
          rw [card_config]; push_cast
          exact mul_inv_cancel₀ (pow_ne_zero 7 hq0)
    exact (isNormalized_iff_norm_sq_eq_one _).2 hnorm_sq
  · intro π
    ext x y
    unfold reducedDensityFirst
    simp only [permuteState_apply, ame7os_stateOdd, mkStateVector_apply,
      maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hscale : (((Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ) *
        star (((Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ) = ((q : ℂ) ^ 7)⁻¹ := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hsq]
      push_cast; rfl
    have hpull :
        (∑ z : Config 4 q,
          ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
            (((Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ) *
            star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))) *
              (((Real.sqrt ((q : ℝ) ^ 7))⁻¹ : ℝ) : ℂ))) =
        ((q : ℂ) ^ 7)⁻¹ * ame7os_S00 q π x y := by
      unfold ame7os_S00
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_mul']
      linear_combination (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) x z))) *
        star (ame7os_char q (ame7os_Q q (permuteConfig π (combineFirst (n := 7) (d := q) 3 (by decide) y z))))) * hscale
    rw [hpull, ame7os_S00_eq hq hodd π x y]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy, mul_one, card_config]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hqC]
    · rw [if_neg hxy, if_neg hxy, mul_zero, mul_zero]

/- ### Binary Steane `[7, 3, 4]` simplex code and Fano-plane characterization -/

def ame7os_inC (w : Config 7 2) : Bool :=
  ((w 0).1 == ((w 4).1 + (w 5).1) % 2) &&
  ((w 1).1 == ((w 5).1 + (w 6).1) % 2) &&
  ((w 2).1 == ((w 4).1 + (w 5).1 + (w 6).1) % 2) &&
  ((w 3).1 == ((w 4).1 + (w 6).1) % 2)

def ame7os_flip7 (w : Config 7 2) : Config 7 2 :=
  fun i => ⟨1 - (w i).1, by have := (w i).isLt; omega⟩

def ame7os_inC1 (w : Config 7 2) : Bool :=
  ame7os_inC (ame7os_flip7 w)

private lemma ame7os_inC_inC1_disjoint_raw (a b c : Fin 2) :
    ¬ (a.1 = (b.1 + c.1) % 2 ∧ 1 - a.1 = ((1 - b.1) + (1 - c.1)) % 2) := by
  revert a b c; decide

lemma ame7os_inC_inC1_disjoint (w : Config 7 2) :
    ¬ (ame7os_inC w = true ∧ ame7os_inC1 w = true) := by
  rintro ⟨h0, h1⟩
  simp only [ame7os_inC, ame7os_inC1, ame7os_flip7, Bool.and_eq_true, beq_iff_eq] at h0 h1
  exact ame7os_inC_inC1_disjoint_raw (w 0) (w 4) (w 5) ⟨h0.1.1.1, h1.1.1.1⟩

def ame7os_encD (m : Fin 16) (i : Fin 7) : Fin 2 :=
  let b0 := m.1 % 2
  let b1 := (m.1 / 2) % 2
  let b2 := (m.1 / 4) % 2
  let co := (m.1 / 8) % 2
  match i.1 with
  | 0 => ⟨(b0 + b1 + co) % 2, Nat.mod_lt _ (by decide)⟩
  | 1 => ⟨(b1 + b2 + co) % 2, Nat.mod_lt _ (by decide)⟩
  | 2 => ⟨(b0 + b1 + b2 + co) % 2, Nat.mod_lt _ (by decide)⟩
  | 3 => ⟨(b0 + b2 + co) % 2, Nat.mod_lt _ (by decide)⟩
  | 4 => ⟨(b0 + co) % 2, Nat.mod_lt _ (by decide)⟩
  | 5 => ⟨(b1 + co) % 2, Nat.mod_lt _ (by decide)⟩
  | _ => ⟨(b2 + co) % 2, Nat.mod_lt _ (by decide)⟩

def ame7os_decD (w : Config 7 2) : Fin 16 :=
  let co := ((w 0).1 + (w 4).1 + (w 5).1) % 2
  let b0 := ((w 4).1 + co) % 2
  let b1 := ((w 5).1 + co) % 2
  let b2 := ((w 6).1 + co) % 2
  ⟨b0 + 2 * b1 + 4 * b2 + 8 * co, by omega⟩

lemma ame7os_decD_encD (m : Fin 16) : ame7os_decD (ame7os_encD m) = m := by
  revert m; decide

lemma ame7os_encD_injective : Function.Injective ame7os_encD := by
  intro m₁ m₂ h
  have := congrArg ame7os_decD h
  rwa [ame7os_decD_encD, ame7os_decD_encD] at this

lemma ame7os_inC_encD (m : Fin 16) :
    ame7os_inC (ame7os_encD m) = decide (m.1 < 8) := by
  revert m; decide

lemma ame7os_inC1_encD (m : Fin 16) :
    ame7os_inC1 (ame7os_encD m) = decide (8 ≤ m.1) := by
  revert m; decide

private def ame7os_mk7 (x0 x1 x2 x3 x4 x5 x6 : Fin 2) : Config 7 2 :=
  fun i => match i.1 with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => x6

private lemma ame7os_encD_decD_raw (x0 x1 x2 x3 x4 x5 x6 : Fin 2) (i : Fin 7)
    (h : ame7os_inC (ame7os_mk7 x0 x1 x2 x3 x4 x5 x6) = true ∨
         ame7os_inC1 (ame7os_mk7 x0 x1 x2 x3 x4 x5 x6) = true) :
    ame7os_encD (ame7os_decD (ame7os_mk7 x0 x1 x2 x3 x4 x5 x6)) i =
      ame7os_mk7 x0 x1 x2 x3 x4 x5 x6 i := by
  revert x0 x1 x2 x3 x4 x5 x6 i h; decide

lemma ame7os_encD_decD_of_inD (w : Config 7 2)
    (hw : ame7os_inC w = true ∨ ame7os_inC1 w = true) :
    ame7os_encD (ame7os_decD w) = w := by
  have hmk : ame7os_mk7 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) = w := by
    funext i; fin_cases i <;> rfl
  rw [← hmk] at hw ⊢
  funext i
  exact ame7os_encD_decD_raw (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) i hw

private def ame7os_xor16 (m n : Fin 16) : Fin 16 :=
  ⟨(m.1 ^^^ n.1) % 16, Nat.mod_lt _ (by decide)⟩

private lemma ame7os_xor16_self (m n : Fin 16) : ame7os_xor16 (ame7os_xor16 m n) n = m := by
  revert m n; decide

private lemma ame7os_xor16_zero_left (n : Fin 16) : ame7os_xor16 0 n = n := by
  revert n; decide

private lemma ame7os_encD_xor (m n : Fin 16) (i : Fin 7) :
    (ame7os_encD (ame7os_xor16 m n) i).1 = ((ame7os_encD m i).1 + (ame7os_encD n i).1) % 2 := by
  revert m n i; decide

private lemma ame7os_xor16_inC (m n : Fin 16)
    (h : (m.1 < 8 ∧ n.1 < 8) ∨ (8 ≤ m.1 ∧ 8 ≤ n.1)) :
    (ame7os_xor16 m n).1 < 8 := by
  revert m n h; decide

private lemma ame7os_xor16_inC1 (m n : Fin 16)
    (h : (m.1 < 8 ∧ 8 ≤ n.1) ∨ (8 ≤ m.1 ∧ n.1 < 8)) :
    8 ≤ (ame7os_xor16 m n).1 := by
  revert m n h; decide

private lemma ame7os_encD_C_weight4 (m : Fin 16) (hm0 : m ≠ 0) (hm8 : m.1 < 8) :
    (List.finRange 7).foldr (fun i acc => if (ame7os_encD m i).1 == 1 then acc + 1 else acc) 0 = 4 := by
  revert m hm0 hm8; decide

def ame7os_inFano (t i : Fin 7) : Bool :=
  i.1 == t.1 || i.1 == (t.1 + 1) % 7 || i.1 == (t.1 + 3) % 7

private lemma ame7os_inFano_card (t : Fin 7) :
    (List.finRange 7).foldr (fun i acc => if ame7os_inFano t i then acc + 1 else acc) 0 = 3 := by
  revert t; decide

private lemma ame7os_encD_C1_fano (m : Fin 16) (hm8 : 8 ≤ m.1) :
    (∀ i : Fin 7, (ame7os_encD m i).1 = 1) ∨
    ∃ t : Fin 7, ∀ i : Fin 7, (ame7os_encD m i).1 = 1 ↔ ame7os_inFano t i = true := by
  revert m hm8; decide

private lemma ame7os_foldr_count_eq_card {α : Type*} [DecidableEq α] (p : α → Bool)
    (l : List α) (hl : l.Nodup) :
    l.foldr (fun m acc => if p m then acc + 1 else acc) 0 =
      (l.toFinset.filter fun m => p m = true).card := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2, List.toFinset_cons]
    have ha : a ∉ as.toFinset := by simpa using hl.1
    have hsum : ∀ s : Finset α, (s.filter fun m => p m = true).card =
        ∑ m ∈ s, if p m = true then 1 else 0 := fun s => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum, hsum, Finset.sum_insert ha]
    by_cases hpa : p a = true <;> simp [hpa] <;> omega

private lemma ame7os_fin7_count_eq_card (p : Fin 7 → Bool) :
    (List.finRange 7).foldr (fun i acc => if p i then acc + 1 else acc) 0 =
      (Finset.univ.filter fun i : Fin 7 => p i = true).card := by
  have h := ame7os_foldr_count_eq_card p (List.finRange 7) (List.nodup_finRange 7)
  have hu : (List.finRange 7).toFinset = Finset.univ := by ext i; simp [List.mem_finRange]
  rwa [hu] at h

private lemma ame7os_fin16_count_eq_card (p : Fin 16 → Bool) :
    (List.finRange 16).foldr (fun m acc => if p m then acc + 1 else acc) 0 =
      (Finset.univ.filter fun m : Fin 16 => p m = true).card := by
  have h := ame7os_foldr_count_eq_card p (List.finRange 16) (List.nodup_finRange 16)
  have hu : (List.finRange 16).toFinset = Finset.univ := by ext m; simp [List.mem_finRange]
  rwa [hu] at h

private lemma ame7os_ker_count_two_ord (a b c : Fin 7) (hab : a < b) (hbc : b < c) :
    (List.finRange 16).foldr (fun m acc =>
      if ame7os_encD m a == 0 && ame7os_encD m b == 0 && ame7os_encD m c == 0
      then acc + 1 else acc) 0 = 2 := by
  revert a b c hab hbc; decide

private lemma ame7os_ker_card_two_ord (a b c : Fin 7) (hab : a < b) (hbc : b < c) :
    (Finset.univ.filter fun m : Fin 16 =>
      ame7os_encD m a = 0 ∧ ame7os_encD m b = 0 ∧ ame7os_encD m c = 0).card = 2 := by
  have h := ame7os_ker_count_two_ord a b c hab hbc
  rw [ame7os_fin16_count_eq_card] at h
  refine (congrArg Finset.card ?_).trans h
  ext m
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

private lemma ame7os_ker_card_two (s0 s1 s2 : Fin 7)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    (Finset.univ.filter fun m : Fin 16 =>
      ame7os_encD m s0 = 0 ∧ ame7os_encD m s1 = 0 ∧ ame7os_encD m s2 = 0).card = 2 := by
  have hrew : ∀ a b c : Fin 7,
      (∀ m : Fin 16, (ame7os_encD m s0 = 0 ∧ ame7os_encD m s1 = 0 ∧ ame7os_encD m s2 = 0) ↔
        (ame7os_encD m a = 0 ∧ ame7os_encD m b = 0 ∧ ame7os_encD m c = 0)) →
      a < b → b < c →
      (Finset.univ.filter fun m : Fin 16 =>
        ame7os_encD m s0 = 0 ∧ ame7os_encD m s1 = 0 ∧ ame7os_encD m s2 = 0).card = 2 := by
    intro a b c hiff hab hbc
    refine (congrArg Finset.card ?_).trans (ame7os_ker_card_two_ord a b c hab hbc)
    ext m; simp [hiff m]
  rcases lt_or_gt_of_ne h01 with h01 | h10
  · rcases lt_or_gt_of_ne h12 with h12 | h21
    · exact hrew s0 s1 s2 (fun _ => Iff.rfl) h01 h12
    · rcases lt_or_gt_of_ne h02 with h02 | h20
      · exact hrew s0 s2 s1 (fun _ => by tauto) h02 h21
      · exact hrew s2 s0 s1 (fun _ => by tauto) h20 h01
  · rcases lt_or_gt_of_ne h02 with h02 | h20
    · exact hrew s1 s0 s2 (fun _ => by tauto) h10 h02
    · rcases lt_or_gt_of_ne h12 with h12 | h21
      · exact hrew s1 s2 s0 (fun _ => by tauto) h12 h20
      · exact hrew s2 s1 s0 (fun _ => by tauto) h21 h10

def ame7os_projL (π : Equiv.Perm (Fin 7)) (m : Fin 16) : Config 3 2 :=
  fun i => ame7os_encD m (π.symm ⟨i.1, by omega⟩)

def ame7os_projR (π : Equiv.Perm (Fin 7)) (m : Fin 16) : Config 4 2 :=
  fun j => ame7os_encD m (π.symm ⟨3 + j.1, by omega⟩)

lemma ame7os_encD_eq_combine_iff (π : Equiv.Perm (Fin 7)) (m : Fin 16)
    (r : Config 3 2) (bz : Config 4 2) :
    ame7os_encD m = permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) r bz) ↔
      ame7os_projL π m = r ∧ ame7os_projR π m = bz := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (π.symm ⟨i.1, by omega⟩)
      have hlt : (π (π.symm ⟨i.1, by omega⟩)).1 < 3 := by simp [i.isLt]
      simpa [ame7os_projL, permuteConfig, combineFirst, hlt] using hi
    · funext j
      have hj := congrFun h (π.symm ⟨3 + j.1, by omega⟩)
      have hge : ¬ (π (π.symm ⟨3 + j.1, by omega⟩)).1 < 3 := by simp
      have hidx : (⟨(π (π.symm ⟨3 + j.1, by omega⟩)).1 - 3, by omega⟩ : Fin 4) = j :=
        Fin.ext (by simp)
      simpa [ame7os_projR, permuteConfig, combineFirst, hge, hidx] using hj
  · rintro ⟨hL, hR⟩
    funext i
    by_cases hlt : (π i).1 < 3
    · have hi := congrFun hL ⟨(π i).1, hlt⟩
      have harg : π.symm ⟨(π i).1, by omega⟩ = i := by
        have : (⟨(π i).1, by omega⟩ : Fin 7) = π i := Fin.ext rfl
        rw [this, Equiv.symm_apply_apply]
      simpa [ame7os_projL, permuteConfig, combineFirst, hlt, harg] using hi
    · have hi := congrFun hR ⟨(π i).1 - 3, by omega⟩
      have harg : π.symm ⟨3 + ((π i).1 - 3), by omega⟩ = i := by
        have : (⟨3 + ((π i).1 - 3), by omega⟩ : Fin 7) = π i := Fin.ext (by dsimp only; omega)
        rw [this, Equiv.symm_apply_apply]
      simpa [ame7os_projR, permuteConfig, combineFirst, hlt, harg] using hi

lemma ame7os_projL_fiber_card (π : Equiv.Perm (Fin 7)) (r : Config 3 2) :
    (Finset.univ.filter fun m : Fin 16 => ame7os_projL π m = r).card = 2 := by
  let s0 : Fin 7 := π.symm 0
  let s1 : Fin 7 := π.symm 1
  let s2 : Fin 7 := π.symm 2
  have h01 : s0 ≠ s1 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have h02 : s0 ≠ s2 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have h12 : s1 ≠ s2 := fun h => by have := π.symm.injective h; exact absurd this (by decide)
  have hker : (Finset.univ.filter fun m : Fin 16 => ame7os_projL π m = (fun _ => 0)).card = 2 := by
    refine (congrArg Finset.card ?_).trans (ame7os_ker_card_two s0 s1 s2 h01 h02 h12)
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm
      exact ⟨congrFun hm 0, congrFun hm 1, congrFun hm 2⟩
    · rintro ⟨h0, h1, h2⟩
      funext k; fin_cases k
      · exact h0
      · exact h1
      · exact h2
  have hfiber_of_mem : ∀ r' : Config 3 2, (∃ m₀ : Fin 16, ame7os_projL π m₀ = r') →
      (Finset.univ.filter fun m : Fin 16 => ame7os_projL π m = r').card = 2 := by
    intro r' ⟨m₀, hm₀⟩
    refine Eq.trans ?_ hker
    refine Finset.card_bij (fun m _ => ame7os_xor16 m m₀) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      funext k; apply Fin.ext
      have h1 := ame7os_encD_xor m m₀ (π.symm ⟨k.1, by omega⟩)
      have h2 := congrFun hm k
      have h3 := congrFun hm₀ k
      dsimp only [ame7os_projL] at h2 h3 ⊢
      rw [h1, h2, h3]
      have := (r' k).isLt; omega
    · intro m₁ _ m₂ _ heq
      have := congrArg (fun x => ame7os_xor16 x m₀) heq
      simpa [ame7os_xor16_self] using this
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨ame7os_xor16 m m₀, ?_, ame7os_xor16_self m m₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext k; apply Fin.ext
      have h1 := ame7os_encD_xor m m₀ (π.symm ⟨k.1, by omega⟩)
      have h2 := congrFun hm k
      have h3 := congrFun hm₀ k
      dsimp only [ame7os_projL] at h2 h3 ⊢
      rw [h1, h2, h3]
      have := (r' k).isLt; omega
  have him_card : (Finset.univ.image (ame7os_projL π)).card = 8 := by
    have hsum : ∑ r' ∈ Finset.univ.image (ame7os_projL π),
        (Finset.univ.filter fun m : Fin 16 => ame7os_projL π m = r').card = 16 := by
      rw [← Finset.card_eq_sum_card_image (f := ame7os_projL π) (s := Finset.univ)]
      simp
    have hconst : ∑ r' ∈ Finset.univ.image (ame7os_projL π),
        (Finset.univ.filter fun m : Fin 16 => ame7os_projL π m = r').card =
        (Finset.univ.image (ame7os_projL π)).card * 2 := by
      calc
        _ = ∑ _r' ∈ Finset.univ.image (ame7os_projL π), 2 := by
              refine Finset.sum_congr rfl fun r' hr' => ?_
              rcases Finset.mem_image.mp hr' with ⟨m₀, _, rfl⟩
              exact hfiber_of_mem _ ⟨m₀, rfl⟩
        _ = (Finset.univ.image (ame7os_projL π)).card * 2 := by simp [Finset.sum_const]
    omega
  have him_univ : Finset.univ.image (ame7os_projL π) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [him_card, Finset.card_univ, card_config]
    norm_num
  have hr_mem : r ∈ Finset.univ.image (ame7os_projL π) := by
    rw [him_univ]; exact Finset.mem_univ r
  rcases Finset.mem_image.mp hr_mem with ⟨m₀, _, hm₀⟩
  exact hfiber_of_mem r ⟨m₀, hm₀⟩

lemma ame7os_same_coset_eq_of_agree_B (π : Equiv.Perm (Fin 7))
    {rx ry : Config 3 2} {bz : Config 4 2}
    (hsame :
      (ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
       ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true) ∨
      (ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
       ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true)) :
    rx = ry := by
  set wx := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)
  set wy := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)
  let mx := ame7os_decD wx
  let my := ame7os_decD wy
  have hwx : ame7os_encD mx = wx := ame7os_encD_decD_of_inD wx (by
    rcases hsame with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)
  have hwy : ame7os_encD my = wy := ame7os_encD_decD_of_inD wy (by
    rcases hsame with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)
  have hcoset : (mx.1 < 8 ∧ my.1 < 8) ∨ (8 ≤ mx.1 ∧ 8 ≤ my.1) := by
    rcases hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      rw [← hwx, ame7os_inC_encD, decide_eq_true_eq] at hx
      rw [← hwy, ame7os_inC_encD, decide_eq_true_eq] at hy
      exact ⟨hx, hy⟩
    · right
      rw [← hwx, ame7os_inC1_encD, decide_eq_true_eq] at hx
      rw [← hwy, ame7os_inC1_encD, decide_eq_true_eq] at hy
      exact ⟨hx, hy⟩
  let md := ame7os_xor16 mx my
  have hmd8 : md.1 < 8 := ame7os_xor16_inC mx my hcoset
  have hmd_zero : md = 0 := by
    by_contra hne
    have hwt4 := ame7os_encD_C_weight4 md hne hmd8
    rw [ame7os_fin7_count_eq_card] at hwt4
    have hsub : (Finset.univ.filter fun i : Fin 7 => (ame7os_encD md i).1 == 1) ⊆
        (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi ⊢
      by_contra hge
      have hagree : wx i = wy i := by simp [wx, wy, permuteConfig, combineFirst, hge]
      have hxor : (ame7os_encD md i).1 = ((wy i).1 + (wy i).1) % 2 := by
        simpa [md, hwx, hwy, hagree] using ame7os_encD_xor mx my i
      rw [hxor] at hi
      omega
    have hcardS : (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3).card = 3 := by
      have hbij : (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3).card =
          (Finset.univ.filter fun j : Fin 7 => j.1 < 3).card := by
        refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
        · intro i hi; simpa using hi
        · intro i₁ _ i₂ _ h; exact π.injective h
        · intro j hj; exact ⟨π.symm j, by simpa using hj, by simp⟩
      rw [hbij]; decide
    have hle := Finset.card_le_card hsub
    omega
  have hmeq : mx = my := by
    have h1 := congrArg (fun x => ame7os_xor16 x my) hmd_zero
    simpa [md, ame7os_xor16_self, ame7os_xor16_zero_left] using h1
  exact ((ame7os_encD_eq_combine_iff π mx rx bz).mp hwx).1.symm.trans
    (hmeq ▸ ((ame7os_encD_eq_combine_iff π my ry bz).mp hwy).1)

lemma ame7os_cross_coset_implies_fano (π : Equiv.Perm (Fin 7))
    {rx ry : Config 3 2} {bz : Config 4 2}
    (hcross :
      (ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
       ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true) ∨
      (ame7os_inC1 (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)) = true ∧
       ame7os_inC (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)) = true)) :
    ∃ t : Fin 7, ∀ i : Fin 7, (π i).1 < 3 ↔ ame7os_inFano t i = true := by
  set wx := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) rx bz)
  set wy := permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) ry bz)
  let mx := ame7os_decD wx
  let my := ame7os_decD wy
  have hwx : ame7os_encD mx = wx := ame7os_encD_decD_of_inD wx (by
    rcases hcross with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)
  have hwy : ame7os_encD my = wy := ame7os_encD_decD_of_inD wy (by
    rcases hcross with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inr h; exact Or.inl h)
  have hcoset : (mx.1 < 8 ∧ 8 ≤ my.1) ∨ (8 ≤ mx.1 ∧ my.1 < 8) := by
    rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      rw [← hwx, ame7os_inC_encD, decide_eq_true_eq] at hx
      rw [← hwy, ame7os_inC1_encD, decide_eq_true_eq] at hy
      exact ⟨hx, hy⟩
    · right
      rw [← hwx, ame7os_inC1_encD, decide_eq_true_eq] at hx
      rw [← hwy, ame7os_inC_encD, decide_eq_true_eq] at hy
      exact ⟨hx, hy⟩
  let md := ame7os_xor16 mx my
  have hmd8 : 8 ≤ md.1 := ame7os_xor16_inC1 mx my hcoset
  have hvanish : ∀ i : Fin 7, ¬ (π i).1 < 3 → (ame7os_encD md i).1 = 0 := by
    intro i hi
    have hagree : wx i = wy i := by simp [wx, wy, permuteConfig, combineFirst, hi]
    have hxor : (ame7os_encD md i).1 = ((wy i).1 + (wy i).1) % 2 := by
      simpa [md, hwx, hwy, hagree] using ame7os_encD_xor mx my i
    rw [hxor]
    omega
  rcases ame7os_encD_C1_fano md hmd8 with hall1 | ⟨t, ht⟩
  · exfalso
    have h1 := hall1 (π.symm 3)
    have h0 := hvanish (π.symm 3) (by simp)
    omega
  · refine ⟨t, ?_⟩
    have hsub : (Finset.univ.filter fun i : Fin 7 => ame7os_inFano t i = true) ⊆
        (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have h1 := (ht i).mpr hi
      have h0 := hvanish i hge
      omega
    have hcardF : (Finset.univ.filter fun i : Fin 7 => ame7os_inFano t i = true).card = 3 := by
      rw [← ame7os_fin7_count_eq_card]; exact ame7os_inFano_card t
    have hcardS : (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3).card = 3 := by
      have hbij : (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3).card =
          (Finset.univ.filter fun j : Fin 7 => j.1 < 3).card := by
        refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
        · intro i hi; simpa using hi
        · intro i₁ _ i₂ _ h; exact π.injective h
        · intro j hj; exact ⟨π.symm j, by simpa using hj, by simp⟩
      rw [hbij]; decide
    have heq : (Finset.univ.filter fun i : Fin 7 => ame7os_inFano t i = true) =
        (Finset.univ.filter fun i : Fin 7 => (π i).1 < 3) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i
    have := Finset.ext_iff.mp heq i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this.symm

end OpenProofs.Lib
