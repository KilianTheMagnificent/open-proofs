import FormalConjectures.GreensOpenProblems.«38»

/-!
# `Green38.green_38.variants.best_upper`

Upstream: `Green38.green_38.variants.best_upper` (category research solved), `FormalConjectures/GreensOpenProblems/38.lean` line 132.
Proof idea: Lovász's theta bound on the strong powers of `C_7` via discrete Fourier analysis on
`𝔽₇ n = Fin n → ZMod 7`. Define `w : ZMod 7 → ℝ` supported on `{-1, 0, 1}` with `w 0 = 1` and
`w (±1) = 1 / (2 cos(π/7))`, and let `W(x) = ∏ i, w (x i)`. Its 1D Fourier transform
`ŵ(k) = 1 + cos(2πk/7) / cos(π/7)` is nonnegative for every `k : ZMod 7`, so `Ŵ(k) = ∏ i, ŵ (k i) ≥ 0`.
For any admissible `A : Finset (𝔽₇ n)`, `∑ a ∈ A, ∑ b ∈ A, W (a - b) = |A|`. Expanding by Fourier
inversion and keeping only the `k = 0` term gives `(7 / C₂)^n * |A|^2 ≤ 7^n * |A|`, hence `|A| ≤ C₂^n`.
-/

open Filter Set
open scoped Pointwise
open Green38

namespace OpenProofs.Green38

private lemma cos_pi_div_seven_pos : 0 < Real.cos (Real.pi / 7) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma c2_pos : 0 < C₂ := by
  unfold C₂
  have hc := cos_pi_div_seven_pos
  positivity

private noncomputable def w7 (x : ZMod 7) : ℝ :=
  if x = 0 then 1
  else if x = 1 ∨ x = -1 then 1 / (2 * Real.cos (Real.pi / 7))
  else 0

private noncomputable def what7 (k : ZMod 7) : ℝ :=
  1 + Real.cos (2 * Real.pi * (k.val : ℝ) / 7) / Real.cos (Real.pi / 7)

private lemma what7_nonneg (k : ZMod 7) : 0 ≤ what7 k := by
  have hc : 0 < Real.cos (Real.pi / 7) := cos_pi_div_seven_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : Real.cos (2 * Real.pi / 7) > 0 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3le : Real.cos (3 * Real.pi / 7) ≤ Real.cos (Real.pi / 7) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h4 : -Real.cos (Real.pi / 7) ≤ Real.cos (4 * Real.pi / 7) := by
    have heq : 4 * Real.pi / 7 = Real.pi - 3 * Real.pi / 7 := by ring
    rw [heq, Real.cos_pi_sub]
    linarith
  have h6 : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
    have heq : 6 * Real.pi / 7 = Real.pi - Real.pi / 7 := by ring
    rw [heq, Real.cos_pi_sub]
  have h8 : Real.cos (8 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
    have heq : 8 * Real.pi / 7 = Real.pi / 7 + Real.pi := by ring
    rw [heq, Real.cos_add_pi]
  have h10 : Real.cos (10 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
    have heq : 10 * Real.pi / 7 = 2 * Real.pi - 4 * Real.pi / 7 := by ring
    rw [heq, Real.cos_two_pi_sub]
  have h12 : Real.cos (12 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
    have heq : 12 * Real.pi / 7 = 2 * Real.pi - 2 * Real.pi / 7 := by ring
    rw [heq, Real.cos_two_pi_sub]
  unfold what7
  rw [show (1 : ℝ) + Real.cos (2 * Real.pi * (k.val : ℝ) / 7) / Real.cos (Real.pi / 7) =
      (Real.cos (Real.pi / 7) +
      Real.cos (2 * Real.pi * (k.val : ℝ) / 7)) / Real.cos (Real.pi / 7) by field_simp]
  apply div_nonneg _ hc.le
  generalize hm : k.val = m
  have hm7 : m < 7 := hm ▸ ZMod.val_lt k
  interval_cases m
  · simp; linarith
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 7 = 2 * Real.pi / 7 by push_cast; ring]; linarith
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 7 = 4 * Real.pi / 7 by push_cast; ring]; linarith
  · rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / 7 = 6 * Real.pi / 7 by push_cast; ring, h6]; linarith
  · rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / 7 = 8 * Real.pi / 7 by push_cast; ring, h8]; linarith
  · rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / 7 = 10 * Real.pi / 7 by push_cast; ring, h10]; linarith
  · rw [show 2 * Real.pi * ((6 : ℕ) : ℝ) / 7 = 12 * Real.pi / 7 by push_cast; ring, h12]; linarith

private lemma what7_zero : what7 0 = 7 / C₂ := by
  have hc : Real.cos (Real.pi / 7) ≠ 0 := cos_pi_div_seven_pos.ne'
  have hc1 : 1 + Real.cos (Real.pi / 7) ≠ 0 := by linarith [cos_pi_div_seven_pos]
  unfold what7 C₂
  simp
  field_simp
  ring

private noncomputable def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma zeta7_pow_seven : zeta7 ^ 7 = 1 := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  have h : ((7 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 7) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta7_ne_one : zeta7 ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  have hzre : zeta7.re = Real.cos (2 * Real.pi / 7) := by
    unfold zeta7
    have heq : (2 * Real.pi * Complex.I / 7 : ℂ) = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  rw [hzre, Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi / 7) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  rw [Real.cos_zero] at hlt
  linarith

private lemma zeta7_pow_mod (m : ℕ) : zeta7 ^ (m % 7) = zeta7 ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 7]
  rw [pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]

private lemma star_zeta7 : starRingEnd ℂ zeta7 = zeta7 ^ 6 := by
  have h1 : starRingEnd ℂ zeta7 * zeta7 = 1 := by
    unfold zeta7
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I / 7) + 2 * ↑Real.pi * Complex.I / 7 = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg, Complex.exp_zero]
  have h2 : zeta7 ^ 6 * zeta7 = 1 := by
    rw [← pow_succ, zeta7_pow_seven]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private noncomputable def chi7 (k x : ZMod 7) : ℂ := zeta7 ^ (k * x).val

private lemma chi7_add (k x y : ZMod 7) : chi7 k (x + y) = chi7 k x * chi7 k y := by
  unfold chi7
  rw [mul_add, ZMod.val_add, zeta7_pow_mod, pow_add]

private lemma chi7_neg (k x : ZMod 7) : chi7 k (-x) = starRingEnd ℂ (chi7 k x) := by
  unfold chi7
  rw [map_pow, star_zeta7, ← pow_mul]
  have h6eq : (6 : ZMod 7) = -1 := by decide
  have hneg : k * (-x) = (6 : ZMod 7) * (k * x) := by rw [h6eq]; ring
  rw [hneg, ZMod.val_mul, zeta7_pow_mod]
  have h6 : (6 : ZMod 7).val = 6 := by decide
  rw [h6]

private lemma chi7_zero_left (x : ZMod 7) : chi7 0 x = 1 := by
  simp [chi7]

private lemma chi7_zero_right (k : ZMod 7) : chi7 k 0 = 1 := by
  simp [chi7]

private lemma sum_chi7 (x : ZMod 7) : ∑ k : ZMod 7, chi7 k x = if x = 0 then 7 else 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  split_ifs with hx
  · subst hx
    simp [chi7_zero_right]
  · have hbij : ∑ k : ZMod 7, chi7 k x = ∑ y : ZMod 7, zeta7 ^ y.val := by
      refine Fintype.sum_equiv (Equiv.mulRight₀ x hx) _ _ ?_
      intro k
      rfl
    rw [hbij]
    have hsum : ∑ y : ZMod 7, zeta7 ^ y.val = ∑ m ∈ Finset.range 7, zeta7 ^ m := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => zeta7 ^ m) 7]
      rfl
    rw [hsum]
    have hgeom := geom_sum_mul zeta7 7
    rw [zeta7_pow_seven, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr zeta7_ne_one)

private lemma what7_eq_sum (k : ZMod 7) :
    (what7 k : ℂ) = ∑ y : ZMod 7, (w7 y : ℂ) * chi7 k (-y) := by
  have hsum : ∑ y : ZMod 7, (w7 y : ℂ) * chi7 k (-y) =
      (w7 0 : ℂ) * chi7 k (-0) + (w7 1 : ℂ) * chi7 k (-1) + (w7 (-1) : ℂ) * chi7 k (-(-1)) := by
    rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 7) ≠ 1 by decide, show (0 : ZMod 7) ≠ 2 by decide,
      show (0 : ZMod 7) ≠ 3 by decide, show (0 : ZMod 7) ≠ 4 by decide,
      show (0 : ZMod 7) ≠ 5 by decide, show (0 : ZMod 7) ≠ 6 by decide,
      show (1 : ZMod 7) ≠ 2 by decide, show (1 : ZMod 7) ≠ 3 by decide,
      show (1 : ZMod 7) ≠ 4 by decide, show (1 : ZMod 7) ≠ 5 by decide,
      show (1 : ZMod 7) ≠ 6 by decide, show (2 : ZMod 7) ≠ 3 by decide,
      show (2 : ZMod 7) ≠ 4 by decide, show (2 : ZMod 7) ≠ 5 by decide,
      show (2 : ZMod 7) ≠ 6 by decide, show (3 : ZMod 7) ≠ 4 by decide,
      show (3 : ZMod 7) ≠ 5 by decide, show (3 : ZMod 7) ≠ 6 by decide,
      show (4 : ZMod 7) ≠ 5 by decide, show (4 : ZMod 7) ≠ 6 by decide,
      show (5 : ZMod 7) ≠ 6 by decide, or_self, not_false_eq_true]
    have hw2 : w7 2 = 0 := by unfold w7; rw [if_neg (by decide), if_neg (by decide)]
    have hw3 : w7 3 = 0 := by unfold w7; rw [if_neg (by decide), if_neg (by decide)]
    have hw4 : w7 4 = 0 := by unfold w7; rw [if_neg (by decide), if_neg (by decide)]
    have hw5 : w7 5 = 0 := by unfold w7; rw [if_neg (by decide), if_neg (by decide)]
    have h6eq : (6 : ZMod 7) = -1 := by decide
    rw [hw2, hw3, hw4, hw5, h6eq]
    simp
    ring
  rw [hsum]
  have hw0 : w7 0 = 1 := by simp [w7]
  have hw1 : w7 1 = 1 / (2 * Real.cos (Real.pi / 7)) := by
    unfold w7
    rw [if_neg (by decide), if_pos (Or.inl rfl)]
  have hwm1 : w7 (-1) = 1 / (2 * Real.cos (Real.pi / 7)) := by
    unfold w7
    rw [if_neg (by decide), if_pos (Or.inr rfl)]
  rw [hw0, hw1, hwm1, neg_zero, chi7_zero_right, neg_neg, chi7_neg]
  have hre : (chi7 k 1).re = Real.cos (2 * Real.pi * (k.val : ℝ) / 7) := by
    unfold chi7 zeta7
    rw [mul_one, ← Complex.exp_nat_mul]
    have heq : (k.val : ℂ) * (2 * ↑Real.pi * Complex.I / 7) =
        ((2 * Real.pi * (k.val : ℝ) / 7 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  have hpair : starRingEnd ℂ (chi7 k 1) + chi7 k 1 =
      2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / 7) : ℂ) := by
    rw [add_comm, Complex.add_conj, hre]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hc : (Real.cos (Real.pi / 7) : ℂ) ≠ 0 := by
    exact_mod_cast cos_pi_div_seven_pos.ne'
  unfold what7
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  calc
    (1 : ℂ) + (Real.cos (2 * Real.pi * (k.val : ℝ) / 7) : ℂ) / (Real.cos (Real.pi / 7) : ℂ)
        = 1 + (1 / (2 * (Real.cos (Real.pi / 7) : ℂ))) *
            (2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / 7) : ℂ)) := by field_simp
    _ = 1 + (1 / (2 * (Real.cos (Real.pi / 7) : ℂ))) * (starRingEnd ℂ (chi7 k 1) + chi7 k 1) := by
        rw [hpair]
    _ = 1 * 1 + 1 / (2 * (Real.cos (Real.pi / 7) : ℂ)) * (starRingEnd ℂ) (chi7 k 1) +
        1 / (2 * (Real.cos (Real.pi / 7) : ℂ)) * chi7 k 1 := by ring

private lemma fourier_inv_1d (x : ZMod 7) :
    ∑ k : ZMod 7, (what7 k : ℂ) * chi7 k x = 7 * (w7 x : ℂ) := by
  simp_rw [what7_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod 7,
      ∑ k : ZMod 7, (w7 y : ℂ) * chi7 k (-y) * chi7 k x =
        (w7 y : ℂ) * (if x - y = 0 then 7 else 0) := by
    intro y
    rw [← sum_chi7 (x - y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, chi7_add]
    ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single x]
  · simp
    ring
  · intro y _ hyx
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
    simp [hne]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

private noncomputable def Wn {n : ℕ} (x : 𝔽₇ n) : ℝ := ∏ i : Fin n, w7 (x i)

private noncomputable def Whatn {n : ℕ} (k : 𝔽₇ n) : ℝ := ∏ i : Fin n, what7 (k i)

private noncomputable def Chin {n : ℕ} (k x : 𝔽₇ n) : ℂ := ∏ i : Fin n, chi7 (k i) (x i)

private lemma fourier_inv_nd {n : ℕ} (x : 𝔽₇ n) :
    ∑ k : 𝔽₇ n, (Whatn k : ℂ) * Chin k x = (7 : ℂ) ^ n * (Wn x : ℂ) := by
  unfold Whatn Chin Wn
  simp only [Complex.ofReal_prod]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : ZMod 7) => (what7 a : ℂ) * chi7 a (x i))]
  simp_rw [fourier_inv_1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_le_c2_pow {n : ℕ} (A : Finset (𝔽₇ n)) (hA : IntersectsOnlyAtZero A) :
    (A.card : ℝ) ≤ C₂ ^ n := by
  have hWsum : ∑ a ∈ A, ∑ b ∈ A, Wn (a - b) = (A.card : ℝ) := by
    have hdiag : ∀ a ∈ A, ∑ b ∈ A, Wn (a - b) = 1 := by
      intro a ha
      rw [Finset.sum_eq_single a]
      · simp [Wn, w7]
      · intro b hb hba
        have hmem : a - b ∈ A - A := Finset.sub_mem_sub ha hb
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
        have hnot : ¬ ∀ i, (a - b) i ∈ ({-1, 0, 1} : Finset (ZMod 7)) := fun hall =>
          hne (hA (a - b) hmem hall)
        push_neg at hnot
        obtain ⟨i, hi⟩ := hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        unfold w7
        rw [if_neg hi.2.1, if_neg (by tauto)]
      · intro ha'; exact (ha' ha).elim
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hparsevalC :
      ((7 : ℝ) ^ n * (A.card : ℝ) : ℂ) =
        ∑ k : 𝔽₇ n, (Whatn k : ℂ) * ((Complex.normSq (∑ a ∈ A, Chin k a) : ℝ) : ℂ) := by
    calc
      ((7 : ℝ) ^ n * (A.card : ℝ) : ℂ)
          = (7 : ℂ) ^ n * (∑ a ∈ A, ∑ b ∈ A, (Wn (a - b) : ℂ)) := by
            rw [← hWsum]; push_cast; rfl
      _ = ∑ a ∈ A, ∑ b ∈ A, (7 : ℂ) ^ n * (Wn (a - b) : ℂ) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ a ∈ A, ∑ b ∈ A, ∑ k : 𝔽₇ n, (Whatn k : ℂ) * Chin k (a - b) := by
            simp_rw [fourier_inv_nd]
      _ = ∑ a ∈ A, ∑ k : 𝔽₇ n, ∑ b ∈ A, (Whatn k : ℂ) * Chin k (a - b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k : 𝔽₇ n, ∑ a ∈ A, ∑ b ∈ A, (Whatn k : ℂ) * Chin k (a - b) := Finset.sum_comm
      _ = ∑ k : 𝔽₇ n, (Whatn k : ℂ) * ((Complex.normSq (∑ a ∈ A, Chin k a) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hchi : Chin k (a - b) = Chin k a * starRingEnd ℂ (Chin k b) := by
              unfold Chin
              rw [map_prod, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp only [Pi.sub_apply, sub_eq_add_neg, chi7_add, chi7_neg]
            rw [hchi]
  have hparseval :
      (7 : ℝ) ^ n * (A.card : ℝ) =
        ∑ k : 𝔽₇ n, Whatn k * Complex.normSq (∑ a ∈ A, Chin k a) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hparsevalC
  have hterm_nonneg : ∀ k : 𝔽₇ n, 0 ≤ Whatn k * Complex.normSq (∑ a ∈ A, Chin k a) := by
    intro k
    exact mul_nonneg (Finset.prod_nonneg fun i _ => what7_nonneg (k i)) (Complex.normSq_nonneg _)
  have hzero_le :
      Whatn (0 : 𝔽₇ n) * Complex.normSq (∑ a ∈ A, Chin 0 a) ≤ (7 : ℝ) ^ n * (A.card : ℝ) := by
    rw [hparseval]
    exact Finset.single_le_sum (fun k _ => hterm_nonneg k) (Finset.mem_univ 0)
  have hWhat0 : Whatn (0 : 𝔽₇ n) = (7 : ℝ) ^ n / C₂ ^ n := by
    simp [Whatn, what7_zero, div_pow]
  have hChi0 : ∑ a ∈ A, Chin (0 : 𝔽₇ n) a = (A.card : ℂ) := by
    have h1 : ∀ a ∈ A, Chin (0 : 𝔽₇ n) a = 1 := fun a _ => by
      simp [Chin, chi7_zero_left]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hWhat0, hChi0, ← Complex.ofReal_natCast, Complex.normSq_ofReal] at hzero_le
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact pow_nonneg c2_pos.le n
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hpos
    have h7pos : (0 : ℝ) < (7 : ℝ) ^ n := by positivity
    have hc2pos : (0 : ℝ) < C₂ ^ n := pow_pos c2_pos n
    have hmul : (7 : ℝ) ^ n * ((A.card : ℝ) * (A.card : ℝ)) ≤
        (7 : ℝ) ^ n * (A.card : ℝ) * C₂ ^ n := by
      have := mul_le_mul_of_nonneg_right hzero_le hc2pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hc2pos.ne'] at this
      linarith
    nlinarith [mul_pos h7pos hApos]

theorem green_38.variants.best_upper :
    ∀ ε > 0, ∀ᶠ n in atTop, LargestAdmissibleCardinality n ≤ (C₂ + ε) ^ n := by
  intro ε hε
  refine Filter.Eventually.of_forall fun n => ?_
  have hmem : sSup (ValidCardinalities n) ∈ ValidCardinalities n :=
    Nat.sSup_mem ⟨0, green_38.test_zero_mem_validCardinalities⟩ green_38.test_bound_above
  obtain ⟨A, hA, hcard⟩ := hmem
  calc
    LargestAdmissibleCardinality n = (A.card : ℝ) := by
      unfold LargestAdmissibleCardinality
      rw [hcard]
    _ ≤ C₂ ^ n := card_le_c2_pow A hA
    _ ≤ (C₂ + ε) ^ n := pow_le_pow_left₀ c2_pos.le (by linarith) n

end OpenProofs.Green38
