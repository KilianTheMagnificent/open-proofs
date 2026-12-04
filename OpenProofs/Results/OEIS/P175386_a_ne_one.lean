import FormalConjectures.OEIS.«175386»

/-!
# `OeisA175386.a_ne_one`

Upstream: `OeisA175386.a_ne_one` (category research solved), `FormalConjectures/OEIS/175386.lean` line 75.
Proof idea: Using the binomial identity
`2 * n * C(2n - i - 1, i - 1) = i * (C(2n - i, i) + C(2n - i - 1, i - 1))` and the diagonal
Fibonacci sum `∑_{i=0}^m C(m - i, i) = F_{m+1}`, we obtain the exact Lucas identity
`2 * n * ∑_{i=1}^n C(2n - i - 1, i - 1) / i = L_{2n} - 1`.
If the sum is an integer (`a n = 1`), then `2 * n ∣ L_{2n} - 1`. Letting `p = n.minFac`:
- `p = 2`: `4 ∣ L_{2n} - 1` contradicts `L_{2k} % 4 ∈ {2, 3}`.
- `p = 3`: `2 ∣ L_{2n} - 1` contradicts `L_{6k} % 2 = 0`.
- `p = 5`: `5 ∣ L_{2n} - 1` contradicts `L_{2k} % 5 ∈ {2, 3}`.
- `p ≥ 7`: in `R_p = (ZMod p)[u] / (u^2 - 3u + 1)`, `u^k + u^{-k} = L_{2k}` and `(2u - 3)^2 = 5`,
  so Euler's criterion gives `u^m = 1` for some `m ∈ {p - 1, p + 1}`. Meanwhile `L_{2n} ≡ 1 [MOD p]`
  forces `u^{3n} = -1`. Since `p = n.minFac` is odd and `≥ 7`, `Nat.Coprime m n`, so `u^3 = ±1`.
  Yet `u^3 = 8u - 3` has `u`-coefficient `8 ≢ 0 [MOD p]`, contradiction.
-/

open OeisA175386

namespace OpenProofs.OeisA175386

private def o175386_Lpair : ℕ → ℕ × ℕ :=
  Nat.rec (2, 1) (fun _ p => (p.2, p.1 + p.2))

private def o175386_L (m : ℕ) : ℕ := (o175386_Lpair m).1

private lemma o175386_L_add_two (m : ℕ) :
    o175386_L (m + 2) = o175386_L (m + 1) + o175386_L m := by
  dsimp only [o175386_L, o175386_Lpair]
  omega

private lemma o175386_L_eq_fib (m : ℕ) :
    o175386_L (m + 1) = Nat.fib (m + 2) + Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hL := o175386_L_add_two (k + 1)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hf1 := Nat.fib_add_two (n := k + 2)
      have hf2 := Nat.fib_add_two (n := k)
      rw [show k + 2 + 1 = k + 1 + 2 by omega, hL, show k + 1 + 1 = k + 2 by omega,
        h1, h2, hf1, hf2, show k + 1 + 2 = k + 2 + 1 by omega]
      omega

private lemma o175386_L_ge_two (n : ℕ) (hn : 1 ≤ n) : 2 ≤ o175386_L (2 * n) := by
  rw [show 2 * n = (2 * n - 1) + 1 by omega, o175386_L_eq_fib]
  have h1 : 1 ≤ Nat.fib (2 * n - 1 + 2) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
  omega

private lemma o175386_L_even_rec (k : ℕ) :
    o175386_L (2 * (k + 2)) + o175386_L (2 * k) = 3 * o175386_L (2 * (k + 1)) := by
  have h1 := o175386_L_add_two (2 * k + 2)
  have h2 := o175386_L_add_two (2 * k + 1)
  have h3 := o175386_L_add_two (2 * k)
  rw [show 2 * (k + 2) = 2 * k + 2 + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  rw [show 2 * k + 1 + 2 = 2 * k + 2 + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h2
  omega

private lemma o175386_sum_choose_eq_fib (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m - i).choose i = Nat.fib (m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right]
      have hshift : ∑ j ∈ Finset.range (k + 2), (k + 2 - (j + 1)).choose (j + 1) =
          (∑ j ∈ Finset.range (k + 1), (k - j).choose j) +
          ∑ j ∈ Finset.range (k + 1), (k - j).choose (j + 1) := by
        rw [Finset.sum_range_succ, show k + 2 - (k + 1 + 1) = 0 by omega,
          Nat.choose_zero_succ, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := by simp only [Finset.mem_range] at hj; omega
        rw [show k + 2 - (j + 1) = (k - j) + 1 by omega, Nat.choose_succ_succ]
      have hsecond : (∑ j ∈ Finset.range (k + 1), (k - j).choose (j + 1)) + 1 =
          ∑ i ∈ Finset.range (k + 2), (k + 1 - i).choose i := by
        rw [Finset.sum_range_succ' (f := fun i => (k + 1 - i).choose i) (k + 1)]
        simp only [Nat.sub_zero, Nat.choose_zero_right]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 1 - (j + 1) = k - j by omega]
      rw [hshift, add_assoc, hsecond, ih k (by omega), ih (k + 1) (by omega),
        Nat.fib_add_two (n := k + 1)]

private lemma o175386_sum_eq_lucas (n : ℕ) (hn : 1 ≤ n) :
    (2 * n : ℚ) * (∑ i ∈ Finset.Icc 1 n,
      ((2 * n - (i + 1)).choose (i - 1) : ℚ) / (i : ℚ)) =
      ((o175386_L (2 * n) - 1 : ℕ) : ℚ) := by
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (2 * n : ℚ) * (((2 * n - (i + 1)).choose (i - 1) : ℚ) / (i : ℚ)) =
        (((2 * n - i).choose i + (2 * n - (i + 1)).choose (i - 1) : ℕ) : ℚ) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    rw [mul_div_assoc', div_eq_iff hi0]
    norm_cast
    have hbin : (2 * n - i) * (2 * n - (i + 1)).choose (i - 1) = i * (2 * n - i).choose i := by
      have h := Nat.add_one_mul_choose_eq (2 * n - (i + 1)) (i - 1)
      rw [show 2 * n - (i + 1) + 1 = 2 * n - i by omega,
        show i - 1 + 1 = i by omega] at h
      linarith
    have hadd : (2 * n - i) + i = 2 * n := by omega
    calc 2 * n * (2 * n - (i + 1)).choose (i - 1)
        = ((2 * n - i) + i) * (2 * n - (i + 1)).choose (i - 1) := by rw [hadd]
      _ = (2 * n - i) * (2 * n - (i + 1)).choose (i - 1) +
            i * (2 * n - (i + 1)).choose (i - 1) := add_mul ..
      _ = i * (2 * n - i).choose i + i * (2 * n - (i + 1)).choose (i - 1) := by rw [hbin]
      _ = ((2 * n - i).choose i + (2 * n - (i + 1)).choose (i - 1)) * i := by ring
  rw [Finset.sum_congr rfl hterm]
  norm_cast
  rw [Finset.sum_add_distrib]
  have hsum1 : ∑ i ∈ Finset.Icc 1 n, (2 * n - i).choose i = Nat.fib (2 * n + 1) - 1 := by
    have hfull := o175386_sum_choose_eq_fib (2 * n)
    have hsplit : ∑ i ∈ Finset.range (2 * n + 1), (2 * n - i).choose i =
        1 + ∑ i ∈ Finset.Icc 1 n, (2 * n - i).choose i := by
      rw [Finset.sum_range_succ' (f := fun i => (2 * n - i).choose i) (2 * n)]
      simp only [Nat.sub_zero, Nat.choose_zero_right]
      rw [add_comm]
      congr 1
      have hbij : ∑ j ∈ Finset.range (2 * n), (2 * n - (j + 1)).choose (j + 1) =
          ∑ i ∈ Finset.Icc 1 (2 * n), (2 * n - i).choose i := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
          exact ⟨i - 1, by omega, by omega⟩
        · intro j _; rfl
      rw [hbij]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
      intro i hi hinot
      simp only [Finset.mem_Icc] at hi hinot
      exact Nat.choose_eq_zero_of_lt (by omega)
    omega
  have hsum2 : ∑ i ∈ Finset.Icc 1 n, (2 * n - (i + 1)).choose (i - 1) = Nat.fib (2 * n - 1) := by
    have hfull := o175386_sum_choose_eq_fib (2 * n - 2)
    rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega] at hfull
    rw [← hfull]
    have hbij : ∑ i ∈ Finset.Icc 1 n, (2 * n - (i + 1)).choose (i - 1) =
        ∑ j ∈ Finset.range n, (2 * n - 2 - j).choose j := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
        exact ⟨j + 1, by omega, by omega⟩
      · intro i hi; simp only [Finset.mem_Icc] at hi
        rw [show 2 * n - (i + 1) = 2 * n - 2 - (i - 1) by omega]
    rw [hbij]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j hj hjnot
    simp only [Finset.mem_range] at hj hjnot
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hL_fib : o175386_L (2 * n) = Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1) := by
    have h := o175386_L_eq_fib (2 * n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h
    exact h
  have hfib1 : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
  rw [hsum1, hsum2, hL_fib]
  omega

private lemma o175386_L_mod4 (m : ℕ) :
    o175386_L (6 * m) % 4 = 2 ∧ o175386_L (6 * m + 1) % 4 = 1 ∧
    o175386_L (6 * m + 2) % 4 = 3 ∧ o175386_L (6 * m + 3) % 4 = 0 ∧
    o175386_L (6 * m + 4) % 4 = 3 ∧ o175386_L (6 * m + 5) % 4 = 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨_, _, _, _, h4, h5⟩ := ih
    have r6 : o175386_L (6 * m + 6) = o175386_L (6 * m + 5) + o175386_L (6 * m + 4) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (6 * m + 4)
    have r7 : o175386_L (6 * m + 7) = o175386_L (6 * m + 6) + o175386_L (6 * m + 5) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (6 * m + 5)
    have r8 : o175386_L (6 * m + 8) = o175386_L (6 * m + 7) + o175386_L (6 * m + 6) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (6 * m + 6)
    have r9 : o175386_L (6 * m + 9) = o175386_L (6 * m + 8) + o175386_L (6 * m + 7) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (6 * m + 7)
    have r10 : o175386_L (6 * m + 10) = o175386_L (6 * m + 9) + o175386_L (6 * m + 8) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (6 * m + 8)
    have r11 : o175386_L (6 * m + 11) = o175386_L (6 * m + 10) + o175386_L (6 * m + 9) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (6 * m + 9)
    have e6 : 6 * (m + 1) = 6 * m + 6 := by omega
    have e7 : 6 * (m + 1) + 1 = 6 * m + 7 := by omega
    have e8 : 6 * (m + 1) + 2 = 6 * m + 8 := by omega
    have e9 : 6 * (m + 1) + 3 = 6 * m + 9 := by omega
    have e10 : 6 * (m + 1) + 4 = 6 * m + 10 := by omega
    have e11 : 6 * (m + 1) + 5 = 6 * m + 11 := by omega
    rw [e11, e10, e9, e8, e7, e6]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma o175386_L_mod5 (m : ℕ) :
    o175386_L (4 * m) % 5 = 2 ∧ o175386_L (4 * m + 1) % 5 = 1 ∧
    o175386_L (4 * m + 2) % 5 = 3 ∧ o175386_L (4 * m + 3) % 5 = 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨_, _, h2, h3⟩ := ih
    have r4 : o175386_L (4 * m + 4) = o175386_L (4 * m + 3) + o175386_L (4 * m + 2) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (4 * m + 2)
    have r5 : o175386_L (4 * m + 5) = o175386_L (4 * m + 4) + o175386_L (4 * m + 3) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (4 * m + 3)
    have r6 : o175386_L (4 * m + 6) = o175386_L (4 * m + 5) + o175386_L (4 * m + 4) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (4 * m + 4)
    have r7 : o175386_L (4 * m + 7) = o175386_L (4 * m + 6) + o175386_L (4 * m + 5) := by
      simpa only [Nat.add_assoc] using o175386_L_add_two (4 * m + 5)
    have e4 : 4 * (m + 1) = 4 * m + 4 := by omega
    have e5 : 4 * (m + 1) + 1 = 4 * m + 5 := by omega
    have e6 : 4 * (m + 1) + 2 = 4 * m + 6 := by omega
    have e7 : 4 * (m + 1) + 3 = 4 * m + 7 := by omega
    rw [e7, e6, e5, e4]
    refine ⟨by omega, by omega, by omega, by omega⟩

@[ext]
private structure O175386R (p : ℕ) where
  re : ZMod p
  im : ZMod p

private instance (p : ℕ) : Zero (O175386R p) := ⟨⟨0, 0⟩⟩
private instance (p : ℕ) : One (O175386R p) := ⟨⟨1, 0⟩⟩
private instance (p : ℕ) : Add (O175386R p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance (p : ℕ) : Neg (O175386R p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance (p : ℕ) : Sub (O175386R p) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance (p : ℕ) : Mul (O175386R p) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + 3 * x.im * y.im⟩⟩

private lemma r_zero_re (p : ℕ) : (0 : O175386R p).re = 0 := rfl
private lemma r_zero_im (p : ℕ) : (0 : O175386R p).im = 0 := rfl
private lemma r_one_re (p : ℕ) : (1 : O175386R p).re = 1 := rfl
private lemma r_one_im (p : ℕ) : (1 : O175386R p).im = 0 := rfl
private lemma r_add_re {p : ℕ} (x y : O175386R p) : (x + y).re = x.re + y.re := rfl
private lemma r_add_im {p : ℕ} (x y : O175386R p) : (x + y).im = x.im + y.im := rfl
private lemma r_neg_re {p : ℕ} (x : O175386R p) : (-x).re = -x.re := rfl
private lemma r_neg_im {p : ℕ} (x : O175386R p) : (-x).im = -x.im := rfl
private lemma r_sub_re {p : ℕ} (x y : O175386R p) : (x - y).re = x.re - y.re := rfl
private lemma r_sub_im {p : ℕ} (x y : O175386R p) : (x - y).im = x.im - y.im := rfl
private lemma r_mul_re {p : ℕ} (x y : O175386R p) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma r_mul_im {p : ℕ} (x y : O175386R p) :
    (x * y).im = x.re * y.im + x.im * y.re + 3 * x.im * y.im := rfl

private instance (p : ℕ) : CommRing (O175386R p) where
  add_assoc a b c := by ext <;> simp only [r_add_re, r_add_im] <;> ring
  zero_add a := by ext <;> simp only [r_add_re, r_add_im, r_zero_re, r_zero_im] <;> ring
  add_zero a := by ext <;> simp only [r_add_re, r_add_im, r_zero_re, r_zero_im] <;> ring
  add_comm a b := by ext <;> simp only [r_add_re, r_add_im] <;> ring
  neg_add_cancel a := by
    ext <;> simp only [r_add_re, r_add_im, r_neg_re, r_neg_im, r_zero_re, r_zero_im] <;> ring
  sub_eq_add_neg a b := by
    ext <;> simp only [r_sub_re, r_sub_im, r_add_re, r_add_im, r_neg_re, r_neg_im] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp only [r_mul_re, r_mul_im] <;> ring
  one_mul a := by ext <;> simp only [r_mul_re, r_mul_im, r_one_re, r_one_im] <;> ring
  mul_one a := by ext <;> simp only [r_mul_re, r_mul_im, r_one_re, r_one_im] <;> ring
  left_distrib a b c := by ext <;> simp only [r_mul_re, r_mul_im, r_add_re, r_add_im] <;> ring
  right_distrib a b c := by ext <;> simp only [r_mul_re, r_mul_im, r_add_re, r_add_im] <;> ring
  zero_mul a := by ext <;> simp only [r_mul_re, r_mul_im, r_zero_re, r_zero_im] <;> ring
  mul_zero a := by ext <;> simp only [r_mul_re, r_mul_im, r_zero_re, r_zero_im] <;> ring
  mul_comm a b := by ext <;> simp only [r_mul_re, r_mul_im] <;> ring

private def o175386_emb (p : ℕ) (c : ZMod p) : O175386R p := ⟨c, 0⟩

private lemma o175386_natCast (p k : ℕ) : (k : O175386R p) = ⟨(k : ZMod p), 0⟩ := by
  induction k with
  | zero => ext <;> simp only [Nat.cast_zero, r_zero_re, r_zero_im]
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    ext <;> simp only [r_add_re, r_add_im, r_one_re, r_one_im, add_zero]

private lemma o175386_emb_pow (p : ℕ) (c : ZMod p) (k : ℕ) :
    (o175386_emb p c) ^ k = o175386_emb p (c ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext <;> simp only [o175386_emb, r_mul_re, r_mul_im] <;> ring

private lemma o175386_u_pow_add_v_pow (p : ℕ) :
    ∀ k : ℕ, (⟨0, 1⟩ : O175386R p) ^ k + (⟨3, -1⟩ : O175386R p) ^ k =
      ⟨(o175386_L (2 * k) : ZMod p), 0⟩ := by
  let u : O175386R p := ⟨0, 1⟩
  let v : O175386R p := ⟨3, -1⟩
  have huv : u * v = 1 := by
    ext <;> simp only [u, v, r_mul_re, r_mul_im, r_one_re, r_one_im] <;> ring
  have hadd : u + v = ⟨3, 0⟩ := by
    ext <;> simp only [u, v, r_add_re, r_add_im] <;> ring
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [pow_zero, pow_zero]
      ext <;> simp only [r_add_re, r_add_im, r_one_re, r_one_im]
      · change (1 : ZMod p) + 1 = ((2 : ℕ) : ZMod p); norm_num
      · ring
    | 1 =>
      rw [pow_one, pow_one, hadd]
      ext
      · change (3 : ZMod p) = ((3 : ℕ) : ZMod p); norm_num
      · rfl
    | j + 2 =>
      have hrec : u ^ (j + 2) + v ^ (j + 2) =
          (u + v) * (u ^ (j + 1) + v ^ (j + 1)) - u * v * (u ^ j + v ^ j) := by
        ring
      change u ^ (j + 2) + v ^ (j + 2) = _
      rw [hrec, hadd, huv, one_mul, ih (j + 1) (by omega), ih j (by omega)]
      have hL := o175386_L_even_rec j
      have hLz : (o175386_L (2 * (j + 2)) : ZMod p) + (o175386_L (2 * j) : ZMod p) =
          3 * (o175386_L (2 * (j + 1)) : ZMod p) := by
        have := congrArg (fun x : ℕ => (x : ZMod p)) hL
        simpa using this
      ext
      · simp only [r_sub_re, r_mul_re]
        linear_combination -hLz
      · simp only [r_sub_im, r_mul_im]
        ring

private lemma o175386_u_pow_p_minus_or_plus (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (⟨0, 1⟩ : O175386R p) ^ (p - 1) = 1 ∨ (⟨0, 1⟩ : O175386R p) ^ (p + 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let u : O175386R p := ⟨0, 1⟩
  let v : O175386R p := ⟨3, -1⟩
  have huv : u * v = 1 := by
    ext <;> simp only [u, v, r_mul_re, r_mul_im, r_one_re, r_one_im] <;> ring
  let w : O175386R p := ⟨-3, 2⟩
  have hw_eq : w = o175386_emb p 2 * u + o175386_emb p (-3) := by
    ext <;> simp only [w, u, o175386_emb, r_add_re, r_add_im, r_mul_re, r_mul_im] <;> ring
  have hw2 : w ^ 2 = o175386_emb p 5 := by
    rw [sq]
    ext <;> simp only [w, o175386_emb, r_mul_re, r_mul_im] <;> norm_num
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd <;> omega
  set h := (p - 1) / 2
  have hph : p = 2 * h + 1 := by omega
  have hwp1 : w ^ p = w * o175386_emb p ((5 : ZMod p) ^ h) := by
    calc w ^ p = w ^ (2 * h + 1) := congrArg (fun k => w ^ k) hph
      _ = w * (w ^ 2) ^ h := by rw [pow_succ', pow_mul]
      _ = w * o175386_emb p ((5 : ZMod p) ^ h) := by rw [hw2, o175386_emb_pow]
  have hwp2 : w ^ p = o175386_emb p 2 * u ^ p + o175386_emb p (-3) := by
    rw [hw_eq, add_pow]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one]
    have hsum0 : ∑ k ∈ Finset.range p,
        (o175386_emb p 2 * u) ^ k * (o175386_emb p (-3)) ^ (p - k) *
          (p.choose k : O175386R p) = (o175386_emb p (-3)) ^ p := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hne
        simp only [Finset.mem_range] at hk
        have hdvd : p ∣ p.choose k := hp.dvd_choose_self hne hk
        have hz : ((p.choose k : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        rw [o175386_natCast, hz]
        change _ * (0 : O175386R p) = 0
        rw [mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0
    rw [hsum0, mul_pow, o175386_emb_pow, o175386_emb_pow, ZMod.pow_card, ZMod.pow_card, add_comm]
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hdvd; omega
  have h5_sq : ((5 : ZMod p) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, show h * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5_ne
  have h5_pm : (5 : ZMod p) ^ h = 1 ∨ (5 : ZMod p) ^ h = -1 := sq_eq_one_iff.mp h5_sq
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hdvd; omega
  have hcancel2 : ∀ x y : O175386R p, o175386_emb p 2 * x = o175386_emb p 2 * y → x = y := by
    intro x y hxy
    have hre : (2 : ZMod p) * x.re = 2 * y.re := by
      have := congrArg O175386R.re hxy
      simpa only [o175386_emb, r_mul_re, zero_mul, sub_zero] using this
    have him : (2 : ZMod p) * x.im = 2 * y.im := by
      have := congrArg O175386R.im hxy
      simpa only [o175386_emb, r_mul_im, zero_mul, mul_zero, add_zero] using this
    ext
    · exact mul_left_cancel₀ h2_ne hre
    · exact mul_left_cancel₀ h2_ne him
  rcases h5_pm with hpos | hneg
  · left
    have hwp_eq : o175386_emb p 2 * u ^ p + o175386_emb p (-3) =
        o175386_emb p 2 * u + o175386_emb p (-3) := by
      rw [← hwp2, hwp1, hpos]
      change w * 1 = _
      rw [mul_one, hw_eq]
    have hup : u ^ p = u := hcancel2 (u ^ p) u (add_right_cancel hwp_eq)
    have hmul : u ^ p * v = 1 := by rw [hup, huv]
    have hp_split : u ^ p = u ^ (p - 1) * u := by
      have : p = (p - 1) + 1 := by omega
      calc u ^ p = u ^ ((p - 1) + 1) := congrArg (fun k => u ^ k) this
        _ = u ^ (p - 1) * u := pow_succ u (p - 1)
    change u ^ (p - 1) = 1
    rw [hp_split, mul_assoc, huv, mul_one] at hmul
    exact hmul
  · right
    have hwp_eq : o175386_emb p 2 * u ^ p + o175386_emb p (-3) =
        o175386_emb p 2 * v + o175386_emb p (-3) := by
      rw [← hwp2, hwp1, hneg]
      ext <;> simp only [w, v, o175386_emb, r_add_re, r_add_im, r_mul_re, r_mul_im] <;> ring
    have hup : u ^ p = v := hcancel2 (u ^ p) v (add_right_cancel hwp_eq)
    change u ^ (p + 1) = 1
    rw [pow_succ', hup, huv]

theorem a_ne_one (n : ℕ) (hn : 1 < n) : a n ≠ 1 := by
  intro ha1
  let S : ℚ := ∑ i ∈ Finset.Icc 1 n,
    ((2 * n - (i + 1)).choose (i - 1) : ℚ) / (i : ℚ)
  have hSden : S.den = 1 := ha1
  have hSint : S = (S.num : ℚ) := by
    rw [← Rat.num_div_den S, hSden]; simp
  have hL := o175386_sum_eq_lucas n (by omega)
  change (2 * n : ℚ) * S = ((o175386_L (2 * n) - 1 : ℕ) : ℚ) at hL
  rw [hSint] at hL
  have hLint : (2 * n : ℤ) * S.num = ((o175386_L (2 * n) - 1 : ℕ) : ℤ) := by
    exact_mod_cast hL
  have hSn_nonneg : 0 ≤ S.num := by
    have h2n : (0 : ℤ) < 2 * n := by omega
    nlinarith
  have hdvd : 2 * n ∣ o175386_L (2 * n) - 1 := by
    refine ⟨S.num.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hSn_nonneg]
    exact hLint.symm
  have hL2 : 2 ≤ o175386_L (2 * n) := o175386_L_ge_two n (by omega)
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  by_cases hp2 : p = 2
  · have h4n : 4 ∣ 2 * n := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num]
      exact mul_dvd_mul_left 2 (hp2 ▸ hpn)
    have h4 : 4 ∣ o175386_L (2 * n) - 1 := dvd_trans h4n hdvd
    obtain ⟨hm0, _, hm2, _, hm4, _⟩ := o175386_L_mod4 (2 * n / 6)
    have hdiv := Nat.div_add_mod (2 * n) 6
    have hrem : (2 * n) % 6 = 0 ∨ (2 * n) % 6 = 2 ∨ (2 * n) % 6 = 4 := by omega
    have hLmod : o175386_L (2 * n) % 4 = 2 ∨ o175386_L (2 * n) % 4 = 3 := by
      rcases hrem with hr | hr | hr
      · left; rw [← hdiv, hr, add_zero]; exact hm0
      · right; rw [← hdiv, hr]; exact hm2
      · right; rw [← hdiv, hr]; exact hm4
    omega
  · by_cases hp3 : p = 3
    · obtain ⟨k, hk⟩ := hpn
      rw [hp3] at hk
      have h2n : 2 * n = 6 * k := by omega
      obtain ⟨hm0, _, _, _, _, _⟩ := o175386_L_mod4 k
      have hL4 : o175386_L (2 * n) % 4 = 2 := by rw [h2n]; exact hm0
      have h2dvd : 2 ∣ o175386_L (2 * n) - 1 := dvd_trans (dvd_mul_right 2 n) hdvd
      omega
    · by_cases hp5 : p = 5
      · have h5 : 5 ∣ o175386_L (2 * n) - 1 :=
          dvd_trans (dvd_trans (by rw [← hp5]; exact hpn) (dvd_mul_left n 2)) hdvd
        obtain ⟨hm0, _, hm2, _⟩ := o175386_L_mod5 (2 * n / 4)
        have hdiv := Nat.div_add_mod (2 * n) 4
        have hrem : (2 * n) % 4 = 0 ∨ (2 * n) % 4 = 2 := by omega
        have hLmod : o175386_L (2 * n) % 5 = 2 ∨ o175386_L (2 * n) % 5 = 3 := by
          rcases hrem with hr | hr
          · left; rw [← hdiv, hr, add_zero]; exact hm0
          · right; rw [← hdiv, hr]; exact hm2
        omega
      · have hp7 : 7 ≤ p := by
          have := hp.two_le
          by_contra hlt
          interval_cases p
          · exact hp2 rfl
          · exact hp3 rfl
          · exact absurd hp (by decide)
          · exact hp5 rfl
          · exact absurd hp (by decide)
        have : Fact p.Prime := ⟨hp⟩
        have hpdvd : p ∣ o175386_L (2 * n) - 1 :=
          dvd_trans (dvd_trans hpn (dvd_mul_left n 2)) hdvd
        have hL1 : (o175386_L (2 * n) : ZMod p) = 1 := by
          have hz : ((o175386_L (2 * n) - 1 : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd
          have hsub : (o175386_L (2 * n) - 1 : ℕ) + 1 = o175386_L (2 * n) := by omega
          have := congrArg (fun x : ℕ => (x : ZMod p)) hsub
          push_cast at this
          rw [hz, zero_add] at this
          exact this.symm
        let u : O175386R p := ⟨0, 1⟩
        let v : O175386R p := ⟨3, -1⟩
        have huv : u * v = 1 := by
          ext <;> simp only [u, v, r_mul_re, r_mul_im, r_one_re, r_one_im] <;> ring
        have hun_add : u ^ n + v ^ n = 1 := by
          have h := o175386_u_pow_add_v_pow p n
          change u ^ n + v ^ n = ⟨(o175386_L (2 * n) : ZMod p), 0⟩ at h
          rw [h, hL1]; rfl
        have hu3n : u ^ (3 * n) = -1 := by
          have huvn : u ^ n * v ^ n = 1 := by rw [← mul_pow, huv, one_pow]
          have h1 : (u ^ n) ^ 2 + 1 = u ^ n := by
            have := congrArg (fun x => u ^ n * x) hun_add
            rw [mul_add, mul_one, huvn] at this
            simpa only [sq] using this
          have h2 : (u ^ n) ^ 3 = -1 := by
            have := congrArg (fun x => (u ^ n + 1) * x) h1
            linear_combination this
          rw [mul_comm, pow_mul]
          exact h2
        have hm_exists : ∃ m : ℕ, (m = p - 1 ∨ m = p + 1) ∧ u ^ m = 1 := by
          rcases o175386_u_pow_p_minus_or_plus p hp hp7 with h1 | h2
          · exact ⟨p - 1, Or.inl rfl, h1⟩
          · exact ⟨p + 1, Or.inr rfl, h2⟩
        obtain ⟨m, hm_cases, hum⟩ := hm_exists
        have hm2 : 2 ≤ m := by rcases hm_cases with rfl | rfl <;> omega
        have hcop : Nat.Coprime n m := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne
          set q := (Nat.gcd n m).minFac
          have hq : q.Prime := Nat.minFac_prime hne
          have hqn : q ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left n m)
          have hqm : q ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right n m)
          have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
          rcases hm_cases with rfl | rfl
          · have hle := Nat.le_of_dvd (by omega) hqm
            omega
          · have hp_odd : p % 2 = 1 := by
              rcases hp.eq_two_or_odd with h2 | hodd <;> omega
            have hhalf : p + 1 = 2 * ((p + 1) / 2) := by omega
            rw [hhalf] at hqm
            rcases hq.dvd_mul.mp hqm with hq2 | hqh
            · have := Nat.le_of_dvd (by norm_num) hq2; omega
            · have := Nat.le_of_dvd (by omega) hqh; omega
        have : NeZero m := ⟨by omega⟩
        let x : ℕ := ((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod m)ˣ).val.val
        have hnx_mod : (n * x) % m = 1 := by
          have hz : ((n * x : ℕ) : ZMod m) = 1 := by
            push_cast
            have hx_cast : (x : ZMod m) = ((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod m)ˣ).val :=
              ZMod.natCast_zmod_val _
            rw [hx_cast]
            have hv := Units.mul_inv (ZMod.unitOfCoprime n hcop)
            rw [ZMod.coe_unitOfCoprime] at hv
            exact hv
          have hmod := (ZMod.natCast_eq_natCast_iff' (n * x) 1 m).mp (by simp [hz])
          rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod
          exact hmod
        have hnx_eq : n * x = m * (n * x / m) + 1 := by
          have := Nat.div_add_mod (n * x) m
          omega
        have hu3_eq : u ^ 3 = (-1 : O175386R p) ^ x := by
          have h1 : u ^ (3 * (n * x)) = (-1 : O175386R p) ^ x := by
            rw [← mul_assoc, pow_mul, hu3n]
          have h2 : u ^ (3 * (n * x)) = u ^ 3 := by
            rw [hnx_eq, mul_add, mul_one, pow_add,
              show 3 * (m * (n * x / m)) = m * (3 * (n * x / m)) by ring,
              pow_mul, hum, one_pow, one_mul]
          rw [← h2, h1]
        have hu3_val : u ^ 3 = ⟨-3, 8⟩ := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]
          ext <;> simp only [u, r_mul_re, r_mul_im] <;> ring
        have hneg1_im : ((-1 : O175386R p) ^ x).im = 0 := by
          have hneg : (-1 : O175386R p) = o175386_emb p (-1) := by
            ext <;> simp only [o175386_emb, r_neg_re, r_neg_im, r_one_re, r_one_im, neg_zero]
          rw [hneg, o175386_emb_pow]
          rfl
        have h8 : (8 : ZMod p) = 0 := by
          have h := congrArg O175386R.im (hu3_val.symm.trans hu3_eq)
          rw [hneg1_im] at h
          exact h
        have hp8 : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h8)
        have hle8 : p ≤ 8 := Nat.le_of_dvd (by norm_num) hp8
        interval_cases p
        · exact absurd hp8 (by decide)
        · exact absurd hp (by decide)

end OpenProofs.OeisA175386
