import FormalConjectures.OEIS.«141057»

/-!
# `OeisA141057.conjecture1`

Upstream: `OeisA141057.conjecture1` (category research solved), `FormalConjectures/OEIS/141057.lean` line 64.
Proof idea: Rewrite `a n` as the sum of cubes of trinomial coefficients `(n.choose m * m.choose j)^3`
over `0 ≤ j ≤ m ≤ n`, and work in `ℚ_[p]`. For `N = n * p^k = p * N'` with `N' = n * p^(k-1)`,
every term with `¬ (p ∣ m ∧ p ∣ j)` has `p`-adic norm at most `‖N‖^3 ≤ p^(-3k)` via the absorption
and trinomial identities. For the remaining terms `(m, j) = (p*m', p*j')`, pairing `r` with `p - r`
in `P(u) = ∏_{r=1}^{p-1} (p*u - r)` writes `P(u) / (p-1)! = ∏_{r=1}^{(p-1)/2} (1 + p^2*u*(u-1)/(r*(p-r)))`.
Applying a truncated `p`-adic logarithm `logTrunc M` (whose homomorphism modulo `p^M` follows from
bounding coefficients of `(1 + a*T)(1 + b*T) q'(T)`), Wolstenholme's congruence `∑ r^(-2) ≡ 0 (mod p)`
for `p ≥ 5`, and odd-polynomial divisibility `B*C*(B+C) ∣ (2j+1)! (S_j(B+C) - S_j(B) - S_j(C))`,
we obtain Jacobsthal's bound `‖C(pA, pB) - C(A, B)‖ ≤ p^(-3) * ‖C(A, B)‖ * ‖A‖ * ‖B‖ * ‖A-B‖`.
Lifting to cubes yields `‖C(pA, pB)^3 - C(A, B)^3‖ ≤ p^(-3) * ‖A‖^3` and hence the term-by-term
trinomial supercongruence `‖T(pN'; pm', pj')^3 - T(N'; m', j')^3‖ ≤ p^(-3) * ‖N'‖^3 ≤ p^(-3k)`.
-/

open OeisA141057 Finset Polynomial

namespace OpenProofs.OeisA141057

/- ### Section 1: Basic `p`-adic norm and valuation helpers -/

private lemma a141057_norm_add_le {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} {B : ℝ}
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x + y‖ ≤ B :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

private lemma a141057_norm_sub_le {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} {B : ℝ}
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact a141057_norm_add_le hx (by rwa [norm_neg])

private lemma a141057_norm_natCast_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (p := p) (n : ℤ)

private lemma a141057_norm_natCast_eq_zpow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast]

private lemma a141057_norm_natCast_eq_one_of_pos_lt (p : ℕ) [hp : Fact p.Prime]
    {n : ℕ} (h0 : 0 < n) (hlt : n < p) : ‖(n : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt h0 hlt))

private lemma a141057_norm_int_le_of_dvd (p : ℕ) [Fact p.Prime] {a b : ℤ} (h : a ∣ b) :
    ‖(b : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ := by
  rcases h with ⟨k, rfl⟩
  rw [Int.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one k)

private lemma a141057_four_mul_add_one_le_five_pow : ∀ e : ℕ, 4 * e + 1 ≤ 5 ^ e
  | 0 => by decide
  | e + 1 => by
    have ih := a141057_four_mul_add_one_le_five_pow e
    have : 5 ^ (e + 1) = 5 * 5 ^ e := by ring
    omega

private lemma a141057_four_mul_padicValNat_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {j : ℕ} (hj : 1 ≤ j) : 4 * padicValNat p j + 1 ≤ j := by
  have h1 : 4 * padicValNat p j + 1 ≤ 5 ^ padicValNat p j :=
    a141057_four_mul_add_one_le_five_pow _
  have h2 : 5 ^ padicValNat p j ≤ p ^ padicValNat p j := Nat.pow_le_pow_left hp5 _
  have h3 : p ^ padicValNat p j ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  omega

private lemma a141057_padicValNat_lt_sub_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {j : ℕ} (hj : 2 ≤ j) : padicValNat p j < j - 1 := by
  have h := a141057_four_mul_padicValNat_le p hp5 (by omega : 1 ≤ j)
  omega

private lemma a141057_two_mul_ge_three_add_vals (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {j : ℕ} (hj : 2 ≤ j) :
    3 + padicValNat p j + padicValNat p (2 * j + 1).factorial ≤ 2 * j := by
  have h1 := a141057_four_mul_padicValNat_le p hp5 (by omega : 1 ≤ j)
  have h2 : (p - 1) * padicValNat p (2 * j + 1).factorial < 2 * j + 1 :=
    sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) (n := 2 * j + 1) (by omega)
  have h3 : 4 * padicValNat p (2 * j + 1).factorial ≤
      (p - 1) * padicValNat p (2 * j + 1).factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private lemma a141057_zpow_p_le (p : ℕ) [hp : Fact p.Prime] {a b : ℤ} (h : a ≤ b) :
    (p : ℝ) ^ a ≤ (p : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) h

private lemma a141057_zpow_p_lt (p : ℕ) [hp : Fact p.Prime] {a b : ℤ} (h : a < b) :
    (p : ℝ) ^ a < (p : ℝ) ^ b :=
  zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt) h

/- ### Section 2: Truncated `p`-adic logarithm -/

private noncomputable def a141057_logPoly (p : ℕ) [Fact p.Prime] (M : ℕ) : Polynomial ℚ_[p] :=
  ∑ j ∈ Finset.Icc 1 M, Polynomial.C ((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * Polynomial.X ^ j

private noncomputable def a141057_logTrunc (p : ℕ) [Fact p.Prime] (M : ℕ) (x : ℚ_[p]) : ℚ_[p] :=
  (a141057_logPoly p M).eval x

private lemma a141057_logTrunc_eq_sum (p : ℕ) [Fact p.Prime] (M : ℕ) (x : ℚ_[p]) :
    a141057_logTrunc p M x =
      ∑ j ∈ Finset.Icc 1 M, ((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * x ^ j := by
  simp [a141057_logTrunc, a141057_logPoly, Polynomial.eval_finsetSum]

private lemma a141057_logPoly_eval_zero (p : ℕ) [Fact p.Prime] (M : ℕ) :
    (a141057_logPoly p M).eval 0 = 0 := by
  rw [← a141057_logTrunc, a141057_logTrunc_eq_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [zero_pow (by omega), mul_zero]

private lemma a141057_logPoly_natDegree_le (p : ℕ) [Fact p.Prime] (M : ℕ) :
    (a141057_logPoly p M).natDegree ≤ M := by
  unfold a141057_logPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  calc (Polynomial.C ((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * Polynomial.X ^ j).natDegree
      ≤ (Polynomial.C ((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p]))).natDegree +
          (Polynomial.X ^ j : Polynomial ℚ_[p]).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + j := by simp
    _ ≤ M := by omega

private lemma a141057_logPoly_succ (p : ℕ) [Fact p.Prime] (M : ℕ) :
    a141057_logPoly p (M + 1) =
      a141057_logPoly p M +
        Polynomial.C ((-1 : ℚ_[p]) ^ M / ((M + 1 : ℕ) : ℚ_[p])) * Polynomial.X ^ (M + 1) := by
  unfold a141057_logPoly
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp [add_comm]

private lemma a141057_logPoly_derivative (p : ℕ) [Fact p.Prime] (M : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (a141057_logPoly p M) =
      1 - (-Polynomial.X) ^ M := by
  induction M with
  | zero =>
    simp [a141057_logPoly]
  | succ M ih =>
    rw [a141057_logPoly_succ, map_add, mul_add, ih]
    have hM1 : ((M + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hder : Polynomial.derivative
        (Polynomial.C ((-1 : ℚ_[p]) ^ M / ((M + 1 : ℕ) : ℚ_[p])) * Polynomial.X ^ (M + 1)) =
        (-Polynomial.X) ^ M := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul,
        div_mul_cancel₀ _ hM1, Nat.add_sub_cancel]
      rw [show (-Polynomial.X : Polynomial ℚ_[p]) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow]
    rw [hder]
    ring

private def a141057_polyNormLe (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ_[p]) (B : ℝ) : Prop :=
  ∀ k : ℕ, ‖f.coeff k‖ ≤ B

private lemma a141057_polyNormLe_mono {p : ℕ} [Fact p.Prime] {f : Polynomial ℚ_[p]} {B₁ B₂ : ℝ}
    (hf : a141057_polyNormLe p f B₁) (h : B₁ ≤ B₂) : a141057_polyNormLe p f B₂ :=
  fun k => (hf k).trans h

private lemma a141057_polyNormLe_add {p : ℕ} [Fact p.Prime] {f g : Polynomial ℚ_[p]} {B : ℝ}
    (hf : a141057_polyNormLe p f B) (hg : a141057_polyNormLe p g B) :
    a141057_polyNormLe p (f + g) B := by
  intro k
  rw [Polynomial.coeff_add]
  exact a141057_norm_add_le (hf k) (hg k)

private lemma a141057_polyNormLe_neg {p : ℕ} [Fact p.Prime] {f : Polynomial ℚ_[p]} {B : ℝ}
    (hf : a141057_polyNormLe p f B) : a141057_polyNormLe p (-f) B := by
  intro k
  rw [Polynomial.coeff_neg, norm_neg]
  exact hf k

private lemma a141057_polyNormLe_mul {p : ℕ} [Fact p.Prime] {f g : Polynomial ℚ_[p]} {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf : a141057_polyNormLe p f B₁) (hg : a141057_polyNormLe p g B₂) :
    a141057_polyNormLe p (f * g) (B₁ * B₂) := by
  intro k
  rw [Polynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB₁ hB₂) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _) hB₁

private lemma a141057_polyNormLe_one {p : ℕ} [Fact p.Prime] :
    a141057_polyNormLe p (1 : Polynomial ℚ_[p]) 1 := by
  intro k
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

private lemma a141057_polyNormLe_pow {p : ℕ} [Fact p.Prime] {f : Polynomial ℚ_[p]} {B : ℝ}
    (hB : 0 ≤ B) (hf : a141057_polyNormLe p f B) :
    ∀ n : ℕ, a141057_polyNormLe p (f ^ n) (B ^ n)
  | 0 => by simpa using a141057_polyNormLe_one (p := p)
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact a141057_polyNormLe_mul (pow_nonneg hB n) hB (a141057_polyNormLe_pow hB hf n) hf

private lemma a141057_polyNormLe_C {p : ℕ} [Fact p.Prime] {c : ℚ_[p]} {B : ℝ}
    (hB : 0 ≤ B) (hc : ‖c‖ ≤ B) : a141057_polyNormLe p (Polynomial.C c) B := by
  intro k
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simp [hB]

private lemma a141057_polyNormLe_X {p : ℕ} [Fact p.Prime] :
    a141057_polyNormLe p (Polynomial.X : Polynomial ℚ_[p]) 1 := by
  intro k
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

private lemma a141057_polyNormLe_eval_one {p : ℕ} [Fact p.Prime] {f : Polynomial ℚ_[p]} {B : ℝ}
    (hB : 0 ≤ B) (hf : a141057_polyNormLe p f B) : ‖f.eval 1‖ ≤ B := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB ?_
  intro k _
  simpa using hf k

private lemma a141057_logTrunc_add_mul (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {M : ℕ} (hM : 1 ≤ M) {a b : ℚ_[p]}
    (ha : ‖a‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (hb : ‖b‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ‖a141057_logTrunc p M (a + b + a * b) - a141057_logTrunc p M a - a141057_logTrunc p M b‖ ≤
      (p : ℝ) ^ (-(M : ℤ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hpm2_le1 : (p : ℝ) ^ (-2 : ℤ) ≤ 1 := by
    simpa using a141057_zpow_p_le p (show (-2 : ℤ) ≤ 0 by omega)
  have hpm2_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ (-2 : ℤ) := by positivity
  let u : Polynomial ℚ_[p] :=
    Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) * Polynomial.X ^ 2
  let wa : Polynomial ℚ_[p] := Polynomial.C a * Polynomial.X
  let wb : Polynomial ℚ_[p] := Polynomial.C b * Polynomial.X
  let q : Polynomial ℚ_[p] :=
    (a141057_logPoly p M).comp u - (a141057_logPoly p M).comp wa - (a141057_logPoly p M).comp wb
  have hq1 : q.eval 1 =
      a141057_logTrunc p M (a + b + a * b) - a141057_logTrunc p M a - a141057_logTrunc p M b := by
    simp [q, u, wa, wb, a141057_logTrunc, Polynomial.eval_comp]
  have hq0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [q, u, wa, wb, Polynomial.eval_comp, a141057_logPoly_eval_zero]
  have h1u : (1 + wa) * (1 + wb) = 1 + u := by
    simp only [u, wa, wb, map_add, map_mul]
    ring
  have hdu : Polynomial.derivative u =
      Polynomial.C (a + b) + Polynomial.C (2 * (a * b)) * Polynomial.X := by
    simp only [u, Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, mul_one, map_mul, map_ofNat]
    ring
  have hdwa : Polynomial.derivative wa = Polynomial.C a := by simp [wa]
  have hdwb : Polynomial.derivative wb = Polynomial.C b := by simp [wb]
  have hlogD := a141057_logPoly_derivative p M
  have hcompD : ∀ w : Polynomial ℚ_[p],
      (1 + w) * (Polynomial.derivative (a141057_logPoly p M)).comp w = 1 - (-w) ^ M := by
    intro w
    have := congrArg (fun f : Polynomial ℚ_[p] => f.comp w) hlogD
    simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.neg_comp] using this
  have hderiv_id : (1 + wa) * (1 + wb) * Polynomial.derivative q =
      -((-u) ^ M * Polynomial.derivative u) +
        (-wa) ^ M * (Polynomial.C a * (1 + wb)) +
        (-wb) ^ M * (Polynomial.C b * (1 + wa)) := by
    have hdq : Polynomial.derivative q =
        Polynomial.derivative u * (Polynomial.derivative (a141057_logPoly p M)).comp u -
          Polynomial.C a * (Polynomial.derivative (a141057_logPoly p M)).comp wa -
          Polynomial.C b * (Polynomial.derivative (a141057_logPoly p M)).comp wb := by
      simp only [q, map_sub, Polynomial.derivative_comp, hdwa, hdwb]
    rw [hdq, mul_sub, mul_sub]
    have ht1 : (1 + wa) * (1 + wb) *
        (Polynomial.derivative u * (Polynomial.derivative (a141057_logPoly p M)).comp u) =
        (1 - (-u) ^ M) * Polynomial.derivative u := by
      calc (1 + wa) * (1 + wb) *
            (Polynomial.derivative u * (Polynomial.derivative (a141057_logPoly p M)).comp u)
          = ((1 + u) * (Polynomial.derivative (a141057_logPoly p M)).comp u) *
              Polynomial.derivative u := by rw [h1u]; ring
        _ = (1 - (-u) ^ M) * Polynomial.derivative u := by rw [hcompD u]
    have ht2 : (1 + wa) * (1 + wb) *
        (Polynomial.C a * (Polynomial.derivative (a141057_logPoly p M)).comp wa) =
        (1 - (-wa) ^ M) * (Polynomial.C a * (1 + wb)) := by
      calc (1 + wa) * (1 + wb) *
            (Polynomial.C a * (Polynomial.derivative (a141057_logPoly p M)).comp wa)
          = ((1 + wa) * (Polynomial.derivative (a141057_logPoly p M)).comp wa) *
              (Polynomial.C a * (1 + wb)) := by ring
        _ = (1 - (-wa) ^ M) * (Polynomial.C a * (1 + wb)) := by rw [hcompD wa]
    have ht3 : (1 + wa) * (1 + wb) *
        (Polynomial.C b * (Polynomial.derivative (a141057_logPoly p M)).comp wb) =
        (1 - (-wb) ^ M) * (Polynomial.C b * (1 + wa)) := by
      calc (1 + wa) * (1 + wb) *
            (Polynomial.C b * (Polynomial.derivative (a141057_logPoly p M)).comp wb)
          = ((1 + wb) * (Polynomial.derivative (a141057_logPoly p M)).comp wb) *
              (Polynomial.C b * (1 + wa)) := by ring
        _ = (1 - (-wb) ^ M) * (Polynomial.C b * (1 + wa)) := by rw [hcompD wb]
    rw [ht1, ht2, ht3]
    have hlin : Polynomial.derivative u - Polynomial.C a * (1 + wb) - Polynomial.C b * (1 + wa) = 0 := by
      rw [hdu]
      simp only [wa, wb, map_add, map_mul, map_ofNat]
      ring
    linear_combination hlin
  -- Bound coefficients of RHS by p^(-2*(M+1))
  have hab_add : ‖a + b‖ ≤ (p : ℝ) ^ (-2 : ℤ) := a141057_norm_add_le ha hb
  have hab_mul : ‖a * b‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ (p : ℝ) ^ (-2 : ℤ) * 1 :=
          mul_le_mul ha (hb.trans hpm2_le1) (norm_nonneg _) hpm2_nonneg
      _ = (p : ℝ) ^ (-2 : ℤ) := mul_one _
  have h2ab : ‖(2 : ℚ_[p]) * (a * b)‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a141057_norm_natCast_le_one p 2)).trans hab_mul
  have hnorm_u : a141057_polyNormLe p u ((p : ℝ) ^ (-2 : ℤ)) := by
    refine a141057_polyNormLe_add ?_ ?_
    · simpa only [mul_one] using a141057_polyNormLe_mul hpm2_nonneg zero_le_one
        (a141057_polyNormLe_C hpm2_nonneg hab_add) a141057_polyNormLe_X
    · simpa only [one_pow, mul_one] using a141057_polyNormLe_mul hpm2_nonneg (by norm_num)
        (a141057_polyNormLe_C hpm2_nonneg hab_mul)
        (a141057_polyNormLe_pow zero_le_one a141057_polyNormLe_X 2)
  have hnorm_du : a141057_polyNormLe p (Polynomial.derivative u) ((p : ℝ) ^ (-2 : ℤ)) := by
    rw [hdu]
    refine a141057_polyNormLe_add (a141057_polyNormLe_C hpm2_nonneg hab_add) ?_
    simpa only [mul_one] using a141057_polyNormLe_mul hpm2_nonneg zero_le_one
      (a141057_polyNormLe_C hpm2_nonneg h2ab) a141057_polyNormLe_X
  have hnorm_wa : a141057_polyNormLe p wa ((p : ℝ) ^ (-2 : ℤ)) := by
    simpa only [mul_one] using a141057_polyNormLe_mul hpm2_nonneg zero_le_one
      (a141057_polyNormLe_C hpm2_nonneg ha) a141057_polyNormLe_X
  have hnorm_wb : a141057_polyNormLe p wb ((p : ℝ) ^ (-2 : ℤ)) := by
    simpa only [mul_one] using a141057_polyNormLe_mul hpm2_nonneg zero_le_one
      (a141057_polyNormLe_C hpm2_nonneg hb) a141057_polyNormLe_X
  have hnorm_1wa : a141057_polyNormLe p (1 + wa) 1 :=
    a141057_polyNormLe_add a141057_polyNormLe_one (a141057_polyNormLe_mono hnorm_wa hpm2_le1)
  have hnorm_1wb : a141057_polyNormLe p (1 + wb) 1 :=
    a141057_polyNormLe_add a141057_polyNormLe_one (a141057_polyNormLe_mono hnorm_wb hpm2_le1)
  set B : ℝ := ((p : ℝ) ^ (-2 : ℤ)) ^ M * (p : ℝ) ^ (-2 : ℤ)
  have hB_eq : B = (p : ℝ) ^ (-(2 * (M + 1) : ℕ) : ℤ) := by
    simp only [B]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (ne_of_gt hp_pos)]
    congr 1
    omega
  have hnorm_rhs : a141057_polyNormLe p ((1 + wa) * (1 + wb) * Polynomial.derivative q) B := by
    rw [hderiv_id]
    refine a141057_polyNormLe_add (a141057_polyNormLe_add ?_ ?_) ?_
    · exact a141057_polyNormLe_neg (a141057_polyNormLe_mul (pow_nonneg hpm2_nonneg M) hpm2_nonneg
        (a141057_polyNormLe_pow hpm2_nonneg (a141057_polyNormLe_neg hnorm_u) M) hnorm_du)
    · refine a141057_polyNormLe_mul (pow_nonneg hpm2_nonneg M) hpm2_nonneg
        (a141057_polyNormLe_pow hpm2_nonneg (a141057_polyNormLe_neg hnorm_wa) M) ?_
      simpa only [mul_one] using a141057_polyNormLe_mul hpm2_nonneg zero_le_one
        (a141057_polyNormLe_C hpm2_nonneg ha) hnorm_1wb
    · refine a141057_polyNormLe_mul (pow_nonneg hpm2_nonneg M) hpm2_nonneg
        (a141057_polyNormLe_pow hpm2_nonneg (a141057_polyNormLe_neg hnorm_wb) M) ?_
      simpa only [mul_one] using a141057_polyNormLe_mul hpm2_nonneg zero_le_one
        (a141057_polyNormLe_C hpm2_nonneg hb) hnorm_1wa
  -- Strong induction on k to deduce polyNormLe (derivative q) B
  have hnorm_dq : a141057_polyNormLe p (Polynomial.derivative q) B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hcoeff : ((1 + wa) * (1 + wb) * Polynomial.derivative q).coeff k =
          ((1 + u) * Polynomial.derivative q).coeff k := by rw [h1u]
      have hexp : ((1 + u) * Polynomial.derivative q).coeff k =
          (Polynomial.derivative q).coeff k +
            (if 1 ≤ k then (a + b) * (Polynomial.derivative q).coeff (k - 1) else 0) +
            (if 2 ≤ k then (a * b) * (Polynomial.derivative q).coeff (k - 2) else 0) := by
        have hu' : (1 + u) * Polynomial.derivative q =
            Polynomial.derivative q +
              Polynomial.C (a + b) * (Polynomial.X * Polynomial.derivative q) +
              Polynomial.C (a * b) * (Polynomial.X ^ 2 * Polynomial.derivative q) := by
          simp only [u]; ring
        rw [hu', Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul]
        have h1 : (Polynomial.X * Polynomial.derivative q).coeff k =
            if 1 ≤ k then (Polynomial.derivative q).coeff (k - 1) else 0 := by
          cases k with
          | zero => simp
          | succ k => simp
        have h2 : (Polynomial.X ^ 2 * Polynomial.derivative q).coeff k =
            if 2 ≤ k then (Polynomial.derivative q).coeff (k - 2) else 0 := by
          rw [Polynomial.coeff_X_pow_mul']
        rw [h1, h2]
        split_ifs <;> ring
      have hterm1 : ‖if 1 ≤ k then (a + b) * (Polynomial.derivative q).coeff (k - 1) else 0‖ ≤ B := by
        split_ifs with hk
        · rw [norm_mul]
          calc ‖a + b‖ * ‖(Polynomial.derivative q).coeff (k - 1)‖
              ≤ 1 * B := mul_le_mul (hab_add.trans hpm2_le1) (ih (k - 1) (by omega))
                (norm_nonneg _) zero_le_one
            _ = B := one_mul _
        · rw [norm_zero]; positivity
      have hterm2 : ‖if 2 ≤ k then (a * b) * (Polynomial.derivative q).coeff (k - 2) else 0‖ ≤ B := by
        split_ifs with hk
        · rw [norm_mul]
          calc ‖a * b‖ * ‖(Polynomial.derivative q).coeff (k - 2)‖
              ≤ 1 * B := mul_le_mul (hab_mul.trans hpm2_le1) (ih (k - 2) (by omega))
                (norm_nonneg _) zero_le_one
            _ = B := one_mul _
        · rw [norm_zero]; positivity
      have heq : (Polynomial.derivative q).coeff k =
          ((1 + wa) * (1 + wb) * Polynomial.derivative q).coeff k -
            (if 1 ≤ k then (a + b) * (Polynomial.derivative q).coeff (k - 1) else 0) -
            (if 2 ≤ k then (a * b) * (Polynomial.derivative q).coeff (k - 2) else 0) := by
        rw [hcoeff, hexp]; ring
      rw [heq]
      exact a141057_norm_sub_le (a141057_norm_sub_le (hnorm_rhs k) hterm1) hterm2
  -- Degree bound on q: q.natDegree ≤ 2 * M
  have hdeg_u : u.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg_wa : wa.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg_wb : wb.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg_q : q.natDegree ≤ 2 * M := by
    have h1 : ((a141057_logPoly p M).comp u).natDegree ≤ 2 * M :=
      Polynomial.natDegree_comp_le.trans (by
        calc (a141057_logPoly p M).natDegree * u.natDegree ≤ M * 2 :=
              Nat.mul_le_mul (a141057_logPoly_natDegree_le p M) hdeg_u
          _ = 2 * M := by ring)
    have h2 : ((a141057_logPoly p M).comp wa).natDegree ≤ 2 * M :=
      Polynomial.natDegree_comp_le.trans (by
        calc (a141057_logPoly p M).natDegree * wa.natDegree ≤ M * 1 :=
              Nat.mul_le_mul (a141057_logPoly_natDegree_le p M) hdeg_wa
          _ ≤ 2 * M := by omega)
    have h3 : ((a141057_logPoly p M).comp wb).natDegree ≤ 2 * M :=
      Polynomial.natDegree_comp_le.trans (by
        calc (a141057_logPoly p M).natDegree * wb.natDegree ≤ M * 1 :=
              Nat.mul_le_mul (a141057_logPoly_natDegree_le p M) hdeg_wb
          _ ≤ 2 * M := by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)
  -- Integrate coefficient bound from derivative q to q
  have hnorm_q : a141057_polyNormLe p q ((p : ℝ) ^ (-(M : ℤ))) := by
    intro k
    by_cases hk0 : k = 0
    · rw [hk0, hq0, norm_zero]; positivity
    · by_cases hkdeg : 2 * M < k
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_q hkdeg), norm_zero]
        positivity
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk2M : k ≤ 2 * M := Nat.le_of_not_lt hkdeg
        have hcd : (Polynomial.derivative q).coeff (k - 1) = q.coeff k * (k : ℚ_[p]) := by
          have h1 := Polynomial.coeff_derivative q (k - 1)
          have hsub : k - 1 + 1 = k := by omega
          have hcast : ((k - 1 : ℕ) : ℚ_[p]) + 1 = (k : ℚ_[p]) := by exact_mod_cast hsub
          rwa [hsub, hcast] at h1
        have hknz : (k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        have hknorm : ‖(k : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)) :=
          a141057_norm_natCast_eq_zpow p hk0
        have hval : padicValNat p k ≤ M := by
          have h4 := a141057_four_mul_padicValNat_le p hp5 hk1
          omega
        have hmul : ‖q.coeff k‖ * ‖(k : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(2 * (M + 1) : ℕ) : ℤ) := by
          rw [← norm_mul, ← hcd, ← hB_eq]
          exact hnorm_dq (k - 1)
        have hdiv : ‖q.coeff k‖ ≤ (p : ℝ) ^ (-(2 * (M + 1) : ℕ) : ℤ) / ‖(k : ℚ_[p])‖ :=
          (le_div_iff₀ (norm_pos_iff.mpr hknz)).mpr hmul
        refine hdiv.trans ?_
        rw [hknorm, ← zpow_sub₀ (ne_of_gt hp_pos)]
        exact a141057_zpow_p_le p (by omega)
  rw [← hq1]
  exact a141057_polyNormLe_eval_one (by positivity) hnorm_q

private lemma a141057_logTrunc_prod {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) {M : ℕ} (hM : 1 ≤ M) (s : Finset ι) (x : ι → ℚ_[p])
    (hx : ∀ i ∈ s, ‖x i‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ‖(∏ i ∈ s, (1 + x i)) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) ∧
      ‖a141057_logTrunc p M ((∏ i ∈ s, (1 + x i)) - 1) -
        ∑ i ∈ s, a141057_logTrunc p M (x i)‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
  have hpm2_le1 : (p : ℝ) ^ (-2 : ℤ) ≤ 1 := by
    simpa using a141057_zpow_p_le p (show (-2 : ℤ) ≤ 0 by omega)
  induction s using Finset.induction_on with
  | empty =>
    simp [a141057_logTrunc, a141057_logPoly_eval_zero]
  | @insert a s ha ih =>
    have hxa : ‖x a‖ ≤ (p : ℝ) ^ (-2 : ℤ) := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, ‖x i‖ ≤ (p : ℝ) ^ (-2 : ℤ) :=
      fun i hi => hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨hprod_s, hlog_s⟩ := ih hxs
    set y : ℚ_[p] := (∏ i ∈ s, (1 + x i)) - 1
    have hprod_eq : (∏ i ∈ insert a s, (1 + x i)) - 1 = x a + y + x a * y := by
      rw [Finset.prod_insert ha]
      simp only [y]
      ring
    constructor
    · rw [hprod_eq]
      refine a141057_norm_add_le (a141057_norm_add_le hxa hprod_s) ?_
      rw [norm_mul]
      calc ‖x a‖ * ‖y‖ ≤ (p : ℝ) ^ (-2 : ℤ) * 1 :=
            mul_le_mul hxa (hprod_s.trans hpm2_le1) (norm_nonneg _) (by positivity)
        _ = (p : ℝ) ^ (-2 : ℤ) := mul_one _
    · rw [hprod_eq, Finset.sum_insert ha]
      have hstep := a141057_logTrunc_add_mul p hp5 hM hxa hprod_s
      have hdecomp : a141057_logTrunc p M (x a + y + x a * y) -
          (a141057_logTrunc p M (x a) + ∑ i ∈ s, a141057_logTrunc p M (x i)) =
          (a141057_logTrunc p M (x a + y + x a * y) - a141057_logTrunc p M (x a) -
            a141057_logTrunc p M y) +
          (a141057_logTrunc p M y - ∑ i ∈ s, a141057_logTrunc p M (x i)) := by ring
      rw [hdecomp]
      exact a141057_norm_add_le hstep hlog_s

private lemma a141057_norm_le_of_logTrunc_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {M : ℕ} (hM : 1 ≤ M) {z : ℚ_[p]}
    (hz : ‖z‖ ≤ (p : ℝ) ^ (-1 : ℤ))
    (hlog : ‖a141057_logTrunc p M z‖ ≤ (p : ℝ) ^ (-(M : ℤ))) :
    ‖z‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
  by_contra hgt
  push Not at hgt
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hgt
  have hsplit : a141057_logTrunc p M z =
      z + ∑ j ∈ Finset.Icc 2 M, ((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * z ^ j := by
    rw [a141057_logTrunc_eq_sum]
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  set tail : ℚ_[p] := ∑ j ∈ Finset.Icc 2 M, ((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * z ^ j
  have htail_lt : ‖tail‖ < ‖z‖ := by
    by_cases hE : (Finset.Icc 2 M).Nonempty
    · have hmax : ∃ j ∈ Finset.Icc 2 M,
          ∀ k ∈ Finset.Icc 2 M,
            ‖((-1 : ℚ_[p]) ^ (k - 1) / (k : ℚ_[p])) * z ^ k‖ ≤
              ‖((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * z ^ j‖ :=
        Finset.exists_max_image (Finset.Icc 2 M)
          (fun j => ‖((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * z ^ j‖) hE
      obtain ⟨j, hj, hjmax⟩ := hmax
      have hle : ‖tail‖ ≤ ‖((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * z ^ j‖ :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax
      refine lt_of_le_of_lt hle ?_
      rw [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by omega
      have hlt_val := a141057_padicValNat_lt_sub_one p hp5 hj.1
      have hknorm : ‖(j : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p j : ℤ)) :=
        a141057_norm_natCast_eq_zpow p hj0
      have hterm : ‖((-1 : ℚ_[p]) ^ (j - 1) / (j : ℚ_[p])) * z ^ j‖ =
          ‖z‖ * (‖z‖ ^ (j - 1) / ‖(j : ℚ_[p])‖) := by
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
        have hjpow : ‖z‖ ^ j = ‖z‖ * ‖z‖ ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hjpow]
        ring
      rw [hterm]
      refine mul_lt_of_lt_one_right hz_pos ?_
      rw [div_lt_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hj0)), hknorm]
      calc ‖z‖ ^ (j - 1) ≤ ((p : ℝ) ^ (-1 : ℤ)) ^ (j - 1) := pow_le_pow_left₀ (norm_nonneg _) hz _
        _ = (p : ℝ) ^ (-((j - 1 : ℕ) : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
        _ < (p : ℝ) ^ (-(padicValNat p j : ℤ)) := a141057_zpow_p_lt p (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      simpa [tail, hE] using hz_pos
  have hz_le : ‖z‖ ≤ ‖a141057_logTrunc p M z‖ := by
    have h1 : ‖z‖ = ‖(z + tail) + (-tail)‖ := by ring_nf
    have h2 : ‖z‖ ≤ max ‖z + tail‖ ‖tail‖ := by
      rw [h1]
      simpa [norm_neg] using Padic.nonarchimedean (z + tail) (-tail)
    rw [← hsplit] at h2
    rcases le_max_iff.mp h2 with h | h
    · exact h
    · exact absurd h (not_le_of_gt htail_lt)
  exact not_lt_of_ge (hz_le.trans hlog) hgt

private lemma a141057_prod_sub_prod_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {M : ℕ} (hM : 1 ≤ M)
    (s : Finset ι) (x : ι → ℚ_[p]) (hx : ∀ i ∈ s, ‖x i‖ ≤ (p : ℝ) ^ (-2 : ℤ))
    (t : Finset κ) (y : κ → ℚ_[p]) (hy : ∀ j ∈ t, ‖y j‖ ≤ (p : ℝ) ^ (-2 : ℤ))
    (hsum : ‖(∑ i ∈ s, a141057_logTrunc p M (x i)) - ∑ j ∈ t, a141057_logTrunc p M (y j)‖ ≤
      (p : ℝ) ^ (-(M : ℤ))) :
    ‖(∏ i ∈ s, (1 + x i)) - (∏ j ∈ t, (1 + y j))‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
  set U : ℚ_[p] := ∏ i ∈ s, (1 + x i)
  set V : ℚ_[p] := ∏ j ∈ t, (1 + y j)
  obtain ⟨hU2, hUlog⟩ := a141057_logTrunc_prod p hp5 hM s x hx
  obtain ⟨hV2, hVlog⟩ := a141057_logTrunc_prod p hp5 hM t y hy
  have hpm2_lt1 : (p : ℝ) ^ (-2 : ℤ) < 1 := by
    simpa using a141057_zpow_p_lt p (show (-2 : ℤ) < 0 by omega)
  have hV_norm : ‖V‖ = 1 := by
    have h1 : ‖V - 1‖ < ‖(1 : ℚ_[p])‖ := by simpa using lt_of_le_of_lt hV2 hpm2_lt1
    have h2 := Padic.norm_eq_of_norm_sub_lt_left (z1 := (1 : ℚ_[p])) (z2 := V)
      (by rw [norm_sub_rev]; exact h1)
    simpa using h2.symm
  have hV_ne : V ≠ 0 := norm_ne_zero_iff.mp (by rw [hV_norm]; exact one_ne_zero)
  set z : ℚ_[p] := U / V - 1
  have hz_eq : z = ((U - 1) - (V - 1)) / V := by
    simp only [z]
    field_simp
    ring
  have hz2 : ‖z‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [hz_eq, norm_div, hV_norm, div_one]
    exact a141057_norm_sub_le hU2 hV2
  have hU_eq : U - 1 = (V - 1) + z + (V - 1) * z := by
    simp only [z]
    field_simp
    ring
  have hadd := a141057_logTrunc_add_mul p hp5 hM hV2 hz2
  rw [← hU_eq] at hadd
  have hlogz : ‖a141057_logTrunc p M z‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
    have hdecomp : a141057_logTrunc p M z =
        -(a141057_logTrunc p M (U - 1) - a141057_logTrunc p M (V - 1) - a141057_logTrunc p M z) +
        (a141057_logTrunc p M (U - 1) - ∑ i ∈ s, a141057_logTrunc p M (x i)) -
        (a141057_logTrunc p M (V - 1) - ∑ j ∈ t, a141057_logTrunc p M (y j)) +
        ((∑ i ∈ s, a141057_logTrunc p M (x i)) - ∑ j ∈ t, a141057_logTrunc p M (y j)) := by ring
    rw [hdecomp]
    exact a141057_norm_add_le
      (a141057_norm_sub_le (a141057_norm_add_le (by rwa [norm_neg]) hUlog) hVlog) hsum
  have hz1 : ‖z‖ ≤ (p : ℝ) ^ (-1 : ℤ) := hz2.trans (a141057_zpow_p_le p (by omega))
  have hzM := a141057_norm_le_of_logTrunc_le p hp5 hM hz1 hlogz
  have hUV : U - V = z * V := by
    simp only [z]
    field_simp
  rw [hUV, norm_mul, hV_norm, mul_one]
  exact hzM

/- ### Section 3: Odd polynomial divisibility for `S_j(B + C) - S_j(B) - S_j(C)` -/

private def a141057_S (j n : ℕ) : ℤ :=
  ∑ u ∈ Finset.Icc 1 n, ((u : ℤ) * ((u : ℤ) - 1)) ^ j

private lemma a141057_S_eq_range (j n : ℕ) :
    a141057_S j n = ∑ u ∈ Finset.range n, ((u : ℤ) * ((u : ℤ) + 1)) ^ j := by
  unfold a141057_S
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]
    congr 1
    push_cast
    ring

private lemma a141057_three_mul_S_one (n : ℕ) :
    3 * a141057_S 1 n = (n : ℤ) ^ 3 - (n : ℤ) := by
  rw [a141057_S_eq_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma a141057_delta_S_one (B C : ℕ) :
    a141057_S 1 (B + C) - a141057_S 1 B - a141057_S 1 C =
      (B : ℤ) * (C : ℤ) * ((B + C : ℕ) : ℤ) := by
  have h1 := a141057_three_mul_S_one (B + C)
  have h2 := a141057_three_mul_S_one B
  have h3 := a141057_three_mul_S_one C
  push_cast at h1 ⊢
  linarith

private noncomputable def a141057_ff (k : ℕ) : Polynomial ℤ :=
  ∏ t ∈ Finset.range k, (Polynomial.X - Polynomial.C (t : ℤ))

private lemma a141057_ff_monic (k : ℕ) : (a141057_ff k).Monic := by
  unfold a141057_ff
  exact Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _

private lemma a141057_ff_natDegree (k : ℕ) : (a141057_ff k).natDegree = k := by
  unfold a141057_ff
  rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma a141057_ff_eval_zero (k : ℕ) : (a141057_ff (k + 1)).eval 0 = 0 := by
  unfold a141057_ff
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)

private lemma a141057_ff_diff (k : ℕ) :
    (a141057_ff (k + 1)).comp (Polynomial.X + 1) - a141057_ff (k + 1) =
      Polynomial.C ((k + 1 : ℕ) : ℤ) * a141057_ff k := by
  have hcomp : (a141057_ff (k + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * a141057_ff k := by
    unfold a141057_ff
    rw [Polynomial.prod_comp, Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, sub_zero, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hsucc : a141057_ff (k + 1) = a141057_ff k * (Polynomial.X - Polynomial.C (k : ℤ)) := by
    unfold a141057_ff
    rw [Finset.prod_range_succ]
  rw [hcomp, hsucc, Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

private lemma a141057_exists_antidiff :
    ∀ (D : ℕ) (f : Polynomial ℤ), f.natDegree ≤ D →
      ∃ P : Polynomial ℤ, P.eval 0 = 0 ∧
        P.comp (Polynomial.X + 1) - P = Polynomial.C (((D + 1).factorial : ℕ) : ℤ) * f
  | 0, f, hf => by
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hf
    refine ⟨Polynomial.C (f.coeff 0) * Polynomial.X, by simp, ?_⟩
    conv_rhs => rw [hfC]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, map_one, one_mul,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  | D + 1, f, hf => by
    by_cases hlt : f.natDegree ≤ D
    · obtain ⟨P, hP0, hPdiff⟩ := a141057_exists_antidiff D f hlt
      refine ⟨Polynomial.C ((D + 2 : ℕ) : ℤ) * P, by simp [hP0], ?_⟩
      rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hPdiff, ← mul_assoc, ← map_mul]
      have hfac : ((D + 2 : ℕ) : ℤ) * (((D + 1).factorial : ℕ) : ℤ) =
          (((D + 1 + 1).factorial : ℕ) : ℤ) := by
        exact_mod_cast (Nat.factorial_succ (D + 1)).symm
      rw [hfac]
    · have hdeg : f.natDegree = D + 1 := by omega
      let c : ℤ := f.leadingCoeff
      let g : Polynomial ℤ := f - Polynomial.C c * a141057_ff (D + 1)
      have hg_deg : g.natDegree ≤ D := by
        have hlt' : g.natDegree < D + 1 := by
          by_cases hg0 : g = 0
          · simp [hg0]
          · refine Nat.lt_of_le_of_ne ?_ ?_
            · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [a141057_ff_natDegree])
            · intro heq
              have hcoeff : g.coeff (D + 1) = 0 := by
                simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                have h1 : f.coeff (D + 1) = c := by rw [← hdeg]; rfl
                have h2 : (a141057_ff (D + 1)).coeff (D + 1) = 1 := by
                  have hlc : (a141057_ff (D + 1)).coeff (a141057_ff (D + 1)).natDegree = 1 :=
                    (a141057_ff_monic (D + 1)).leadingCoeff
                  rwa [a141057_ff_natDegree (D + 1)] at hlc
                rw [h1, h2, mul_one, sub_self]
              have hne : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
              rw [heq] at hne
              exact hne hcoeff
        omega
      obtain ⟨P, hP0, hPdiff⟩ := a141057_exists_antidiff D g hg_deg
      refine ⟨Polynomial.C ((D + 2 : ℕ) : ℤ) * P +
          Polynomial.C (c * ((D + 1).factorial : ℤ)) * a141057_ff (D + 2), ?_, ?_⟩
      · simp [hP0, a141057_ff_eval_zero]
      · rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.C_comp]
        have hstep :
            (Polynomial.C ((D + 2 : ℕ) : ℤ) * P.comp (Polynomial.X + 1) +
              Polynomial.C (c * ((D + 1).factorial : ℤ)) * (a141057_ff (D + 2)).comp (Polynomial.X + 1)) -
            (Polynomial.C ((D + 2 : ℕ) : ℤ) * P +
              Polynomial.C (c * ((D + 1).factorial : ℤ)) * a141057_ff (D + 2)) =
            Polynomial.C ((D + 2 : ℕ) : ℤ) * (P.comp (Polynomial.X + 1) - P) +
              Polynomial.C (c * ((D + 1).factorial : ℤ)) *
                ((a141057_ff (D + 2)).comp (Polynomial.X + 1) - a141057_ff (D + 2)) := by ring
        rw [hstep, hPdiff, a141057_ff_diff (D + 1)]
        have hfac : (((D + 1 + 1).factorial : ℕ) : ℤ) =
            ((D + 2 : ℕ) : ℤ) * ((D + 1).factorial : ℤ) := by
          exact_mod_cast Nat.factorial_succ (D + 1)
        simp only [g, hfac, map_mul]
        ring

private lemma a141057_eq_zero_of_comp_add_one (Q : Polynomial ℤ)
    (h0 : Q.eval 0 = 0) (hstep : Q.comp (Polynomial.X + 1) = Q) : Q = 0 := by
  have heval : ∀ n : ℕ, Q.eval (n : ℤ) = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := congrArg (fun f : Polynomial ℤ => f.eval (n : ℤ)) hstep
      simpa [Polynomial.eval_comp, ih] using this
  by_contra hQ
  have hfin : (Finset.image (fun n : ℕ => (n : ℤ)) (Finset.range (Q.natDegree + 1))).card =
      Q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : Finset.image (fun n : ℕ => (n : ℤ)) (Finset.range (Q.natDegree + 1)) ⊆
      Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    exact heval n
  have hle : Q.natDegree + 1 ≤ Q.natDegree := by
    calc Q.natDegree + 1
        = (Finset.image (fun n : ℕ => (n : ℤ)) (Finset.range (Q.natDegree + 1))).card := hfin.symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

private lemma a141057_coeff_comp_neg_X (P : Polynomial ℤ) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℤ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp,
      show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma a141057_odd_pow_delta_dvd (B C : ℤ) :
    ∀ m : ℕ, B * C * (B + C) ∣ (B + C) ^ (2 * m + 1) - B ^ (2 * m + 1) - C ^ (2 * m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := a141057_odd_pow_delta_dvd B C m
    have hodd : B + C ∣ B ^ (2 * m + 1) + C ^ (2 * m + 1) :=
      Odd.add_dvd_pow_add_pow B C ⟨m, rfl⟩
    have hid : (B + C) ^ (2 * (m + 1) + 1) - B ^ (2 * (m + 1) + 1) - C ^ (2 * (m + 1) + 1) =
        (B + C) ^ 2 * ((B + C) ^ (2 * m + 1) - B ^ (2 * m + 1) - C ^ (2 * m + 1)) +
        B * C * ((B + C) * (B ^ (2 * m) + C ^ (2 * m)) + (B ^ (2 * m + 1) + C ^ (2 * m + 1))) := by
      ring
    rw [hid]
    refine dvd_add (dvd_mul_of_dvd_right ih _) ?_
    rcases hodd with ⟨q, hq⟩
    refine ⟨B ^ (2 * m) + C ^ (2 * m) + q, ?_⟩
    rw [hq]
    ring

private lemma a141057_odd_poly_delta_dvd (P : Polynomial ℤ) (hodd : P.comp (-Polynomial.X) = -P)
    (B C : ℤ) : B * C * (B + C) ∣ P.eval (B + C) - P.eval B - P.eval C := by
  have heven : ∀ k : ℕ, Even k → P.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun f : Polynomial ℤ => f.coeff k) hodd
    rw [a141057_coeff_comp_neg_X, Polynomial.coeff_neg, hk.neg_one_pow, one_mul] at h
    omega
  have hsum : P.eval (B + C) - P.eval B - P.eval C =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * ((B + C) ^ k - B ^ k - C ^ k) := by
    simp only [Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  refine Finset.dvd_sum fun k _ => ?_
  rcases Nat.even_or_odd k with hk | ⟨m, rfl⟩
  · rw [heven k hk, zero_mul]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_right (a141057_odd_pow_delta_dvd B C m) _

private lemma a141057_dvd_delta_S (j B C : ℕ) :
    ((B : ℤ) * (C : ℤ) * ((B + C : ℕ) : ℤ)) ∣
      (((2 * j + 1).factorial : ℕ) : ℤ) *
        (a141057_S j (B + C) - a141057_S j B - a141057_S j C) := by
  let f : Polynomial ℤ := (Polynomial.X * (Polynomial.X + 1)) ^ j
  have hf_deg : f.natDegree ≤ 2 * j := by
    calc f.natDegree ≤ j * (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ j * 2 := Nat.mul_le_mul_left j (by
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by simp)
          simp only [Polynomial.natDegree_X]
          omega)
      _ = 2 * j := by ring
  obtain ⟨P, hP0, hPdiff⟩ := a141057_exists_antidiff (2 * j) f hf_deg
  have hPeval : ∀ n : ℕ, P.eval (n : ℤ) = (((2 * j + 1).factorial : ℕ) : ℤ) * a141057_S j n := by
    intro n
    rw [a141057_S_eq_range]
    induction n with
    | zero => simpa using hP0
    | succ n ih =>
      have hstep := congrArg (fun g : Polynomial ℤ => g.eval (n : ℤ)) hPdiff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, f] at hstep
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
  have hf_symm : f.comp (-Polynomial.X - 1) = f := by
    simp only [f, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp]
    congr 1
    ring
  have hPodd : P.comp (-Polynomial.X) = -P := by
    let Q : Polynomial ℤ := P + P.comp (-Polynomial.X)
    have hQ0 : Q.eval 0 = 0 := by simp [Q, Polynomial.eval_comp, hP0]
    have hQstep : Q.comp (Polynomial.X + 1) = Q := by
      have h1 : (P.comp (-Polynomial.X)).comp (Polynomial.X + 1) = P.comp (-Polynomial.X - 1) := by
        rw [Polynomial.comp_assoc]
        congr 1
        simp [Polynomial.neg_comp]
        ring
      have h2 := congrArg (fun g : Polynomial ℤ => g.comp (-Polynomial.X - 1)) hPdiff
      have h3 : (Polynomial.X + 1 : Polynomial ℤ).comp (-Polynomial.X - 1) = -Polynomial.X := by
        simp [Polynomial.add_comp]
      rw [Polynomial.sub_comp, Polynomial.comp_assoc, h3, Polynomial.mul_comp,
        Polynomial.C_comp, hf_symm] at h2
      have hdiff : Q.comp (Polynomial.X + 1) - Q = 0 := by
        simp only [Q, Polynomial.add_comp, h1]
        have : P.comp (Polynomial.X + 1) + P.comp (-Polynomial.X - 1) - (P + P.comp (-Polynomial.X)) =
            (P.comp (Polynomial.X + 1) - P) - (P.comp (-Polynomial.X) - P.comp (-Polynomial.X - 1)) := by
          ring
        rw [this, hPdiff, h2, sub_self]
      exact sub_eq_zero.mp hdiff
    have hQzero := a141057_eq_zero_of_comp_add_one Q hQ0 hQstep
    exact eq_neg_of_add_eq_zero_right hQzero
  have hdvd := a141057_odd_poly_delta_dvd P hPodd (B : ℤ) (C : ℤ)
  have hrew : P.eval ((B : ℤ) + (C : ℤ)) - P.eval (B : ℤ) - P.eval (C : ℤ) =
      (((2 * j + 1).factorial : ℕ) : ℤ) * (a141057_S j (B + C) - a141057_S j B - a141057_S j C) := by
    have hBC : ((B : ℤ) + (C : ℤ)) = ((B + C : ℕ) : ℤ) := by push_cast; ring
    rw [hBC, hPeval (B + C), hPeval B, hPeval C]
    ring
  rw [hrew] at hdvd
  simpa [Nat.cast_add] using hdvd

/- ### Section 4: Wolstenholme reciprocal-square sum modulo `p` -/

private lemma a141057_field_id1 {K : Type*} [Field K] {r s p : K}
    (hr : r ≠ 0) (hs : s ≠ 0) (hsum : r + s = p) :
    1 / (r * s) + 1 / r ^ 2 = p / (r ^ 2 * s) := by
  rw [← hsum]
  field_simp

private lemma a141057_field_id2 {K : Type*} [Field K] {r s p : K}
    (hr : r ≠ 0) (hs : s ≠ 0) (hsum : r + s = p) :
    2 * (1 / r ^ 2) - (1 / r ^ 2 + 1 / s ^ 2) = p * (s - r) / (r ^ 2 * s ^ 2) := by
  rw [← hsum]
  field_simp
  ring

private lemma a141057_six_mul_sum_sq (n : ℕ) :
    6 * ∑ r ∈ Finset.range n, r ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => decide
    | succ n =>
      have h1 : 2 * (n + 1 + 1) - 1 = 2 * n + 3 := by omega
      have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [h1, h2]
      ring

private lemma a141057_sum_zmod_eq_range {p : ℕ} [NeZero p] {α : Type*} [AddCommMonoid α]
    (f : ZMod p → α) : ∑ x : ZMod p, f x = ∑ r ∈ Finset.range p, f (r : ZMod p) := by
  symm
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    have h1 := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at h1
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl

private lemma a141057_zmod_sum_inv_sq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p)⁻¹) ^ 2 = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsum_sq : ∑ x : ZMod p, x ^ 2 = 0 := by
    have hrange : ∑ x : ZMod p, x ^ 2 = ∑ r ∈ Finset.range p, (r : ZMod p) ^ 2 :=
      a141057_sum_zmod_eq_range (fun x : ZMod p => x ^ 2)
    have h6 : (6 : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ 2 = 0 := by
      have hcast := congrArg (fun m : ℕ => (m : ZMod p)) (a141057_six_mul_sum_sq p)
      push_cast at hcast
      rw [hcast]
      simp
    have h6ne : (6 : ZMod p) ≠ 0 := by
      change ((6 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
      have hp_ne : p ≠ 6 := by intro h; rw [h] at hp; exact absurd hp.out (by decide)
      have hp5eq : p = 5 := by omega
      subst hp5eq
      exact absurd hd (by decide)
    rw [hrange]
    exact (mul_eq_zero.mp h6).resolve_left h6ne
  have hinv_sum : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ fun _ => rfl
  have hIcc : ∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    rw [a141057_sum_zmod_eq_range]
    have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hIcc, hinv_sum, hsum_sq]

private lemma a141057_wolstenholme_full_le (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ‖∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  let S : ℕ := ∑ r ∈ Finset.Icc 1 (p - 1), ((p - 1).factorial / r) ^ 2
  have hfac_norm : ‖((p - 1).factorial : ℚ_[p])‖ = 1 := by
    refine Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr ?_)
    intro hd
    have := (hp.out.dvd_factorial).mp hd
    omega
  have hcast : ((p - 1).factorial : ℚ_[p]) ^ 2 *
      (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2) = (S : ℚ_[p]) := by
    simp only [S, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hr_dvd : r ∣ (p - 1).factorial := Nat.dvd_factorial hr.1 hr.2
    have hr_ne : (r : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (((p - 1).factorial / r : ℕ) : ℚ_[p]) =
        ((p - 1).factorial : ℚ_[p]) / (r : ℚ_[p]) := Nat.cast_div hr_dvd hr_ne
    rw [Nat.cast_pow, hdiv, div_pow]
    ring
  have hS_zmod : (S : ZMod p) = 0 := by
    have hcz : ((p - 1).factorial : ZMod p) ^ 2 *
        (∑ r ∈ Finset.Icc 1 (p - 1), ((r : ZMod p)⁻¹) ^ 2) = (S : ZMod p) := by
      simp only [S, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      have hr_dvd : r ∣ (p - 1).factorial := Nat.dvd_factorial hr.1 hr.2
      have hr_ne : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hq : ((p - 1).factorial / r : ℕ) * r = (p - 1).factorial := Nat.div_mul_cancel hr_dvd
      have hqz : (((p - 1).factorial / r : ℕ) : ZMod p) =
          ((p - 1).factorial : ZMod p) * (r : ZMod p)⁻¹ := by
        apply mul_right_cancel₀ hr_ne
        rw [mul_assoc, inv_mul_cancel₀ hr_ne, mul_one, ← Nat.cast_mul, hq]
      rw [Nat.cast_pow, hqz]
      ring
    rw [← hcz, a141057_zmod_sum_inv_sq p hp5, mul_zero]
  have hp_dvd_S : p ∣ S := (ZMod.natCast_eq_zero_iff S p).mp hS_zmod
  have hS_norm : ‖(S : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have h1 := (Padic.norm_int_le_pow_iff_dvd (p := p) (S : ℤ) 1).mpr
      (by simpa using Int.ofNat_dvd.mpr hp_dvd_S)
    simpa using h1
  have hmul_norm : ‖((p - 1).factorial : ℚ_[p]) ^ 2 *
      (∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2)‖ =
      ‖∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2‖ := by
    rw [norm_mul, norm_pow, hfac_norm, one_pow, one_mul]
  rw [← hmul_norm, hcast]
  exact hS_norm

private lemma a141057_wolstenholme_half_sq_le (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ‖∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hp2h : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp.out.eq_two_or_odd' with rfl | ⟨m, hm⟩
    · omega
    · omega
  have hsplit_full : ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2 =
      ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), ((1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2 +
        (1 : ℚ_[p]) / ((p - r : ℕ) : ℚ_[p]) ^ 2) := by
    have hunion : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p - 1) / 2 + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc ((p - 1) / 2 + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨p - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr
      have hsub : p - (p - r) = r := by omega
      rw [hsub]
  have hdiff2 : ‖(2 : ℚ_[p]) * (∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2) -
      ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [hsplit_full, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hr_norm : ‖(r : ℚ_[p])‖ = 1 :=
      a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
    have hpr_norm : ‖((p - r : ℕ) : ℚ_[p])‖ = 1 :=
      a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
    have hr_ne : (r : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hr_norm]; exact one_ne_zero)
    have hpr_ne : ((p - r : ℕ) : ℚ_[p]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hpr_norm]; exact one_ne_zero)
    have hsum : (r : ℚ_[p]) + ((p - r : ℕ) : ℚ_[p]) = (p : ℚ_[p]) := by
      exact_mod_cast Nat.add_sub_of_le (show r ≤ p by omega)
    rw [a141057_field_id2 hr_ne hpr_ne hsum, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
      hr_norm, hpr_norm, one_pow, mul_one, div_one, Padic.norm_p, zpow_neg_one]
    have hle1 : ‖((p - r : ℕ) : ℚ_[p]) - (r : ℚ_[p])‖ ≤ 1 :=
      a141057_norm_sub_le (a141057_norm_natCast_le_one p _) (a141057_norm_natCast_le_one p _)
    exact mul_le_of_le_one_right (by positivity) hle1
  have h2norm : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using a141057_norm_natCast_eq_one_of_pos_lt p (n := 2) (by omega) (by omega)
  have h2mul : ‖(2 : ℚ_[p]) * ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2‖ ≤
      (p : ℝ) ^ (-1 : ℤ) := by
    have hsplit : (2 : ℚ_[p]) * (∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2) =
        ((2 : ℚ_[p]) * (∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2) -
          ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2) +
        ∑ r ∈ Finset.Icc 1 (p - 1), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2 := by ring
    rw [hsplit]
    exact a141057_norm_add_le hdiff2 (a141057_wolstenholme_full_le p hp5)
  simpa [norm_mul, h2norm] using h2mul

private lemma a141057_wolstenholme_sum_le (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ‖∑ r ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hdiff1 : ‖(∑ r ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p]))) +
      ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hr_norm : ‖(r : ℚ_[p])‖ = 1 :=
      a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
    have hpr_norm : ‖((p - r : ℕ) : ℚ_[p])‖ = 1 :=
      a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
    have hr_ne : (r : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hr_norm]; exact one_ne_zero)
    have hpr_ne : ((p - r : ℕ) : ℚ_[p]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hpr_norm]; exact one_ne_zero)
    have hsum : (r : ℚ_[p]) + ((p - r : ℕ) : ℚ_[p]) = (p : ℚ_[p]) := by
      exact_mod_cast Nat.add_sub_of_le (show r ≤ p by omega)
    rw [a141057_field_id1 hr_ne hpr_ne hsum, norm_div, norm_mul, norm_pow, hr_norm, hpr_norm,
      one_pow, mul_one, div_one, Padic.norm_p, zpow_neg_one]
  have hfin : (∑ r ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p]))) =
      ((∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p]))) +
        ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2) -
      ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ_[p]) / (r : ℚ_[p]) ^ 2 := by ring
  rw [hfin]
  exact a141057_norm_sub_le hdiff1 (a141057_wolstenholme_half_sq_le p hp5)

/- ### Section 5: Factorial product identity and Jacobsthal congruence -/

private def a141057_P (p u : ℕ) : ℕ :=
  ∏ r ∈ Finset.Icc 1 (p - 1), (p * u - r)

private lemma a141057_P_pos (p u : ℕ) (hu : 1 ≤ u) : 0 < a141057_P p u := by
  unfold a141057_P
  refine Finset.prod_pos fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have : r < p := by omega
  have : p ≤ p * u := Nat.le_mul_of_pos_right p (by omega)
  omega

private lemma a141057_factorial_mul (p : ℕ) (hp : 1 ≤ p) :
    ∀ n : ℕ, (p * n).factorial = p ^ n * n.factorial * ∏ u ∈ Finset.Icc 1 n, a141057_P p u
  | 0 => by simp
  | n + 1 => by
    have ih := a141057_factorial_mul p hp n
    have hfac_add : ∀ m : ℕ, (p * n + m).factorial =
        (p * n).factorial * ∏ t ∈ Finset.Icc 1 m, (p * n + t) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_left_comm, ← ihm,
          show p * n + (m + 1) = (p * n + m) + 1 by omega, Nat.factorial_succ]
    have hblock : ∏ t ∈ Finset.Icc 1 p, (p * n + t) = p * (n + 1) * a141057_P p (n + 1) := by
      have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      have h1 : p * n + p = p * (n + 1) := by ring
      rw [h1]
      congr 1
      unfold a141057_P
      refine Finset.prod_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Icc] at ht
        have : p * (n + 1) = p * n + p := by ring
        omega
    have hIcc_n : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc (p * (n + 1)).factorial
        = (p * n + p).factorial := by ring_nf
      _ = (p * n).factorial * ∏ t ∈ Finset.Icc 1 p, (p * n + t) := hfac_add p
      _ = (p ^ n * n.factorial * ∏ u ∈ Finset.Icc 1 n, a141057_P p u) *
            (p * (n + 1) * a141057_P p (n + 1)) := by rw [ih, hblock]
      _ = p ^ (n + 1) * (n + 1).factorial * ∏ u ∈ Finset.Icc 1 (n + 1), a141057_P p u := by
            rw [hIcc_n, Finset.prod_insert (by simp), Nat.factorial_succ, pow_succ]
            ring

private lemma a141057_choose_mul_prod (p B C : ℕ) (hp : 1 ≤ p) :
    (p * (B + C)).choose (p * B) * (∏ u ∈ Finset.Icc 1 B, a141057_P p u) =
      (B + C).choose B * (∏ u ∈ Finset.Icc (C + 1) (B + C), a141057_P p u) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show p * B ≤ p * (B + C) by
    exact Nat.mul_le_mul_left p (Nat.le_add_right B C))
  have hsub1 : p * (B + C) - p * B = p * C := by
    have : p * (B + C) = p * B + p * C := by ring
    omega
  rw [hsub1] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right B C)
  have hsub2 : B + C - B = C := Nat.add_sub_cancel_left B C
  rw [hsub2] at h2
  rw [a141057_factorial_mul p hp B, a141057_factorial_mul p hp C,
    a141057_factorial_mul p hp (B + C)] at h1
  have hsplit : ∏ u ∈ Finset.Icc 1 (B + C), a141057_P p u =
      (∏ u ∈ Finset.Icc 1 C, a141057_P p u) * ∏ u ∈ Finset.Icc (C + 1) (B + C), a141057_P p u := by
    have hunion : Finset.Icc 1 (B + C) = Finset.Icc 1 C ∪ Finset.Icc (C + 1) (B + C) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 C) (Finset.Icc (C + 1) (B + C)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.prod_union hdisj]
  rw [hsplit] at h1
  have hpos : 0 < p ^ (B + C) * B.factorial * C.factorial * ∏ u ∈ Finset.Icc 1 C, a141057_P p u := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) ?_
    exact Finset.prod_pos fun u hu => a141057_P_pos p u (Finset.mem_Icc.mp hu).1
  apply Nat.eq_of_mul_eq_mul_left hpos
  have h1' : (p ^ (B + C) * B.factorial * C.factorial * ∏ u ∈ Finset.Icc 1 C, a141057_P p u) *
      ((p * (B + C)).choose (p * B) * ∏ u ∈ Finset.Icc 1 B, a141057_P p u) =
      p ^ (B + C) * (B + C).factorial *
        ((∏ u ∈ Finset.Icc 1 C, a141057_P p u) * ∏ u ∈ Finset.Icc (C + 1) (B + C), a141057_P p u) := by
    calc _ = (p * (B + C)).choose (p * B) *
            (p ^ B * B.factorial * ∏ u ∈ Finset.Icc 1 B, a141057_P p u) *
            (p ^ C * C.factorial * ∏ u ∈ Finset.Icc 1 C, a141057_P p u) := by
              rw [pow_add]; ring
      _ = _ := h1
  rw [h1', ← h2]
  ring

private lemma a141057_P_cast_div_factorial (p u : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hu : 1 ≤ u) :
    ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p])) =
      ∏ r ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p : ℚ_[p]) ^ 2 * ((u : ℚ_[p]) * ((u : ℚ_[p]) - 1)) /
          ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p]))) := by
  have hp2h : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp.out.eq_two_or_odd' with rfl | ⟨m, hm⟩
    · omega
    · omega
  have hfac_prod : ((p - 1).factorial : ℚ_[p]) =
      ∏ r ∈ Finset.Icc 1 ((p - 1) / 2), ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) := by
    have hfac_nat : (p - 1).factorial = ∏ r ∈ Finset.Icc 1 (p - 1), r := by
      have : ∀ n : ℕ, n.factorial = ∏ r ∈ Finset.Icc 1 n, r := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp), ← ih, Nat.factorial_succ]
      exact this (p - 1)
    rw [hfac_nat, Nat.cast_prod]
    have hunion : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p - 1) / 2 + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc ((p - 1) / 2 + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.prod_union hdisj, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨p - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr
      have hsub : p - (p - r) = r := by omega
      rw [hsub]
  have hP_prod : (a141057_P p u : ℚ_[p]) =
      ∏ r ∈ Finset.Icc 1 ((p - 1) / 2),
        (((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) +
          (p : ℚ_[p]) ^ 2 * ((u : ℚ_[p]) * ((u : ℚ_[p]) - 1))) := by
    unfold a141057_P
    rw [Nat.cast_prod]
    have hunion : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p - 1) / 2 + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc ((p - 1) / 2 + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.prod_union hdisj]
    have hright : ∏ r ∈ Finset.Icc ((p - 1) / 2 + 1) (p - 1), ((p * u - r : ℕ) : ℚ_[p]) =
        ∏ r ∈ Finset.Icc 1 ((p - 1) / 2), ((p * u - (p - r) : ℕ) : ℚ_[p]) := by
      refine Finset.prod_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro s hs; rw [Finset.mem_Icc] at hs
        exact ⟨p - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Icc] at hr
        have hsub : p - (p - r) = r := by omega
        rw [hsub]
    rw [hright, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hpu : p ≤ p * u := Nat.le_mul_of_pos_right p (by omega)
    have h1 : ((p * u - r : ℕ) : ℚ_[p]) = (p : ℚ_[p]) * (u : ℚ_[p]) - (r : ℚ_[p]) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
    have h2 : ((p * u - (p - r) : ℕ) : ℚ_[p]) =
        (p : ℚ_[p]) * (u : ℚ_[p]) - ((p - r : ℕ) : ℚ_[p]) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
    have hsum : (r : ℚ_[p]) + ((p - r : ℕ) : ℚ_[p]) = (p : ℚ_[p]) := by
      exact_mod_cast Nat.add_sub_of_le (show r ≤ p by omega)
    rw [h1, h2]
    linear_combination -(p : ℚ_[p]) * (u : ℚ_[p]) * hsum
  rw [hP_prod, hfac_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hr_ne : (r : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpr_ne : ((p - r : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_ne : (r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p]) ≠ 0 := mul_ne_zero hr_ne hpr_ne
  rw [add_div, div_self hmul_ne]

private lemma a141057_logTrunc_sum_swap (p h M : ℕ) [Fact p.Prime] (s : Finset ℕ) :
    ∑ ur ∈ s ×ˢ Finset.Icc 1 h,
      a141057_logTrunc p M
        ((p : ℚ_[p]) ^ 2 * ((ur.1 : ℚ_[p]) * ((ur.1 : ℚ_[p]) - 1)) /
          ((ur.2 : ℚ_[p]) * ((p - ur.2 : ℕ) : ℚ_[p]))) =
    ∑ j ∈ Finset.Icc 1 M,
      ((-1 : ℚ_[p]) ^ (j - 1) * (p : ℚ_[p]) ^ (2 * j) / (j : ℚ_[p])) *
        (∑ r ∈ Finset.Icc 1 h, (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) ^ j) *
        (∑ u ∈ s, ((u : ℚ_[p]) * ((u : ℚ_[p]) - 1)) ^ j) := by
  simp only [a141057_logTrunc_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [div_pow, mul_pow, ← pow_mul]
  ring

private lemma a141057_prod_P_term_le (p B C j : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hj : 1 ≤ j) :
    ‖((-1 : ℚ_[p]) ^ (j - 1) * (p : ℚ_[p]) ^ (2 * j) / (j : ℚ_[p])) *
        (∑ r ∈ Finset.Icc 1 ((p - 1) / 2),
          (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) ^ j) *
        ((a141057_S j (B + C) - a141057_S j B - a141057_S j C : ℤ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-((3 + (padicValNat p (B + C) + padicValNat p B + padicValNat p C) : ℕ) : ℤ)) := by
  set h : ℕ := (p - 1) / 2
  set W : ℕ := padicValNat p (B + C) + padicValNat p B + padicValNat p C
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [norm_mul, norm_mul]
  have hABC_norm : ‖((((B : ℤ) * (C : ℤ) * ((B + C : ℕ) : ℤ) : ℤ) : ℚ_[p]))‖ =
      (p : ℝ) ^ (-(W : ℤ)) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      norm_mul, norm_mul, a141057_norm_natCast_eq_zpow p (by omega),
      a141057_norm_natCast_eq_zpow p (by omega), a141057_norm_natCast_eq_zpow p (by omega)]
    rw [← zpow_add₀ (ne_of_gt hp_pos), ← zpow_add₀ (ne_of_gt hp_pos)]
    congr 1; simp only [W]; omega
  by_cases hj1 : j = 1
  · subst hj1
    have hcoeff : ‖(-1 : ℚ_[p]) ^ (1 - 1) * (p : ℚ_[p]) ^ (2 * 1) / ((1 : ℕ) : ℚ_[p])‖ =
        (p : ℝ) ^ (-2 : ℤ) := by
      simp
    have hwol : ‖∑ r ∈ Finset.Icc 1 h, (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) ^ 1‖ ≤
        (p : ℝ) ^ (-1 : ℤ) := by
      simpa [h, pow_one] using a141057_wolstenholme_sum_le p hp5
    have hS1 : ‖((a141057_S 1 (B + C) - a141057_S 1 B - a141057_S 1 C : ℤ) : ℚ_[p])‖ =
        (p : ℝ) ^ (-(W : ℤ)) := by
      rw [a141057_delta_S_one B C, hABC_norm]
    rw [hcoeff, hS1]
    calc (p : ℝ) ^ (-2 : ℤ) *
          ‖∑ r ∈ Finset.Icc 1 h, (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) ^ 1‖ *
          (p : ℝ) ^ (-(W : ℤ))
        ≤ (p : ℝ) ^ (-2 : ℤ) * (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ (-(W : ℤ)) := by gcongr
      _ = (p : ℝ) ^ (-((3 + W : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (ne_of_gt hp_pos), ← zpow_add₀ (ne_of_gt hp_pos)]
          congr 1; omega
  · have hj2 : 2 ≤ j := by omega
    have hcoeff : ‖(-1 : ℚ_[p]) ^ (j - 1) * (p : ℚ_[p]) ^ (2 * j) / (j : ℚ_[p])‖ =
        (p : ℝ) ^ (-(2 * j : ℤ) + (padicValNat p j : ℤ)) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Padic.norm_p_pow,
        a141057_norm_natCast_eq_zpow p (by omega), ← zpow_sub₀ (ne_of_gt hp_pos)]
      congr 1; omega
    have hrsum : ‖∑ r ∈ Finset.Icc 1 h,
        (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) ^ j‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      have hr_norm : ‖(r : ℚ_[p])‖ = 1 :=
        a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
      have hpr_norm : ‖((p - r : ℕ) : ℚ_[p])‖ = 1 :=
        a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
      rw [norm_div, norm_one, norm_pow, norm_mul, hr_norm, hpr_norm, mul_one, one_pow, div_one]
    have hSj : ‖((a141057_S j (B + C) - a141057_S j B - a141057_S j C : ℤ) : ℚ_[p])‖ ≤
        (p : ℝ) ^ ((padicValNat p (2 * j + 1).factorial : ℤ) - (W : ℤ)) := by
      have hdvd := a141057_dvd_delta_S j B C
      have hle := a141057_norm_int_le_of_dvd p hdvd
      rw [Int.cast_mul, norm_mul, Int.cast_natCast,
        a141057_norm_natCast_eq_zpow p (Nat.factorial_ne_zero _), hABC_norm] at hle
      have hpos_fac : (0 : ℝ) < (p : ℝ) ^ (-(padicValNat p (2 * j + 1).factorial : ℤ)) := by
        positivity
      rw [mul_comm] at hle
      have hdiv := (le_div_iff₀ hpos_fac).mpr hle
      rw [← zpow_sub₀ (ne_of_gt hp_pos)] at hdiv
      have hexp' : -(W : ℤ) - -(padicValNat p (2 * j + 1).factorial : ℤ) =
          (padicValNat p (2 * j + 1).factorial : ℤ) - (W : ℤ) := by omega
      rwa [hexp'] at hdiv
    have hexp := a141057_two_mul_ge_three_add_vals p hp5 hj2
    rw [hcoeff]
    calc (p : ℝ) ^ (-(2 * j : ℤ) + (padicValNat p j : ℤ)) *
          ‖∑ r ∈ Finset.Icc 1 h, (1 : ℚ_[p]) / ((r : ℚ_[p]) * ((p - r : ℕ) : ℚ_[p])) ^ j‖ *
          ‖((a141057_S j (B + C) - a141057_S j B - a141057_S j C : ℤ) : ℚ_[p])‖
        ≤ (p : ℝ) ^ (-(2 * j : ℤ) + (padicValNat p j : ℤ)) * 1 *
          (p : ℝ) ^ ((padicValNat p (2 * j + 1).factorial : ℤ) - (W : ℤ)) := by gcongr
      _ = (p : ℝ) ^ (-(2 * j : ℤ) + (padicValNat p j : ℤ) +
            ((padicValNat p (2 * j + 1).factorial : ℤ) - (W : ℤ))) := by
          rw [mul_one, ← zpow_add₀ (ne_of_gt hp_pos)]
      _ ≤ (p : ℝ) ^ (-((3 + W : ℕ) : ℤ)) := a141057_zpow_p_le p (by omega)

private lemma a141057_prod_P_sub_le (p B C : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ‖(∏ u ∈ Finset.Icc (C + 1) (B + C), ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p]))) -
      (∏ u ∈ Finset.Icc 1 B, ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p])))‖ ≤
      (p : ℝ) ^ (-3 : ℤ) * ‖((B + C : ℕ) : ℚ_[p])‖ * ‖(B : ℚ_[p])‖ * ‖(C : ℚ_[p])‖ := by
  set h : ℕ := (p - 1) / 2
  set W : ℕ := padicValNat p (B + C) + padicValNat p B + padicValNat p C
  set M : ℕ := 3 + W
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hM_eq : (p : ℝ) ^ (-(M : ℤ)) =
      (p : ℝ) ^ (-3 : ℤ) * ‖((B + C : ℕ) : ℚ_[p])‖ * ‖(B : ℚ_[p])‖ * ‖(C : ℚ_[p])‖ := by
    rw [a141057_norm_natCast_eq_zpow p (by omega),
      a141057_norm_natCast_eq_zpow p (by omega),
      a141057_norm_natCast_eq_zpow p (by omega)]
    rw [← zpow_add₀ (ne_of_gt hp_pos), ← zpow_add₀ (ne_of_gt hp_pos), ← zpow_add₀ (ne_of_gt hp_pos)]
    congr 1; simp only [M, W]; omega
  rw [← hM_eq]
  let x : ℕ × ℕ → ℚ_[p] := fun ur =>
    (p : ℚ_[p]) ^ 2 * ((ur.1 : ℚ_[p]) * ((ur.1 : ℚ_[p]) - 1)) /
      ((ur.2 : ℚ_[p]) * ((p - ur.2 : ℕ) : ℚ_[p]))
  have hprod1 : ∏ u ∈ Finset.Icc (C + 1) (B + C),
      ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p])) =
      ∏ ur ∈ Finset.Icc (C + 1) (B + C) ×ˢ Finset.Icc 1 h, (1 + x ur) := by
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun u hu => ?_
    exact a141057_P_cast_div_factorial p u hp5 (by have := (Finset.mem_Icc.mp hu).1; omega)
  have hprod2 : ∏ u ∈ Finset.Icc 1 B, ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p])) =
      ∏ ur ∈ Finset.Icc 1 B ×ˢ Finset.Icc 1 h, (1 + x ur) := by
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun u hu => ?_
    exact a141057_P_cast_div_factorial p u hp5 (Finset.mem_Icc.mp hu).1
  rw [hprod1, hprod2]
  have hx_le : ∀ ur : ℕ × ℕ, ur.2 ∈ Finset.Icc 1 h → ‖x ur‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    intro ur hr
    rw [Finset.mem_Icc] at hr
    have hr_norm : ‖(ur.2 : ℚ_[p])‖ = 1 :=
      a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
    have hpr_norm : ‖((p - ur.2 : ℕ) : ℚ_[p])‖ = 1 :=
      a141057_norm_natCast_eq_one_of_pos_lt p (by omega) (by omega)
    have hu_le : ‖(ur.1 : ℚ_[p]) * ((ur.1 : ℚ_[p]) - 1)‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ (a141057_norm_natCast_le_one p _) (norm_nonneg _)
        (a141057_norm_sub_le (a141057_norm_natCast_le_one p _) (by simp))
    simp only [x, norm_div, norm_mul, hr_norm, hpr_norm, mul_one, div_one, Padic.norm_p_pow]
    simpa using mul_le_of_le_one_right (by positivity) hu_le
  refine a141057_prod_sub_prod_le p hp5 (by omega : 1 ≤ M)
    (Finset.Icc (C + 1) (B + C) ×ˢ Finset.Icc 1 h) x (fun ur hur => hx_le ur (Finset.mem_product.mp hur).2)
    (Finset.Icc 1 B ×ˢ Finset.Icc 1 h) x (fun ur hur => hx_le ur (Finset.mem_product.mp hur).2) ?_
  rw [a141057_logTrunc_sum_swap p h M (Finset.Icc (C + 1) (B + C)),
    a141057_logTrunc_sum_swap p h M (Finset.Icc 1 B), ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hS_diff : (∑ u ∈ Finset.Icc (C + 1) (B + C), ((u : ℚ_[p]) * ((u : ℚ_[p]) - 1)) ^ j) -
      (∑ u ∈ Finset.Icc 1 B, ((u : ℚ_[p]) * ((u : ℚ_[p]) - 1)) ^ j) =
      ((a141057_S j (B + C) - a141057_S j B - a141057_S j C : ℤ) : ℚ_[p]) := by
    have hunion : Finset.Icc 1 (B + C) = Finset.Icc 1 C ∪ Finset.Icc (C + 1) (B + C) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 C) (Finset.Icc (C + 1) (B + C)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2; rw [Finset.mem_Icc] at hy1 hy2; omega
    have hS_cast : ∀ n : ℕ, (a141057_S j n : ℚ_[p]) =
        ∑ u ∈ Finset.Icc 1 n, ((u : ℚ_[p]) * ((u : ℚ_[p]) - 1)) ^ j := by
      intro n; simp [a141057_S]
    rw [Int.cast_sub, Int.cast_sub, hS_cast (B + C), hS_cast B, hS_cast C,
      hunion, Finset.sum_union hdisj]
    ring
  rw [← mul_sub, hS_diff]
  exact a141057_prod_P_term_le p B C j hp5 hB hC hj.1

/- ### Section 6: Binomial and trinomial cube bounds -/

private lemma a141057_mul_choose_norm_le (p A B : ℕ) [Fact p.Prime] (hB : 1 ≤ B) (hBA : B ≤ A) :
    ‖(B : ℚ_[p])‖ * ‖(A.choose B : ℚ_[p])‖ ≤ ‖(A : ℚ_[p])‖ := by
  have hid : A * (A - 1).choose (B - 1) = A.choose B * B := by
    have := Nat.add_one_mul_choose_eq (A - 1) (B - 1)
    have hA : A - 1 + 1 = A := by omega
    have hB' : B - 1 + 1 = B := by omega
    rwa [hA, hB'] at this
  have hcast : (B : ℚ_[p]) * (A.choose B : ℚ_[p]) =
      (A : ℚ_[p]) * ((A - 1).choose (B - 1) : ℚ_[p]) := by
    exact_mod_cast (mul_comm B (A.choose B)).trans hid.symm
  rw [← norm_mul, hcast, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (a141057_norm_natCast_le_one p _)

private lemma a141057_choose_cube_sub_le (p A B : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hA : 1 ≤ A) (hBA : B ≤ A) :
    ‖((p * A).choose (p * B) : ℚ_[p]) ^ 3 - (A.choose B : ℚ_[p]) ^ 3‖ ≤
      (p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ ^ 3 := by
  by_cases hB0 : B = 0
  · subst hB0; simp; positivity
  by_cases hBA' : B = A
  · subst hBA'; simp; positivity
  set C : ℕ := A - B
  have hBC : B + C = A := Nat.add_sub_of_le hBA
  have hB1 : 1 ≤ B := by omega
  have hC1 : 1 ≤ C := by omega
  set X : ℚ_[p] := ((p * A).choose (p * B) : ℚ_[p])
  set Y : ℚ_[p] := (A.choose B : ℚ_[p])
  set U : ℚ_[p] := ∏ u ∈ Finset.Icc (C + 1) (B + C),
    ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p]))
  set V : ℚ_[p] := ∏ u ∈ Finset.Icc 1 B,
    ((a141057_P p u : ℚ_[p]) / ((p - 1).factorial : ℚ_[p]))
  have hP_norm : ∀ u : ℕ, 1 ≤ u → ‖(a141057_P p u : ℚ_[p])‖ = 1 := by
    intro u hu
    unfold a141057_P
    rw [Nat.cast_prod, norm_prod]
    refine Finset.prod_eq_one fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    refine Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr ?_)
    intro hd
    have hpu : p ≤ p * u := Nat.le_mul_of_pos_right p (by omega)
    have h1 : p ∣ p * u := dvd_mul_right p u
    have h2 : p ∣ r := by
      have hsub := Nat.dvd_sub h1 hd
      rwa [Nat.sub_sub_self (by omega)] at hsub
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
  have hfac_norm : ‖((p - 1).factorial : ℚ_[p])‖ = 1 := by
    refine Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr ?_)
    intro hd
    have := (hp.out.dvd_factorial).mp hd
    omega
  have hU_norm : ‖U‖ = 1 := by
    simp only [U, norm_prod, norm_div, hfac_norm, div_one]
    exact Finset.prod_eq_one fun u hu => hP_norm u (by have := (Finset.mem_Icc.mp hu).1; omega)
  have hV_norm : ‖V‖ = 1 := by
    simp only [V, norm_prod, norm_div, hfac_norm, div_one]
    exact Finset.prod_eq_one fun u hu => hP_norm u (Finset.mem_Icc.mp hu).1
  have hXV_YU : X * V = Y * U := by
    have hnat := a141057_choose_mul_prod p B C (by omega)
    have hcast : X * (∏ u ∈ Finset.Icc 1 B, (a141057_P p u : ℚ_[p])) =
        Y * (∏ u ∈ Finset.Icc (C + 1) (B + C), (a141057_P p u : ℚ_[p])) := by
      have h1 := congrArg (fun m : ℕ => (m : ℚ_[p])) hnat
      simpa only [X, Y, hBC, Nat.cast_mul, Nat.cast_prod] using h1
    have hU' : U = (∏ u ∈ Finset.Icc (C + 1) (B + C), (a141057_P p u : ℚ_[p])) /
        ((p - 1).factorial : ℚ_[p]) ^ B := by
      simp only [U, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
      congr 2; omega
    have hV' : V = (∏ u ∈ Finset.Icc 1 B, (a141057_P p u : ℚ_[p])) /
        ((p - 1).factorial : ℚ_[p]) ^ B := by
      simp only [V, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hU', hV', mul_div_assoc', mul_div_assoc', hcast]
  have hXY_norm : ‖X‖ = ‖Y‖ := by
    have := congrArg norm hXV_YU
    simpa [norm_mul, hU_norm, hV_norm] using this
  have hsub_norm : ‖X - Y‖ = ‖Y‖ * ‖U - V‖ := by
    have h1 : (X - Y) * V = Y * (U - V) := by linear_combination hXV_YU
    have h2 := congrArg norm h1
    simpa [norm_mul, hV_norm] using h2
  have hUV_le : ‖U - V‖ ≤ (p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ * ‖(B : ℚ_[p])‖ * ‖(C : ℚ_[p])‖ := by
    have h1 := a141057_prod_P_sub_le p B C hp5 hB1 hC1
    change ‖U - V‖ ≤ (p : ℝ) ^ (-3 : ℤ) * ‖((B + C : ℕ) : ℚ_[p])‖ * ‖(B : ℚ_[p])‖ * ‖(C : ℚ_[p])‖ at h1
    rwa [hBC] at h1
  have hBY : ‖(B : ℚ_[p])‖ * ‖Y‖ ≤ ‖(A : ℚ_[p])‖ := a141057_mul_choose_norm_le p A B hB1 hBA
  have hCY : ‖(C : ℚ_[p])‖ * ‖Y‖ ≤ ‖(A : ℚ_[p])‖ := by
    have hsym : A.choose B = A.choose C := (Nat.choose_symm hBA).symm
    simpa [Y, hsym] using a141057_mul_choose_norm_le p A C hC1 (by omega)
  have hY_le1 : ‖Y‖ ≤ 1 := a141057_norm_natCast_le_one p _
  have hquad : ‖X ^ 2 + X * Y + Y ^ 2‖ ≤ ‖Y‖ ^ 2 := by
    refine a141057_norm_add_le (a141057_norm_add_le ?_ ?_) ?_
    · rw [norm_pow, hXY_norm]
    · rw [norm_mul, hXY_norm, sq]
    · rw [norm_pow]
  have hcube : X ^ 3 - Y ^ 3 = (X - Y) * (X ^ 2 + X * Y + Y ^ 2) := by ring
  rw [hcube, norm_mul, hsub_norm]
  calc ‖Y‖ * ‖U - V‖ * ‖X ^ 2 + X * Y + Y ^ 2‖
      ≤ ‖Y‖ * ((p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ * ‖(B : ℚ_[p])‖ * ‖(C : ℚ_[p])‖) * ‖Y‖ ^ 2 := by
        gcongr
    _ = ‖Y‖ * ((p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖) * (‖(B : ℚ_[p])‖ * ‖Y‖) * (‖(C : ℚ_[p])‖ * ‖Y‖) := by
        ring
    _ ≤ 1 * ((p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖) * ‖(A : ℚ_[p])‖ * ‖(A : ℚ_[p])‖ := by
        gcongr
    _ = (p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ ^ 3 := by ring

private lemma a141057_trinomial_cube_sub_le (p A m j : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hA : 1 ≤ A) (hjm : j ≤ m) (hmA : m ≤ A) :
    ‖(((p * A).choose (p * m) * (p * m).choose (p * j) : ℕ) : ℚ_[p]) ^ 3 -
      (((A.choose m * m.choose j : ℕ) : ℚ_[p]) ^ 3)‖ ≤
      (p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ ^ 3 := by
  set X₁ : ℚ_[p] := ((p * A).choose (p * m) : ℚ_[p])
  set Y₁ : ℚ_[p] := (A.choose m : ℚ_[p])
  set X₂ : ℚ_[p] := ((p * m).choose (p * j) : ℚ_[p])
  set Y₂ : ℚ_[p] := (m.choose j : ℚ_[p])
  have hdecomp :
      (((p * A).choose (p * m) * (p * m).choose (p * j) : ℕ) : ℚ_[p]) ^ 3 -
        (((A.choose m * m.choose j : ℕ) : ℚ_[p]) ^ 3) =
      (X₁ ^ 3 - Y₁ ^ 3) * X₂ ^ 3 + Y₁ ^ 3 * (X₂ ^ 3 - Y₂ ^ 3) := by
    push_cast
    ring
  rw [hdecomp]
  refine a141057_norm_add_le ?_ ?_
  · rw [norm_mul, norm_pow]
    calc ‖X₁ ^ 3 - Y₁ ^ 3‖ * ‖X₂‖ ^ 3
        ≤ ((p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ ^ 3) * 1 ^ 3 := by
          gcongr
          · exact a141057_choose_cube_sub_le p A m hp5 hA hmA
          · exact a141057_norm_natCast_le_one p _
      _ = (p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ ^ 3 := by ring
  · by_cases hm0 : m = 0
    · have hj0 : j = 0 := by omega
      simp [X₂, Y₂, hm0, hj0]; positivity
    · have hm1 : 1 ≤ m := by omega
      rw [norm_mul, norm_pow]
      calc ‖Y₁‖ ^ 3 * ‖X₂ ^ 3 - Y₂ ^ 3‖
          ≤ ‖Y₁‖ ^ 3 * ((p : ℝ) ^ (-3 : ℤ) * ‖(m : ℚ_[p])‖ ^ 3) := by
            gcongr
            exact a141057_choose_cube_sub_le p m j hp5 hm1 hjm
        _ = (p : ℝ) ^ (-3 : ℤ) * (‖(m : ℚ_[p])‖ * ‖Y₁‖) ^ 3 := by ring
        _ ≤ (p : ℝ) ^ (-3 : ℤ) * ‖(A : ℚ_[p])‖ ^ 3 := by
            gcongr
            exact a141057_mul_choose_norm_le p A m hm1 hmA

private lemma a141057_trinomial_cube_nondiv_le (p N m j : ℕ) [hp : Fact p.Prime]
    (hjm : j ≤ m) (hmN : m ≤ N) (hnd : ¬ (p ∣ m ∧ p ∣ j)) :
    ‖(((N.choose m * m.choose j : ℕ) : ℚ_[p]) ^ 3)‖ ≤ ‖(N : ℚ_[p])‖ ^ 3 := by
  rw [norm_pow]
  gcongr
  by_cases hpm : p ∣ m
  · have hpj : ¬ p ∣ j := fun h => hnd ⟨hpm, h⟩
    have hj1 : 1 ≤ j := by
      by_contra h0; exact hpj (by simp [show j = 0 by omega])
    have hj_norm : ‖(j : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpj)
    rw [Nat.choose_mul hjm, Nat.cast_mul, norm_mul]
    have hNj : ‖(N.choose j : ℚ_[p])‖ ≤ ‖(N : ℚ_[p])‖ := by
      simpa [hj_norm] using a141057_mul_choose_norm_le p N j hj1 (hjm.trans hmN)
    calc ‖(N.choose j : ℚ_[p])‖ * ‖((N - j).choose (m - j) : ℚ_[p])‖
        ≤ ‖(N : ℚ_[p])‖ * 1 := mul_le_mul hNj (a141057_norm_natCast_le_one p _)
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖(N : ℚ_[p])‖ := mul_one _
  · have hm1 : 1 ≤ m := by
      by_contra h0; exact hpm (by simp [show m = 0 by omega])
    have hm_norm : ‖(m : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm)
    rw [Nat.cast_mul, norm_mul]
    have hNm : ‖(N.choose m : ℚ_[p])‖ ≤ ‖(N : ℚ_[p])‖ := by
      simpa [hm_norm] using a141057_mul_choose_norm_le p N m hm1 hmN
    calc ‖(N.choose m : ℚ_[p])‖ * ‖(m.choose j : ℚ_[p])‖
        ≤ ‖(N : ℚ_[p])‖ * 1 := mul_le_mul hNm (a141057_norm_natCast_le_one p _)
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖(N : ℚ_[p])‖ := mul_one _

/- ### Section 7: Proof of `OeisA141057.conjecture1` -/

private lemma a141057_a_eq (n : ℕ) :
    a n = ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), (n.choose m * m.choose j) ^ 3 := by
  change (∑ m ∈ Finset.range (n + 1), (n.choose m ^ 3) * ∑ j ∈ Finset.range (m + 1), (m.choose j ^ 3)) = _
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem conjecture1 (p k n : ℕ) (hp : p.Prime) (h_p_ge_5 : 5 ≤ p) (h_k_pos : 1 ≤ k)
    (h_n_pos : 1 ≤ n) :
    (a (n * p ^ k) : ℤ) ≡ a (n * p ^ (k - 1)) [ZMOD (p ^ (3 * k))] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.modEq_iff_dvd]
  have hdvd : ((p : ℤ) ^ (3 * k)) ∣ ((a (n * p ^ k) : ℤ) - (a (n * p ^ (k - 1)) : ℤ)) := by
    rw [← Padic.norm_int_le_pow_iff_dvd]
    set N' : ℕ := n * p ^ (k - 1)
    have hN'_pos : 1 ≤ N' := Nat.mul_pos h_n_pos (pow_pos hp.pos _)
    have hN_eq : n * p ^ k = p * N' := by
      simp only [N']
      have hk : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk, pow_succ]
      ring
    have hN'_norm : ‖(N' : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) := by
      simp only [N', Nat.cast_mul, Nat.cast_pow, norm_mul, Padic.norm_p_pow]
      exact mul_le_of_le_one_left (by positivity) (a141057_norm_natCast_le_one p n)
    have hN_norm : ‖((p * N' : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      rw [← hN_eq, Nat.cast_mul, Nat.cast_pow, norm_mul, Padic.norm_p_pow]
      exact mul_le_of_le_one_left (by positivity) (a141057_norm_natCast_le_one p n)
    have hN'_cube : (p : ℝ) ^ (-3 : ℤ) * ‖(N' : ℚ_[p])‖ ^ 3 ≤ (p : ℝ) ^ (-((3 * k : ℕ) : ℤ)) := by
      calc (p : ℝ) ^ (-3 : ℤ) * ‖(N' : ℚ_[p])‖ ^ 3
          ≤ (p : ℝ) ^ (-3 : ℤ) * ((p : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) ^ 3 := by gcongr
        _ = (p : ℝ) ^ (-((3 * k : ℕ) : ℤ)) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (ne_of_gt hp_pos)]
            congr 1; omega
    have hN_cube : ‖((p * N' : ℕ) : ℚ_[p])‖ ^ 3 ≤ (p : ℝ) ^ (-((3 * k : ℕ) : ℤ)) := by
      calc ‖((p * N' : ℕ) : ℚ_[p])‖ ^ 3
          ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ 3 := by gcongr
        _ = (p : ℝ) ^ (-((3 * k : ℕ) : ℤ)) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    let Sbig : Finset ((_ : ℕ) × ℕ) :=
      (Finset.range (p * N' + 1)).sigma fun m => Finset.range (m + 1)
    let Ssmall : Finset ((_ : ℕ) × ℕ) :=
      (Finset.range (N' + 1)).sigma fun m => Finset.range (m + 1)
    let fbig : ((_ : ℕ) × ℕ) → ℚ_[p] := fun x =>
      (((p * N').choose x.1 * x.1.choose x.2 : ℕ) : ℚ_[p]) ^ 3
    let fsmall : ((_ : ℕ) × ℕ) → ℚ_[p] := fun x =>
      ((N'.choose x.1 * x.1.choose x.2 : ℕ) : ℚ_[p]) ^ 3
    have ha_big : ((a (n * p ^ k) : ℤ) : ℚ_[p]) = ∑ x ∈ Sbig, fbig x := by
      rw [Int.cast_natCast, hN_eq, a141057_a_eq, Nat.cast_sum]
      simp only [Sbig, fbig, Finset.sum_sigma, Nat.cast_sum, Nat.cast_pow]
    have ha_small : ((a (n * p ^ (k - 1)) : ℤ) : ℚ_[p]) = ∑ x ∈ Ssmall, fsmall x := by
      change ((a N' : ℤ) : ℚ_[p]) = _
      rw [Int.cast_natCast, a141057_a_eq, Nat.cast_sum]
      simp only [Ssmall, fsmall, Finset.sum_sigma, Nat.cast_sum, Nat.cast_pow]
    rw [Int.cast_sub, ha_big, ha_small]
    rw [← Finset.sum_filter_add_sum_filter_not Sbig (fun x => p ∣ x.1 ∧ p ∣ x.2)]
    have hdiv_reindex :
        ∑ x ∈ Sbig.filter (fun x => p ∣ x.1 ∧ p ∣ x.2), fbig x =
          ∑ y ∈ Ssmall, fbig ⟨p * y.1, p * y.2⟩ := by
      refine (Finset.sum_bij (fun y _ => (⟨p * y.1, p * y.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_).symm
      · intro y hy
        simp only [Ssmall, Sbig, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hy ⊢
        refine ⟨⟨?_, ?_⟩, dvd_mul_right p y.1, dvd_mul_right p y.2⟩
        · have : p * y.1 ≤ p * N' := Nat.mul_le_mul_left p (by omega)
          omega
        · have : p * y.2 ≤ p * y.1 := Nat.mul_le_mul_left p (by omega)
          omega
      · intro y₁ _ y₂ _ heq
        have h1 : p * y₁.1 = p * y₂.1 := congrArg Sigma.fst heq
        have h2 : p * y₁.2 = p * y₂.2 := congrArg Sigma.snd heq
        exact Sigma.ext (Nat.eq_of_mul_eq_mul_left hp.pos h1)
          (heq_of_eq (Nat.eq_of_mul_eq_mul_left hp.pos h2))
      · intro x hx
        simp only [Sbig, Ssmall, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx ⊢
        rcases hx with ⟨⟨hx1, hx2⟩, ⟨m', hm'⟩, ⟨j', hj'⟩⟩
        refine ⟨⟨m', j'⟩, ⟨?_, ?_⟩, ?_⟩
        · dsimp only
          have : p * m' ≤ p * N' := by omega
          have := Nat.le_of_mul_le_mul_left this hp.pos
          omega
        · dsimp only
          have : p * j' ≤ p * m' := by omega
          have := Nat.le_of_mul_le_mul_left this hp.pos
          omega
        · exact Sigma.ext hm'.symm (heq_of_eq hj'.symm)
      · intro _ _; rfl
    rw [hdiv_reindex, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine a141057_norm_add_le ?_ ?_
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y hy => ?_
      simp only [Ssmall, Finset.mem_sigma, Finset.mem_range] at hy
      exact (a141057_trinomial_cube_sub_le p N' y.1 y.2 h_p_ge_5 hN'_pos (by omega) (by omega)).trans
        hN'_cube
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
      simp only [Sbig, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
      exact (a141057_trinomial_cube_nondiv_le p (p * N') x.1 x.2 (by omega) (by omega) hx.2).trans
        hN_cube
  simpa [Int.dvd_neg] using dvd_neg.mpr hdvd

end OpenProofs.OeisA141057
