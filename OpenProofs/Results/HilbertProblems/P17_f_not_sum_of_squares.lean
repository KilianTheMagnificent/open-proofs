import FormalConjectures.HilbertProblems.«17»

/-!
# `Hilbert17.f_not_sum_of_squares`

Upstream: `Hilbert17.f_not_sum_of_squares` (category textbook), `FormalConjectures/HilbertProblems/17.lean` line 73.
Proof idea: Suppose the Motzkin polynomial `f = X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1`
equals `∑ i, (S i) ^ 2`. A single univariate degree bound shows that if `q = ∑ i, (p i) ^ 2` in
`Polynomial ℝ` has `q.natDegree ≤ 2 * k`, then every `(p i).natDegree ≤ k` (otherwise the
`2 * d`-th coefficient for `d = max natDegree > k` is a positive sum of squares). Specializing
`X 1 ↦ 0` and `X 0 ↦ 0` sends `f ↦ 1`, forcing every `(S i).coeff (k, 0) = 0` and
`(S i).coeff (0, k) = 0` for `k ≥ 1`. Specializing `X 0 ↦ X, X 1 ↦ c * X` sends `f` to a
polynomial of degree `≤ 6`, so the degree-4 coefficient vanishes for `c = 1` and `c = -1`;
averaging the two equations forces `(S i).coeff (2, 2) = 0`. In the antidiagonal expansion of
`((S i) ^ 2).coeff (2, 2)`, every off-diagonal pair hits one of these zero coefficients, leaving
`-3 = f.coeff (2, 2) = ∑ i, ((S i).coeff (1, 1)) ^ 2 ≥ 0`, contradiction.
-/

open Real MvPolynomial
open Hilbert17

namespace OpenProofs.Hilbert17

private lemma natDegree_le_of_sum_sq_eq {n k : ℕ} {p : Fin n → Polynomial ℝ}
    {q : Polynomial ℝ} (hq : q.natDegree ≤ 2 * k) (h : q = ∑ i, p i ^ 2) :
    ∀ i, (p i).natDegree ≤ k := by
  intro i
  by_contra hlt
  rw [not_le] at hlt
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  set d : ℕ := Finset.univ.sup (fun j => (p j).natDegree)
  have hkd : k < d :=
    lt_of_lt_of_le hlt (Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => (p j).natDegree)
  have hd_eq : d = (p i₀).natDegree := hi₀
  have hq0 : q.coeff (2 * d) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsq : ∀ j : Fin n, (p j ^ 2).coeff (2 * d) = ((p j).coeff d) ^ 2 := by
    intro j
    have hjd : (p j).natDegree ≤ d :=
      Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ j)
    rw [sq, sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d, d)]
    · intro x hx hxne
      have hx' : x.1 + x.2 = 2 * d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rcases lt_or_ge d x.1 with h1 | h1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hjd h1), zero_mul]
      · have h2 : d < x.2 := by
          by_contra h2
          exact hxne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hjd h2), mul_zero]
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega : d + d = 2 * d)) hmem
  have hsum0 : ∑ j : Fin n, ((p j).coeff d) ^ 2 = 0 := by
    have h1 := congrArg (fun r => r.coeff (2 * d)) h
    rw [hq0, Polynomial.finsetSum_coeff] at h1
    simpa only [hsq] using h1.symm
  have hzero : ((p i₀).coeff d) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i₀ (Finset.mem_univ i₀)
  have hc0 : (p i₀).coeff d = 0 := sq_eq_zero_iff.mp hzero
  have hp0 : p i₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd_eq
    omega
  have hlead : (p i₀).coeff d ≠ 0 := by
    rw [hd_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  exact hlead hc0

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mon_eq_iff {a b c d : ℕ} : mon a b = mon c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa [mon] using congrArg (fun g : Fin 2 →₀ ℕ => g 0) h,
           by simpa [mon] using congrArg (fun g : Fin 2 →₀ ℕ => g 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma eq_mon (m : Fin 2 →₀ ℕ) : m = mon (m 0) (m 1) := by
  ext i
  fin_cases i <;> simp [mon]

private lemma mon_add (a b c d : ℕ) : mon a b + mon c d = mon (a + c) (b + d) := by
  ext i
  fin_cases i <;> simp [mon]

private lemma eval_x0_coeff (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (0 : Polynomial ℝ)] P).coeff k =
      P.coeff (mon k 0) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hm1 : m 1 = 0
    · rw [hm1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
      have hm_eq : m = mon (m 0) 0 := by rw [← hm1]; exact eq_mon m
      by_cases hk : m 0 = k
      · rw [hk, if_pos rfl, if_pos (by rw [hm_eq, hk])]
      · have hne : m ≠ mon k 0 := by
          rw [hm_eq]
          intro h
          exact hk (mon_eq_iff.mp h).1
        rw [if_neg (Ne.symm hk), if_neg hne]
    · rw [zero_pow hm1, mul_zero, mul_zero, Polynomial.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : m ≠ mon k 0 := by
        intro h
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
        simp [mon] at this
        exact hm1 this
      rw [if_neg hne]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, ihp, ihq, MvPolynomial.coeff_add]

private lemma eval_x1_coeff (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    (MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial ℝ), Polynomial.X] P).coeff k =
      P.coeff (mon 0 k) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hm0 : m 0 = 0
    · rw [hm0, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
      have hm_eq : m = mon 0 (m 1) := by rw [← hm0]; exact eq_mon m
      by_cases hk : m 1 = k
      · rw [hk, if_pos rfl, if_pos (by rw [hm_eq, hk])]
      · have hne : m ≠ mon 0 k := by
          rw [hm_eq]
          intro h
          exact hk (mon_eq_iff.mp h).2
        rw [if_neg (Ne.symm hk), if_neg hne]
    · rw [zero_pow hm0, zero_mul, mul_zero, Polynomial.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : m ≠ mon 0 k := by
        intro h
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
        simp [mon] at this
        exact hm0 this
      rw [if_neg hne]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, ihp, ihq, MvPolynomial.coeff_add]

private lemma eval_diag_coeff_four (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C c * Polynomial.X] P).coeff 4 =
      P.coeff (mon 4 0) + P.coeff (mon 3 1) * c + P.coeff (mon 2 2) * c ^ 2 +
        P.coeff (mon 1 3) * c ^ 3 + P.coeff (mon 0 4) * c ^ 4 := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpoly : Polynomial.C a * (Polynomial.X ^ m 0 * (Polynomial.C c * Polynomial.X) ^ m 1) =
        Polynomial.C (a * c ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [mul_pow, ← map_pow, map_mul, pow_add]
      ring
    rw [hpoly, Polynomial.coeff_C_mul_X_pow]
    by_cases hsum : m 0 + m 1 = 4
    · have h0 : m 0 ≤ 4 := by omega
      set k := m 0
      have hm1 : m 1 = 4 - k := by omega
      have hm_eq : m = mon k (4 - k) := by rw [eq_mon m, hm1]
      rw [if_pos hsum.symm, hm1, hm_eq]
      interval_cases k <;> simp only [MvPolynomial.coeff_monomial, mon_eq_iff] <;> norm_num <;> ring
    · rw [if_neg (Ne.symm hsum)]
      have hm_eq : m = mon (m 0) (m 1) := eq_mon m
      have hne : ∀ u v, u + v = 4 → m ≠ mon u v := by
        intro u v huv h
        rw [hm_eq, mon_eq_iff] at h
        omega
      simp only [MvPolynomial.coeff_monomial, hne 4 0 rfl, hne 3 1 rfl, hne 2 2 rfl,
        hne 1 3 rfl, hne 0 4 rfl, if_false]
      ring
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, ihp, ihq]
    simp only [MvPolynomial.coeff_add]
    ring

private lemma coeff_f_mon_2_2 : f.coeff (mon 2 2) = -3 := by
  have h1 : (X 0 ^ 4 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (mon 4 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, mon]
  have h2 : (X 0 ^ 2 * X 1 ^ 4 : MvPolynomial (Fin 2) ℝ) = monomial (mon 2 4) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, mon]
  have h3 : (3 * X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = monomial (mon 2 2) 3 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin 2) ℝ) 3, mul_assoc,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one, mon]
  have h4 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (mon 0 0) 1 := by
    rw [mon, Finsupp.single_zero, Finsupp.single_zero, add_zero, MvPolynomial.monomial_zero',
      map_one]
  unfold f
  rw [h1, h2, h3, h4]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
    mon_eq_iff]
  norm_num

theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  rintro ⟨n, -, S, hS⟩
  have hX0_zero : ∀ (i : Fin n) (k : ℕ), 1 ≤ k → (S i).coeff (mon k 0) = 0 := by
    let φ := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (0 : Polynomial ℝ)]
    have hφf : φ f = 1 := by
      simp [φ, f, map_add, map_sub, map_mul, map_pow]
    have hsum : (1 : Polynomial ℝ) = ∑ i, (φ (S i)) ^ 2 := by
      rw [← hφf, hS, map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_pow φ (S i) 2)
    have hdeg := natDegree_le_of_sum_sq_eq (k := 0) (by simp) hsum
    intro i k hk
    rw [← eval_x0_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i) hk)
  have hX1_zero : ∀ (i : Fin n) (k : ℕ), 1 ≤ k → (S i).coeff (mon 0 k) = 0 := by
    let ψ := MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial ℝ), Polynomial.X]
    have hψf : ψ f = 1 := by
      simp [ψ, f, map_add, map_sub, map_mul, map_pow]
    have hsum : (1 : Polynomial ℝ) = ∑ i, (ψ (S i)) ^ 2 := by
      rw [← hψf, hS, map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_pow ψ (S i) 2)
    have hdeg := natDegree_le_of_sum_sq_eq (k := 0) (by simp) hsum
    intro i k hk
    rw [← eval_x1_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i) hk)
  have hdiag : ∀ (c : ℝ) (i : Fin n),
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C c * Polynomial.X] (S i)).coeff 4 = 0 := by
    intro c
    let θ := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C c * Polynomial.X]
    have hθf : θ f = Polynomial.C (c ^ 2 + c ^ 4) * Polynomial.X ^ 6 -
        Polynomial.C (3 * c ^ 2) * Polynomial.X ^ 4 + 1 := by
      simp only [θ, f, Fin.isValue, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hdegf : (θ f).natDegree ≤ 2 * 3 := by
      rw [hθf]
      have h1 : (Polynomial.C (c ^ 2 + c ^ 4) * Polynomial.X ^ 6).natDegree ≤ 6 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h2 : (Polynomial.C (3 * c ^ 2) * Polynomial.X ^ 4).natDegree ≤ 6 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h3 : (1 : Polynomial ℝ).natDegree ≤ 6 := by simp
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)
    have hsum : θ f = ∑ i, (θ (S i)) ^ 2 := by
      rw [hS, map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_pow θ (S i) 2)
    have hdeg := natDegree_le_of_sum_sq_eq hdegf hsum
    intro i
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i) (by norm_num))
  have h22_zero : ∀ i : Fin n, (S i).coeff (mon 2 2) = 0 := by
    intro i
    have hpos := hdiag 1 i
    have hneg := hdiag (-1) i
    rw [eval_diag_coeff_four] at hpos hneg
    have h40 := hX0_zero i 4 (by norm_num)
    have h04 := hX1_zero i 4 (by norm_num)
    rw [h40, h04] at hpos hneg
    linarith
  have hsq22 : ∀ i : Fin n, (S i ^ 2).coeff (mon 2 2) = ((S i).coeff (mon 1 1)) ^ 2 := by
    intro i
    rw [sq, sq, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (mon 1 1, mon 1 1)]
    · intro x hx hxne
      have hx' : x.1 + x.2 = mon 2 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h0 : x.1 0 + x.2 0 = 2 := by
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hx'
        simpa [mon] using this
      have h1 : x.1 1 + x.2 1 = 2 := by
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hx'
        simpa [mon] using this
      have hx1 : x.1 = mon (x.1 0) (x.1 1) := eq_mon x.1
      have hx2 : x.2 = mon (x.2 0) (x.2 1) := eq_mon x.2
      set a := x.1 0
      set b := x.1 1
      have ha : a ≤ 2 := by omega
      have hb : b ≤ 2 := by omega
      interval_cases a <;> interval_cases b
      · have hx2' : x.2 = mon 2 2 := by
          rw [hx2, show x.2 0 = 2 by omega, show x.2 1 = 2 by omega]
        rw [hx2', h22_zero i, mul_zero]
      · rw [hx1, hX1_zero i 1 (by norm_num), zero_mul]
      · rw [hx1, hX1_zero i 2 (by norm_num), zero_mul]
      · rw [hx1, hX0_zero i 1 (by norm_num), zero_mul]
      · exfalso
        exact hxne (Prod.ext hx1
          (by rw [hx2, show x.2 0 = 1 by omega, show x.2 1 = 1 by omega]))
      · have hx2' : x.2 = mon 1 0 := by
          rw [hx2, show x.2 0 = 1 by omega, show x.2 1 = 0 by omega]
        rw [hx2', hX0_zero i 1 (by norm_num), mul_zero]
      · rw [hx1, hX0_zero i 2 (by norm_num), zero_mul]
      · have hx2' : x.2 = mon 0 1 := by
          rw [hx2, show x.2 0 = 0 by omega, show x.2 1 = 1 by omega]
        rw [hx2', hX1_zero i 1 (by norm_num), mul_zero]
      · rw [hx1, h22_zero i, zero_mul]
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (mon_add 1 1 1 1)) hmem
  have hfinal := congrArg (fun P => P.coeff (mon 2 2)) hS
  rw [coeff_f_mon_2_2, MvPolynomial.coeff_sum] at hfinal
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin n, (S i ^ 2).coeff (mon 2 2) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    rw [hsq22 i]
    exact sq_nonneg _
  linarith

end OpenProofs.Hilbert17
