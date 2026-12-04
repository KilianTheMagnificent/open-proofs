import OpenProofs.Lib.Chi4DivisorSum
import OpenProofs.Lib.ChebyshevExplicit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Explicit Upper Bound on `ψ₁(x) = ∑_{q ≤ x} (1 + χ₄(q)) Λ(q)`

Using the exact Dirichlet-convolution identity from `OpenProofs.Lib.Chi4DivisorSum`
(`∑_{m=1}^n r(m) log m = ∑_{q=1}^n Λ(q) (1 + χ₄(q)) R(n / q)`), the Chebyshev-style combination
`L(n) = T₁(n) - T₁(n/2) - 2 T₁(n/5) - T₁(n/15) - T₁(n/30)`, a verified finite check of the
resulting kernel `F(u)` for `1 ≤ u ≤ 4000`, and strong induction with `x^(4/5)` error control
(anchored for `n ≤ 143743` by the trivial bound `ψ₁(n) ≤ 2 ψ(n) ≤ 2.26 n`), we prove:

  `∀ n : ℕ, psi1 (n : ℝ) ≤ (133 / 100 : ℝ) * (n : ℝ) + 10 * (n : ℝ) ^ (4 / 5 : ℝ)`.
-/

open Finset Real ArithmeticFunction
open scoped Nat
open OpenProofs.Lib.Chi4DivisorSum (chi4 chi4Int r R R_zero R_eq_sum_div
  one_add_chi4_nonneg one_add_chi4_le_two chi4_eq_zero_of_even
  sum_r_mul_log abs_R_sub_pi_div_four_le sum_chi4Int_Icc sum_inv_sqrt_le
  sum_inv_le_log_add_one sum_r_mul_log_sub_pi_div_four_le)
open OpenProofs.Lib.ChebyshevExplicit (logFacReal logFacReal_eq_log_factorial
  logFacReal_ge logFacReal_le psi_le_113_mul)

namespace OpenProofs.Lib.Chi4PsiUpper

/-! ## Section 1: Basic properties of `psi1` -/

/-- Weighted Chebyshev function `ψ₁(x) = ∑_{q=1}^{⌊x⌋} (1 + χ₄(q)) Λ(q)`. -/
noncomputable def psi1 (x : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊x⌋₊, (1 + chi4 q) * Λ q

lemma psi1_nat (n : ℕ) : psi1 (n : ℝ) = ∑ q ∈ Icc 1 n, (1 + chi4 q) * Λ q := by
  simp [psi1]

lemma psi1_nonneg (x : ℝ) : 0 ≤ psi1 x := by
  unfold psi1
  exact Finset.sum_nonneg fun q _ =>
    mul_nonneg (one_add_chi4_nonneg q) ArithmeticFunction.vonMangoldt_nonneg

lemma psi1_mono {x y : ℝ} (hxy : x ≤ y) : psi1 x ≤ psi1 y := by
  unfold psi1
  exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun q _ _ => mul_nonneg (one_add_chi4_nonneg q) ArithmeticFunction.vonMangoldt_nonneg

lemma psi1_le_226_mul {x : ℝ} (hx : 0 ≤ x) : psi1 x ≤ (226 / 100 : ℝ) * x := by
  have h1 : psi1 x ≤ 2 * Chebyshev.psi x := by
    unfold psi1 Chebyshev.psi
    rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    exact mul_le_mul_of_nonneg_right (one_add_chi4_le_two q) ArithmeticFunction.vonMangoldt_nonneg
  have h2 := psi_le_113_mul hx
  linarith

/-! ## Section 2: Lower bound on `∑ r(m) log m - (π / 4) log (n !)` -/

/-- Matching lower bound to `Chi4DivisorSum.sum_r_mul_log_sub_pi_div_four_le`. -/
lemma sum_r_mul_log_sub_pi_div_four_ge (n : ℕ) (hn : 1 ≤ n) :
    (π / 4) * Real.log ((n ! : ℕ) : ℝ) - ∑ m ∈ Icc 1 n, r m * Real.log (m : ℝ) ≤
      ((85 / 100 : ℝ) * √(n : ℝ) + 1) * Real.log (n : ℝ) +
        (17 / 10 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) + 1 := by
  have hlogfac : Real.log ((n ! : ℕ) : ℝ) = ∑ m ∈ Icc 1 n, Real.log (m : ℝ) := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← ih, Nat.factorial_succ,
        Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
  rw [hlogfac, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let D : ℕ → ℝ := fun m => (π / 4) * (m : ℝ) - R m
  have hDstep : ∀ m : ℕ, 1 ≤ m → π / 4 - r m = D m - D (m - 1) := by
    intro m hm
    dsimp [D]
    unfold R
    rcases m with _ | k
    · omega
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  have hsbp : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Icc 1 N, ((π / 4) * Real.log (m : ℝ) - r m * Real.log (m : ℝ)) =
        D N * Real.log (N : ℝ) -
          ∑ m ∈ Icc 1 (N - 1), D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      have hIcc : Icc 1 (k + 1 - 1) = Icc 1 (k - 1) ∪ {k} := by
        ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
      have hdisj : Disjoint (Icc 1 (k - 1)) {k} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_Icc, mem_singleton] at hx1 hx2; omega
      rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton]
      have hst := hDstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hst
      have hterm : (π / 4) * Real.log ((k + 1 : ℕ) : ℝ) - r (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) =
          (D (k + 1) - D k) * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← hst]; ring
      rw [hterm]
      ring
  rw [hsbp n hn]
  have hDn : D n ≤ (85 / 100 : ℝ) * √(n : ℝ) + 1 := by
    dsimp [D]
    linarith [(abs_le.mp (abs_R_sub_pi_div_four_le n hn)).1]
  have hterm1 : D n * Real.log (n : ℝ) ≤ ((85 / 100 : ℝ) * √(n : ℝ) + 1) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hDn (Real.log_natCast_nonneg n)
  have hterm2 : - ∑ m ∈ Icc 1 (n - 1), D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
      (17 / 10 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) + 1 := by
    rw [← Finset.sum_neg_distrib]
    have hsum_le : ∑ m ∈ Icc 1 (n - 1), -(D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) ≤
        ∑ m ∈ Icc 1 (n - 1), ((85 / 100 : ℝ) * (1 / √(m : ℝ)) + 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hDm : -D m ≤ (85 / 100 : ℝ) * √(m : ℝ) + 1 := by
        dsimp [D]
        linarith [(abs_le.mp (abs_R_sub_pi_div_four_le m hm1)).2]
      have hlog_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have := Real.log_le_log hm_pos
          (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        linarith
      have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos
          (div_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hm_pos)
        rw [Real.log_div (by positivity) hm_pos.ne'] at h1
        have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
          push_cast; field_simp [hm_pos.ne']; ring
        linarith
      have hmul1 : -(D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) ≤
          ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (1 / (m : ℝ)) := by
        calc -(D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)))
            = (-D m) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by ring
          _ ≤ ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hDm hlog_nonneg
          _ ≤ ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsq : √(m : ℝ) * (1 / (m : ℝ)) = 1 / √(m : ℝ) := by
        have hsm : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
        field_simp [hm_pos.ne', hsm.ne']
        exact Real.sq_sqrt hm_pos.le
      linarith [show ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (1 / (m : ℝ)) =
        (85 / 100 : ℝ) * (√(m : ℝ) * (1 / (m : ℝ))) + 1 / (m : ℝ) by ring, hsq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hsqrt_sum : ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / √(m : ℝ) ≤ 2 * √(n : ℝ) :=
      (sum_inv_sqrt_le (n - 1)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)) (by norm_num))
    have hinv_sum : ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · exact (sum_inv_le_log_add_one (n - 1) (by omega)).trans (by
          have := Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
            (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))
          linarith)
    linarith
  linarith

/-! ## Section 3: Fast exact evaluator for `R(m)` and finite check of `F(u)` on `1 ≤ u ≤ 4000` -/

/-- Pure `ℕ` sum of paired floors `∑_{j=0}^{k-1} (m/(4j+1) - m/(4j+3))`. -/
def rPairNat (m k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun t ih => ih + (m / (4 * t + 1) - m / (4 * t + 3))) k

/-- Pure `ℕ` tail hyperbola sum `∑_{b=1}^{B} ∑_{a=4k+1}^{m/b} χ₄(a)` (valid when `B ≤ m / (4k)`). -/
def chi4TailNat (m B : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun b ih =>
      let r4 := (m / (b + 1)) % 4
      let t : ℕ := if r4 == 1 || r4 == 2 then 1 else 0
      ih + t) B

/-- Adaptive hyperbola split parameter `k` for `m ≤ 4096`. -/
def splitK (m : ℕ) : ℕ :=
  if m < 64 then 2 else if m < 256 then 4 else if m < 1024 then 8 else 16

/-- Fast exact natural-number value of `R(m)` using pure `ℕ` arithmetic. -/
def RNatFast (m : ℕ) : ℕ :=
  let k := splitK m
  rPairNat m k + chi4TailNat m (m / (4 * k))

lemma rPairNat_eq (m k : ℕ) :
    (rPairNat m k : ℝ) =
      ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) := by
  induction k with
  | zero => simp [rPairNat]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [rPairNat, Nat.cast_add]
    congr 1
    have hle : m / (4 * t + 3) ≤ m / (4 * t + 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    rw [Nat.cast_sub hle]

lemma sum_chi4Int_shifted_eq (k N : ℕ) :
    ∑ a ∈ Icc (4 * k + 1) N, chi4Int a =
      if N ≤ 4 * k then 0 else if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  by_cases hN : N ≤ 4 * k
  · rw [if_pos hN, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rw [if_neg hN]
    have hsplit : Icc 1 N = Icc 1 (4 * k) ∪ Icc (4 * k + 1) N := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (4 * k)) (Icc (4 * k + 1) N) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hsum : ∑ a ∈ Icc 1 N, chi4Int a =
        ∑ a ∈ Icc 1 (4 * k), chi4Int a + ∑ a ∈ Icc (4 * k + 1) N, chi4Int a := by
      rw [hsplit, Finset.sum_union hdisj]
    have h4k : ∑ a ∈ Icc 1 (4 * k), chi4Int a = 0 := by
      rw [sum_chi4Int_Icc]
      have : (4 * k) % 4 = 0 := by omega
      simp [this]
    rw [h4k, zero_add] at hsum
    rw [← hsum, sum_chi4Int_Icc]

lemma chi4TailNat_eq (m k B : ℕ) (hB : B ≤ m / (4 * k)) (hk : 1 ≤ k) :
    (chi4TailNat m B : ℝ) =
      ∑ b ∈ Icc 1 B, ∑ a ∈ Icc (4 * k + 1) (m / b), chi4 a := by
  induction B with
  | zero => simp [chi4TailNat]
  | succ t ih =>
    have iht := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), ← iht]
    simp only [chi4TailNat, Nat.cast_add]
    congr 1
    have hsh := sum_chi4Int_shifted_eq k (m / (t + 1))
    have hcast : ∑ a ∈ Icc (4 * k + 1) (m / (t + 1)), chi4 a =
        ((∑ a ∈ Icc (4 * k + 1) (m / (t + 1)), chi4Int a : ℤ) : ℝ) := by
      unfold chi4; push_cast; rfl
    rw [hcast, hsh]
    have hge : 4 * k ≤ m / (t + 1) := by
      have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)).mp hB
      exact (Nat.le_div_iff_mul_le (by omega : 0 < t + 1)).mpr (by linarith [Nat.mul_comm (t + 1) (4 * k)])
    by_cases heq : m / (t + 1) = 4 * k
    · simp [heq]
    · have hnotle : ¬ m / (t + 1) ≤ 4 * k := by omega
      rw [if_neg hnotle]
      by_cases h12 : (m / (t + 1)) % 4 = 1 ∨ (m / (t + 1)) % 4 = 2
      · have hbool : ((m / (t + 1)) % 4 == 1 || (m / (t + 1)) % 4 == 2) = true := by
          rcases h12 with h1 | h2
          · simp [h1]
          · simp [h2]
        simp [h12, hbool]
      · have hbool : ((m / (t + 1)) % 4 == 1 || (m / (t + 1)) % 4 == 2) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; push Not at h12; exact h12
        simp [h12, hbool]

private lemma sum_Icc_four_mul_chi4 (m k : ℕ) :
    ∑ a ∈ Icc 1 (4 * k), chi4 a * ((m / a : ℕ) : ℝ) =
      ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsp : Icc 1 (4 * (t + 1)) =
        Icc 1 (4 * t) ∪ {4 * t + 1, 4 * t + 2, 4 * t + 3, 4 * t + 4} := by
      ext x; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    have hdj : Disjoint (Icc 1 (4 * t)) {4 * t + 1, 4 * t + 2, 4 * t + 3, 4 * t + 4} := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [mem_Icc, mem_insert, mem_singleton] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj]
    have hne1 : 4 * t + 1 ≠ 4 * t + 2 ∧ 4 * t + 1 ≠ 4 * t + 3 ∧ 4 * t + 1 ≠ 4 * t + 4 := by omega
    have hne2 : 4 * t + 2 ≠ 4 * t + 3 ∧ 4 * t + 2 ≠ 4 * t + 4 := by omega
    have hne3 : 4 * t + 3 ≠ 4 * t + 4 := by omega
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne1.1, hne1.2.1,
      hne1.2.2, hne2.1, hne2.2, hne3, or_self, not_false_eq_true, Finset.sum_singleton]
    have hc1 : chi4 (4 * t + 1) = 1 := by
      unfold chi4 chi4Int; simp [show (4 * t + 1) % 4 = 1 by omega]
    have hc2 : chi4 (4 * t + 2) = 0 := chi4_eq_zero_of_even (by omega)
    have hc3 : chi4 (4 * t + 3) = -1 := by
      unfold chi4 chi4Int; rw [if_neg (by omega), if_pos (by omega)]; norm_num
    have hc4 : chi4 (4 * t + 4) = 0 := chi4_eq_zero_of_even (by omega)
    rw [hc1, hc2, hc3, hc4]
    ring

lemma R_eq_hyperbola (m k : ℕ) (hk : 1 ≤ k) :
    R m = ((rPairNat m k + chi4TailNat m (m / (4 * k)) : ℕ) : ℝ) := by
  let S : Finset (ℕ × ℕ) := (Icc 1 m ×ˢ Icc 1 m).filter (fun p => p.1 * p.2 ≤ m)
  let S1 : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ 4 * k)
  let S2 : Finset (ℕ × ℕ) := S.filter (fun p => ¬ p.1 ≤ 4 * k)
  have hR_S : R m = ∑ p ∈ S, chi4 p.1 := by
    rw [R_eq_sum_div]
    have hcard : ∀ d ∈ Icc 1 m, chi4 d * ((m / d : ℕ) : ℝ) = ∑ _q ∈ Icc 1 (m / d), chi4 d :=
      fun d _ => by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hcard, Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
    · intro ⟨d, q⟩ ha
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hd1, hdm⟩, ⟨hq1, hqm⟩⟩ := ha
      have hdq : d * q ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hqm
        linarith [Nat.mul_comm q d]
      have hqm' : q ≤ m := (Nat.le_mul_of_pos_left q (by omega : 0 < d)).trans hdq
      simp only [S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hd1, hdm⟩, ⟨hq1, hqm'⟩⟩, hdq⟩
    · intro ⟨d₁, q₁⟩ _ ⟨d₂, q₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl
    · intro ⟨d, q⟩ hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨hd1, hdm⟩, ⟨hq1, _⟩⟩, hdq⟩ := hp
      refine ⟨⟨d, q⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨hd1, hdm⟩, ⟨hq1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
        (by rw [Nat.mul_comm]; exact hdq)⟩⟩
    · intro ⟨_, _⟩ _; rfl
  have hS_split : ∑ p ∈ S, chi4 p.1 = ∑ p ∈ S1, chi4 p.1 + ∑ p ∈ S2, chi4 p.1 :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 ≤ 4 * k) (fun p => chi4 p.1)).symm
  have hS1_eq : ∑ p ∈ S1, chi4 p.1 =
      ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) := by
    have h1 : ∑ p ∈ S1, chi4 p.1 = ∑ a ∈ Icc 1 (4 * k), chi4 a * ((m / a : ℕ) : ℝ) := by
      have hcard : ∀ a ∈ Icc 1 (4 * k),
          chi4 a * ((m / a : ℕ) : ℝ) = ∑ _b ∈ Icc 1 (m / a), chi4 a :=
        fun a _ => by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hcard, Finset.sum_sigma']
      refine (Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_).symm
      · intro ⟨a, b⟩ ha
        simp only [mem_sigma, mem_Icc] at ha
        obtain ⟨⟨ha1, ha4k⟩, ⟨hb1, hbm⟩⟩ := ha
        have hab : a * b ≤ m := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbm
          linarith [Nat.mul_comm b a]
        have ham : a ≤ m := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hab
        have hbm' : b ≤ m := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hab
        simp only [S1, S, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨⟨ha1, ham⟩, ⟨hb1, hbm'⟩⟩, hab⟩, ha4k⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl
      · intro ⟨a, b⟩ hp
        simp only [S1, S, mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, ha4k⟩ := hp
        refine ⟨⟨a, b⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_Icc]
        exact ⟨⟨ha1, ha4k⟩, ⟨hb1, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
          (by rw [Nat.mul_comm]; exact hab)⟩⟩
      · intro ⟨_, _⟩ _; rfl
    rw [h1, sum_Icc_four_mul_chi4]
  have hS2_eq : ∑ p ∈ S2, chi4 p.1 =
      ∑ b ∈ Icc 1 (m / (4 * k)), ∑ a ∈ Icc (4 * k + 1) (m / b), chi4 a := by
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_).symm
    · intro ⟨b, a⟩ ha
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hb1, hbm⟩, ⟨ha4k, ham⟩⟩ := ha
      have hab : a * b ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp ham
      have ham' : a ≤ m := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hab
      have hbm' : b ≤ m := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hab
      simp only [S2, S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨by omega, ham'⟩, ⟨hb1, hbm'⟩⟩, hab⟩, by omega⟩
    · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl
    · intro ⟨a, b⟩ hp
      simp only [S2, S, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, hna⟩ := hp
      have ha4k : 4 * k + 1 ≤ a := by omega
      have hb4k : b ≤ m / (4 * k) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)]
        calc b * (4 * k) ≤ b * a := Nat.mul_le_mul_left b (by omega)
          _ = a * b := Nat.mul_comm b a
          _ ≤ m := hab
      have hab' : a ≤ m / b := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hab
      refine ⟨⟨b, a⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨hb1, hb4k⟩, ⟨ha4k, hab'⟩⟩
    · intro ⟨_, _⟩ _; rfl
  rw [hR_S, hS_split, hS1_eq, hS2_eq, Nat.cast_add, rPairNat_eq m k,
    chi4TailNat_eq m k (m / (4 * k)) le_rfl hk]

lemma R_eq_RNatFast (m : ℕ) : R m = (RNatFast m : ℝ) := by
  unfold RNatFast
  have hk : 1 ≤ splitK m := by unfold splitK; split_ifs <;> omega
  exact R_eq_hyperbola m (splitK m) hk

/-- Nondecreasing 8-step upper bound on `max(0, -F(u))` for `10 ≤ u ≤ 4000`. -/
def hStepNat (u : ℕ) : ℕ :=
  (if 50 ≤ u then 1 else 0) + (if 100 ≤ u then 1 else 0) +
  (if 260 ≤ u then 2 else 0) + (if 530 ≤ u then 1 else 0) +
  (if 650 ≤ u then 1 else 0) + (if 1360 ≤ u then 1 else 0) +
  (if 1850 ≤ u then 1 else 0) + (if 2775 ≤ u then 1 else 0)

def hStep (u : ℕ) : ℤ := (hStepNat u : ℤ)

def checkTree (p : ℕ → Bool) (d lo : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun lo => p (lo + 1))
    (fun d ih lo => ih lo && ih (lo + 2 ^ d))
    d lo

lemma checkTree_spec (p : ℕ → Bool) (d lo : ℕ) (h : checkTree p d lo = true) :
    ∀ u, lo < u → u ≤ lo + 2 ^ d → p u = true := by
  induction d generalizing lo with
  | zero =>
    intro u h1 h2
    have hu : u = lo + 1 := by omega
    subst hu
    exact h
  | succ d ih =>
    have hand : checkTree p d lo = true ∧ checkTree p d (lo + 2 ^ d) = true :=
      Bool.and_eq_true_iff.mp h
    intro u h1 h2
    have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hle : u ≤ lo + 2 ^ d
    · exact ih lo hand.1 u h1 hle
    · exact ih (lo + 2 ^ d) hand.2 u (by omega) (by omega)

/-- Pure `ℕ` check of `F(u) ≥ 1` on `1..9` and `F(u) + hStepNat(u) ≥ 0` on `10..4000`. -/
def fCheck (u : ℕ) : Bool :=
  let neg := RNatFast (u / 2) + 2 * RNatFast (u / 5) + RNatFast (u / 15) + RNatFast (u / 30)
  if u ≤ 9 then Nat.ble (neg + 1) (RNatFast u)
  else if u ≤ 4000 then Nat.ble neg (RNatFast u + hStepNat u)
  else true

private lemma checkF_0 : checkTree fCheck 9 0 = true := by decide
private lemma checkF_1 : checkTree fCheck 9 512 = true := by decide
private lemma checkF_2 : checkTree fCheck 9 1024 = true := by decide
private lemma checkF_3 : checkTree fCheck 9 1536 = true := by decide
private lemma checkF_4 : checkTree fCheck 9 2048 = true := by decide
private lemma checkF_5 : checkTree fCheck 9 2560 = true := by decide
private lemma checkF_6 : checkTree fCheck 9 3072 = true := by decide
private lemma checkF_7 : checkTree fCheck 9 3584 = true := by decide

lemma fCheck_true_of_le_4000 {u : ℕ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4000) : fCheck u = true := by
  by_cases h0 : u ≤ 512
  · exact checkTree_spec fCheck 9 0 checkF_0 u (by omega) (by norm_num; omega)
  by_cases h1 : u ≤ 1024
  · exact checkTree_spec fCheck 9 512 checkF_1 u (by omega) (by norm_num; omega)
  by_cases h2 : u ≤ 1536
  · exact checkTree_spec fCheck 9 1024 checkF_2 u (by omega) (by norm_num; omega)
  by_cases h3 : u ≤ 2048
  · exact checkTree_spec fCheck 9 1536 checkF_3 u (by omega) (by norm_num; omega)
  by_cases h4 : u ≤ 2560
  · exact checkTree_spec fCheck 9 2048 checkF_4 u (by omega) (by norm_num; omega)
  by_cases h5 : u ≤ 3072
  · exact checkTree_spec fCheck 9 2560 checkF_5 u (by omega) (by norm_num; omega)
  by_cases h6 : u ≤ 3584
  · exact checkTree_spec fCheck 9 3072 checkF_6 u (by omega) (by norm_num; omega)
  exact checkTree_spec fCheck 9 3584 checkF_7 u (by omega) (by norm_num; omega)

/-- Real kernel `FReal(u) = R(u) - R(u/2) - 2 R(u/5) - R(u/15) - R(u/30)`. -/
noncomputable def FReal (u : ℕ) : ℝ :=
  R u - R (u / 2) - 2 * R (u / 5) - R (u / 15) - R (u / 30)

lemma FReal_ge_one_of_le_nine {u : ℕ} (hu1 : 1 ≤ u) (hu9 : u ≤ 9) :
    1 ≤ FReal u := by
  have hchk := fCheck_true_of_le_4000 hu1 (by omega)
  simp only [fCheck, hu9, ↓reduceIte, Nat.ble_eq] at hchk
  unfold FReal
  rw [R_eq_RNatFast u, R_eq_RNatFast (u / 2), R_eq_RNatFast (u / 5),
    R_eq_RNatFast (u / 15), R_eq_RNatFast (u / 30)]
  have hR : ((RNatFast (u / 2) + 2 * RNatFast (u / 5) + RNatFast (u / 15) + RNatFast (u / 30) + 1 : ℕ) : ℝ) ≤
      (RNatFast u : ℝ) := by exact_mod_cast hchk
  push_cast at hR
  linarith

lemma FReal_ge_neg_hStep {u : ℕ} (hu10 : 10 ≤ u) (hu4000 : u ≤ 4000) :
    -(hStep u : ℝ) ≤ FReal u := by
  have hchk := fCheck_true_of_le_4000 (by omega) hu4000
  have hnot9 : ¬ u ≤ 9 := by omega
  simp only [fCheck, hnot9, hu4000, ↓reduceIte, Nat.ble_eq] at hchk
  unfold FReal hStep
  rw [R_eq_RNatFast u, R_eq_RNatFast (u / 2), R_eq_RNatFast (u / 5),
    R_eq_RNatFast (u / 15), R_eq_RNatFast (u / 30)]
  have hR : ((RNatFast (u / 2) + 2 * RNatFast (u / 5) + RNatFast (u / 15) + RNatFast (u / 30) : ℕ) : ℝ) ≤
      ((RNatFast u + hStepNat u : ℕ) : ℝ) := by exact_mod_cast hchk
  push_cast at hR ⊢
  linarith

lemma sqrt_inv_combo_le :
    (1 : ℝ) + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30 ≤ 3045 / 1000 := by
  have h2 : (1414 / 1000 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h5 : (2236 / 1000 : ℝ) ≤ √5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h15 : (3872 / 1000 : ℝ) ≤ √15 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h30 : (5477 / 1000 : ℝ) ≤ √30 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have i2 : 1 / √2 ≤ 1000 / 1414 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1414 / 1000) h2
    linarith [show (1 : ℝ) / (1414 / 1000 : ℝ) = 1000 / 1414 by norm_num]
  have i5 : 1 / √5 ≤ 1000 / 2236 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2236 / 1000) h5
    linarith [show (1 : ℝ) / (2236 / 1000 : ℝ) = 1000 / 2236 by norm_num]
  have i15 : 1 / √15 ≤ 1000 / 3872 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3872 / 1000) h15
    linarith [show (1 : ℝ) / (3872 / 1000 : ℝ) = 1000 / 3872 by norm_num]
  have i30 : 1 / √30 ≤ 1000 / 5477 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5477 / 1000) h30
    linarith [show (1 : ℝ) / (5477 / 1000 : ℝ) = 1000 / 5477 by norm_num]
  have i5' : (2 : ℝ) / √5 = 2 * (1 / √5) := by ring
  linarith

/-- Tail bound `|FReal u| ≤ 2.59 * √u + 6 + 5 * (π / 4) ≤ 2.59 * √u + 10` for `u ≥ 30`. -/
lemma neg_FReal_le_tail {u : ℕ} (hu : 30 ≤ u) :
    -FReal u ≤ (259 / 100 : ℝ) * √(u : ℝ) + 10 := by
  have hR_err : ∀ a : ℕ, 1 ≤ a → a ≤ 30 →
      |R (u / a) - (π / 4) * ((u / a : ℕ) : ℝ)| ≤ (85 / 100 : ℝ) * √(u : ℝ) / √(a : ℝ) + 1 := by
    intro a ha1 ha30
    have hua : 1 ≤ u / a := Nat.div_pos (by omega) ha1
    have h1 := abs_R_sub_pi_div_four_le (u / a) hua
    have hdiv : ((u / a : ℕ) : ℝ) ≤ (u : ℝ) / (a : ℝ) := by
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
      rw [le_div_iff₀ ha_pos]
      exact_mod_cast Nat.div_mul_le_self u a
    have hsq : √((u / a : ℕ) : ℝ) ≤ √(u : ℝ) / √(a : ℝ) := by
      rw [← Real.sqrt_div (Nat.cast_nonneg u)]
      exact Real.sqrt_le_sqrt hdiv
    have hrew : (85 / 100 : ℝ) * √(u : ℝ) / √(a : ℝ) = (85 / 100 : ℝ) * (√(u : ℝ) / √(a : ℝ)) := by ring
    linarith
  have h1 := hR_err 1 (by norm_num) (by norm_num)
  have h2 := hR_err 2 (by norm_num) (by norm_num)
  have h5 := hR_err 5 (by norm_num) (by norm_num)
  have h15 := hR_err 15 (by norm_num) (by norm_num)
  have h30 := hR_err 30 (by norm_num) (by norm_num)
  simp only [Nat.div_one, Nat.cast_one, Real.sqrt_one, div_one] at h1
  have hfl : ∀ a : ℕ, 1 ≤ a →
      (u : ℝ) / (a : ℝ) - 1 ≤ ((u / a : ℕ) : ℝ) ∧ ((u / a : ℕ) : ℝ) ≤ (u : ℝ) / (a : ℝ) := by
    intro a ha1
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      have := Nat.lt_div_mul_add (a := u) (b := a) ha1
      have hcast : (u : ℝ) < ((u / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by exact_mod_cast this
      linarith
    · rw [le_div_iff₀ ha_pos]
      exact_mod_cast Nat.div_mul_le_self u a
  have hf2 := hfl 2 (by norm_num)
  have hf5 := hfl 5 (by norm_num)
  have hf15 := hfl 15 (by norm_num)
  have hf30 := hfl 30 (by norm_num)
  have hpi_nn : 0 ≤ π / 4 := by linarith [Real.pi_gt_three]
  have hpi_le : π / 4 ≤ 8 / 10 := by linarith [Real.pi_lt_d4]
  have hlin : (π / 4) * (((u / 2 : ℕ) : ℝ) + 2 * ((u / 5 : ℕ) : ℝ) +
      ((u / 15 : ℕ) : ℝ) + ((u / 30 : ℕ) : ℝ) - (u : ℝ)) ≤ 0 := by
    have hsum : ((u / 2 : ℕ) : ℝ) + 2 * ((u / 5 : ℕ) : ℝ) +
        ((u / 15 : ℕ) : ℝ) + ((u / 30 : ℕ) : ℝ) - (u : ℝ) ≤ 0 := by
      push_cast at hf2 hf5 hf15 hf30
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hpi_nn hsum
  have ha1 := (abs_le.mp h1).1
  have ha2 := (abs_le.mp h2).2
  have ha5 := (abs_le.mp h5).2
  have ha15 := (abs_le.mp h15).2
  have ha30 := (abs_le.mp h30).2
  push_cast at ha2 ha5 ha15 ha30
  have hcomb : -FReal u ≤ (85 / 100 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30) * √(u : ℝ) + 6 := by
    unfold FReal
    have halg : (85 / 100 : ℝ) * √(u : ℝ) + (85 / 100 : ℝ) * √(u : ℝ) / √2 +
        2 * ((85 / 100 : ℝ) * √(u : ℝ) / √5) + (85 / 100 : ℝ) * √(u : ℝ) / √15 +
        (85 / 100 : ℝ) * √(u : ℝ) / √30 =
        (85 / 100 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30) * √(u : ℝ) := by ring
    linarith
  have hsc := sqrt_inv_combo_le
  have hsu_nn : 0 ≤ √(u : ℝ) := Real.sqrt_nonneg _
  have hmul : (85 / 100 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30) * √(u : ℝ) ≤
      (259 / 100 : ℝ) * √(u : ℝ) := by
    have hc : (85 / 100 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30) ≤ 259 / 100 := by linarith
    exact mul_le_mul_of_nonneg_right hc hsu_nn
  linarith

/-! ## Section 4: Tail Abel summation for `∑ a(q) / √q` -/

lemma sum_rpow_neg_seven_tenths_le (N : ℕ) :
    ∑ q ∈ Icc 1 N, (q : ℝ) ^ (-(7 / 10 : ℝ)) ≤ (10 / 3 : ℝ) * (N : ℝ) ^ (3 / 10 : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(7 / 10 : ℝ)) ≤
        (10 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ) - (k : ℝ) ^ (3 / 10 : ℝ)) := by
      have hu0 : (0 : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 10)
        (by norm_num : (0 : ℝ) ≤ 7 / 10) hu0 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
      rw [Real.one_rpow, mul_one, mul_one] at hgm
      have hdiv_rpow : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (3 / 10 : ℝ) =
          (k : ℝ) ^ (3 / 10 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ) :=
        Real.div_rpow (Nat.cast_nonneg k) hk1_pos.le (3 / 10 : ℝ)
      rw [hdiv_rpow] at hgm
      have hmul_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ) :=
        Real.rpow_pos_of_pos hk1_pos _
      have hmul := mul_le_mul_of_nonneg_right hgm hmul_pos.le
      rw [div_mul_cancel₀ _ hmul_pos.ne'] at hmul
      have h1 : (3 / 10 : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) + 7 / 10 =
          1 - (3 / 10 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      rw [h1] at hmul
      have hrpow_id : (1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ) =
          ((k + 1 : ℕ) : ℝ) ^ (-(7 / 10 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
        norm_num
      linarith [show (1 - (3 / 10 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ) -
          (3 / 10 : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (3 / 10 : ℝ)) by ring, hrpow_id]
    linarith

lemma sum_a_div_sqrt_le {X : ℕ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hIH : ∀ m ≤ X, psi1 (m : ℝ) ≤ C * (m : ℝ) + K * (m : ℝ) ^ (4 / 5 : ℝ)) :
    ∑ q ∈ Icc 1 X, (1 + chi4 q) * Λ q / √(q : ℝ) ≤
      2 * C * √(X : ℝ) + (8 / 3 : ℝ) * K * (X : ℝ) ^ (3 / 10 : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hXpos
  · simp
  -- Summation by parts: `∑_{q=1}^X a(q) / √q = psi1(X)/√X + ∑_{q=1}^{X-1} psi1(q) (1/√q - 1/√(q+1))`.
  have hsbp : ∀ N : ℕ, 1 ≤ N →
      ∑ q ∈ Icc 1 N, (1 + chi4 q) * Λ q / √(q : ℝ) =
        psi1 (N : ℝ) / √(N : ℝ) +
          ∑ q ∈ Icc 1 (N - 1), psi1 (q : ℝ) * (1 / √(q : ℝ) - 1 / √((q + 1 : ℕ) : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [psi1]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      have hIcc : Icc 1 (k + 1 - 1) = Icc 1 (k - 1) ∪ {k} := by
        ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
      have hdisj : Disjoint (Icc 1 (k - 1)) {k} := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_singleton] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton]
      have hstep_psi : psi1 ((k + 1 : ℕ) : ℝ) = psi1 (k : ℝ) + (1 + chi4 (k + 1)) * Λ (k + 1) := by
        rw [psi1_nat, psi1_nat, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      rw [hstep_psi]
      ring
  rw [hsbp X hXpos]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
  have hsqrtX_pos : (0 : ℝ) < √(X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hfirst : psi1 (X : ℝ) / √(X : ℝ) ≤ C * √(X : ℝ) + K * (X : ℝ) ^ (3 / 10 : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hIH X le_rfl) hsqrtX_pos.le
    refine h1.trans_eq ?_
    have hCterm : (X : ℝ) / √(X : ℝ) = √(X : ℝ) := by
      field_simp [hsqrtX_pos.ne']; exact (Real.sq_sqrt hX_pos.le).symm
    have hKterm : (X : ℝ) ^ (4 / 5 : ℝ) / √(X : ℝ) = (X : ℝ) ^ (3 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hX_pos]
      norm_num
    rw [add_div, mul_div_assoc, mul_div_assoc, hCterm, hKterm]
  have hsecond : ∑ q ∈ Icc 1 (X - 1), psi1 (q : ℝ) * (1 / √(q : ℝ) - 1 / √((q + 1 : ℕ) : ℝ)) ≤
      C * √(X : ℝ) + (5 / 3 : ℝ) * K * (X : ℝ) ^ (3 / 10 : ℝ) := by
    have hterm : ∑ q ∈ Icc 1 (X - 1), psi1 (q : ℝ) * (1 / √(q : ℝ) - 1 / √((q + 1 : ℕ) : ℝ)) ≤
        ∑ q ∈ Icc 1 (X - 1), ((C / 2) * (1 / √(q : ℝ)) + (K / 2) * (q : ℝ) ^ (-(7 / 10 : ℝ))) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqle : q ≤ X := (mem_Icc.mp hq).2.trans (Nat.sub_le X 1)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hsq : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.mpr hq_pos
      have hsq1 : (0 : ℝ) < √((q + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hq1_pos
      have hsq_le : √(q : ℝ) ≤ √((q + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ q)
      have hdiff_nn : 0 ≤ 1 / √(q : ℝ) - 1 / √((q + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hsq hsq_le
        linarith
      have hdiff_le : 1 / √(q : ℝ) - 1 / √((q + 1 : ℕ) : ℝ) ≤ 1 / (2 * (q : ℝ) * √(q : ℝ)) := by
        have hsq_q : √(q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
        have hsq_q1 : √((q + 1 : ℕ) : ℝ) ^ 2 = (q : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using Real.sq_sqrt hq1_pos.le
        have hid : 1 / √(q : ℝ) - 1 / √((q + 1 : ℕ) : ℝ) =
            1 / (√(q : ℝ) * √((q + 1 : ℕ) : ℝ) * (√((q + 1 : ℕ) : ℝ) + √(q : ℝ))) := by
          have hsum_pos : (0 : ℝ) < √((q + 1 : ℕ) : ℝ) + √(q : ℝ) := by positivity
          field_simp [hsq.ne', hsq1.ne', hsum_pos.ne']
          nlinarith [hsq_q, hsq_q1]
        rw [hid]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hprod : 2 * √(q : ℝ) ^ 2 ≤ √((q + 1 : ℕ) : ℝ) * (√((q + 1 : ℕ) : ℝ) + √(q : ℝ)) := by
          nlinarith
        nlinarith [hsq_q]
      have hmul := mul_le_mul (hIH q hqle) hdiff_le hdiff_nn (by positivity)
      refine hmul.trans_eq ?_
      have hCeq : (q : ℝ) * (1 / (2 * (q : ℝ) * √(q : ℝ))) = (1 / 2) * (1 / √(q : ℝ)) := by
        field_simp [hq_pos.ne', hsq.ne']
      have hKeq : (q : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * (q : ℝ) * √(q : ℝ))) =
          (1 / 2) * (q : ℝ) ^ (-(7 / 10 : ℝ)) := by
        have hden : (q : ℝ) * √(q : ℝ) = (q : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]
          norm_num
        rw [show (1 : ℝ) / (2 * (q : ℝ) * √(q : ℝ)) = (1 / 2) * ((q : ℝ) * √(q : ℝ))⁻¹ by ring,
          hden, ← Real.rpow_neg hq_pos.le]
        rw [show (q : ℝ) ^ (4 / 5 : ℝ) * ((1 / 2) * (q : ℝ) ^ (-(3 / 2 : ℝ))) =
          (1 / 2) * ((q : ℝ) ^ (4 / 5 : ℝ) * (q : ℝ) ^ (-(3 / 2 : ℝ))) by ring,
          ← Real.rpow_add hq_pos]
        norm_num
      calc (C * (q : ℝ) + K * (q : ℝ) ^ (4 / 5 : ℝ)) * (1 / (2 * (q : ℝ) * √(q : ℝ)))
          = C * ((q : ℝ) * (1 / (2 * (q : ℝ) * √(q : ℝ)))) +
            K * ((q : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * (q : ℝ) * √(q : ℝ)))) := by ring
        _ = (C / 2) * (1 / √(q : ℝ)) + (K / 2) * (q : ℝ) ^ (-(7 / 10 : ℝ)) := by
            rw [hCeq, hKeq]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hterm
    have hsum1 : ∑ q ∈ Icc 1 (X - 1), (1 : ℝ) / √(q : ℝ) ≤ 2 * √(X : ℝ) :=
      (sum_inv_sqrt_le (X - 1)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le X 1)) (by norm_num))
    have hsum2 : ∑ q ∈ Icc 1 (X - 1), (q : ℝ) ^ (-(7 / 10 : ℝ)) ≤
        (10 / 3 : ℝ) * (X : ℝ) ^ (3 / 10 : ℝ) :=
      (sum_rpow_neg_seven_tenths_le (X - 1)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le X 1) (by norm_num))
        (by norm_num))
    have h1 := mul_le_mul_of_nonneg_left hsum1 (by linarith : 0 ≤ C / 2)
    have h2 := mul_le_mul_of_nonneg_left hsum2 (by linarith : 0 ≤ K / 2)
    linarith
  linarith

/-! ## Section 5: Upper bound on `L(n)` and strong induction for `psi1` -/

private lemma log_three_lt : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
  have hpow : ((3 : ℕ) ^ 5 : ℝ) < ((2 : ℕ) ^ 8 : ℝ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  push_cast at hlog
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_five_lt : Real.log 5 < (7 / 3 : ℝ) * Real.log 2 := by
  have hpow : ((5 : ℕ) ^ 3 : ℝ) < ((2 : ℕ) ^ 7 : ℝ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  push_cast at hlog
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma pi_div_four_log_combo_le :
    (π / 4) * ((8 / 15 : ℝ) * Real.log 2 + (1 / 10 : ℝ) * Real.log 3 +
      (1 / 2 : ℝ) * Real.log 5) ≤ 1013 / 1000 := by
  have h3 := log_three_lt
  have h5 := log_five_lt
  have h2 := Real.log_two_lt_d9
  have h2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpi := Real.pi_lt_d4
  have hpi_nn : 0 ≤ π / 4 := by linarith only [Real.pi_gt_three]
  have hsum_le : (8 / 15 : ℝ) * Real.log 2 + (1 / 10 : ℝ) * Real.log 3 +
      (1 / 2 : ℝ) * Real.log 5 ≤ (93 / 50 : ℝ) * Real.log 2 := by linarith only [h3, h5]
  have h1 : (π / 4) * ((8 / 15 : ℝ) * Real.log 2 + (1 / 10 : ℝ) * Real.log 3 +
      (1 / 2 : ℝ) * Real.log 5) ≤ (π / 4) * ((93 / 50 : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hsum_le hpi_nn
  have h2' : (π / 4) * ((93 / 50 : ℝ) * Real.log 2) ≤ (31416 / 40000 : ℝ) * ((93 / 50 : ℝ) * 0.6931471808) := by
    refine mul_le_mul (by linarith only [hpi]) (by linarith only [h2]) (by linarith only [h2_nn]) (by norm_num)
  linarith only [h1, h2']

/-- Upper bound on `L(n) = T₁(n) - T₁(n/2) - 2 T₁(n/5) - T₁(n/15) - T₁(n/30)` for `n ≥ 30`. -/
lemma L_le {n : ℕ} (hn : 30 ≤ n) :
    (∑ m ∈ Icc 1 n, r m * Real.log (m : ℝ)) -
    (∑ m ∈ Icc 1 (n / 2), r m * Real.log (m : ℝ)) -
    2 * (∑ m ∈ Icc 1 (n / 5), r m * Real.log (m : ℝ)) -
    (∑ m ∈ Icc 1 (n / 15), r m * Real.log (m : ℝ)) -
    (∑ m ∈ Icc 1 (n / 30), r m * Real.log (m : ℝ)) ≤
      (1013 / 1000 : ℝ) * (n : ℝ) + (259 / 100 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) +
        (518 / 100 : ℝ) * √(n : ℝ) + 17 * Real.log (n : ℝ) + 7 := by
  have hT1 := sum_r_mul_log_sub_pi_div_four_le n (by omega)
  have hT2 := sum_r_mul_log_sub_pi_div_four_ge (n / 2) (by omega)
  have hT5 := sum_r_mul_log_sub_pi_div_four_ge (n / 5) (by omega)
  have hT15 := sum_r_mul_log_sub_pi_div_four_ge (n / 15) (by omega)
  have hT30 := sum_r_mul_log_sub_pi_div_four_ge (n / 30) (by omega)
  have hlog_mono : ∀ a : ℕ, 1 ≤ a → a ≤ 30 → Real.log ((n / a : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    intro a ha1 ha30
    exact Real.log_le_log (by exact_mod_cast Nat.div_pos (by omega) ha1)
      (by exact_mod_cast Nat.div_le_self n a)
  have hsqrt_div : ∀ a : ℕ, 1 ≤ a → √((n / a : ℕ) : ℝ) ≤ √(n : ℝ) / √(a : ℝ) := by
    intro a ha1
    rw [← Real.sqrt_div (Nat.cast_nonneg n)]
    refine Real.sqrt_le_sqrt ?_
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    rw [le_div_iff₀ ha_pos]
    exact_mod_cast Nat.div_mul_le_self n a
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have herr_a : ∀ a : ℕ, 1 ≤ a → a ≤ 30 →
      ((85 / 100 : ℝ) * √((n / a : ℕ) : ℝ) + 1) * Real.log ((n / a : ℕ) : ℝ) +
        (17 / 10 : ℝ) * √((n / a : ℕ) : ℝ) + Real.log ((n / a : ℕ) : ℝ) + 1 ≤
      (85 / 100 : ℝ) * (√(n : ℝ) / √(a : ℝ)) * Real.log (n : ℝ) +
        (17 / 10 : ℝ) * (√(n : ℝ) / √(a : ℝ)) + 2 * Real.log (n : ℝ) + 1 := by
    intro a ha1 ha30
    have hl := hlog_mono a ha1 ha30
    have hs := hsqrt_div a ha1
    have hl_nn : 0 ≤ Real.log ((n / a : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hmul : ((85 / 100 : ℝ) * √((n / a : ℕ) : ℝ) + 1) * Real.log ((n / a : ℕ) : ℝ) ≤
        ((85 / 100 : ℝ) * (√(n : ℝ) / √(a : ℝ)) + 1) * Real.log (n : ℝ) :=
      mul_le_mul (by linarith only [hs]) hl hl_nn (by positivity)
    linarith only [hmul, hs, hl]
  have he2 := herr_a 2 (by norm_num) (by norm_num)
  have he5 := herr_a 5 (by norm_num) (by norm_num)
  have he15 := herr_a 15 (by norm_num) (by norm_num)
  have he30 := herr_a 30 (by norm_num) (by norm_num)
  push_cast at he2 he5 he15 he30
  have hsc := sqrt_inv_combo_le
  have hsn_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hsnl_nn : 0 ≤ √(n : ℝ) * Real.log (n : ℝ) := mul_nonneg hsn_nn hlogn_nn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hfl_div : ∀ a : ℕ, 1 ≤ a → logFacReal ((n : ℝ) / (a : ℝ)) = Real.log (((n / a)! : ℕ) : ℝ) := by
    intro a ha1
    rw [← logFacReal_eq_log_factorial (n / a)]
    unfold logFacReal
    congr 1
    have h1 : ⌊(n : ℝ) / (a : ℝ)⌋₊ = n / a := by
      rw [Nat.floor_eq_iff (by positivity)]
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
      constructor
      · rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self n a
      · rw [div_lt_iff₀ ha_pos]
        have := Nat.lt_div_mul_add (a := n) (b := a) ha1
        have hcast : (n : ℝ) < ((n / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by exact_mod_cast this
        linarith only [hcast]
    rw [h1, Nat.floor_natCast]
  have hf1 : Real.log ((n ! : ℕ) : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
    rw [← logFacReal_eq_log_factorial n]; exact logFacReal_le hn_ge1
  have hfa : ∀ a : ℕ, 1 ≤ a → a ≤ 30 →
      ((n : ℝ) / (a : ℝ)) * Real.log (n : ℝ) - ((n : ℝ) / (a : ℝ)) * Real.log (a : ℝ) -
        (n : ℝ) / (a : ℝ) - Real.log (n : ℝ) + Real.log (a : ℝ) + 1 ≤
        Real.log (((n / a)! : ℕ) : ℝ) := by
    intro a ha1 ha30
    rw [← hfl_div a ha1]
    have hx : (1 : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
      rw [one_le_div (by exact_mod_cast ha1)]
      exact_mod_cast (by omega : a ≤ n)
    have hge := logFacReal_ge hx
    rw [Real.log_div (by positivity) (by positivity)] at hge
    linarith only [hge]
  have hf2 := hfa 2 (by norm_num) (by norm_num)
  have hf5 := hfa 5 (by norm_num) (by norm_num)
  have hf15 := hfa 15 (by norm_num) (by norm_num)
  have hf30 := hfa 30 (by norm_num) (by norm_num)
  push_cast at hf2 hf5 hf15 hf30
  have hlog15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5_pos : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hfac_combo : Real.log ((n ! : ℕ) : ℝ) - Real.log (((n / 2)! : ℕ) : ℝ) -
      2 * Real.log (((n / 5)! : ℕ) : ℝ) - Real.log (((n / 15)! : ℕ) : ℝ) -
      Real.log (((n / 30)! : ℕ) : ℝ) ≤
      ((8 / 15 : ℝ) * Real.log 2 + (1 / 10 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log 5) * (n : ℝ) +
        (11 / 2 : ℝ) * Real.log (n : ℝ) := by
    rw [hlog15] at hf15
    rw [hlog30] at hf30
    linarith only [hf1, hf2, hf5, hf15, hf30, hlog2_pos, hlog3_pos, hlog5_pos]
  have hpi_nn : 0 ≤ π / 4 := by linarith only [Real.pi_gt_three]
  have hpi_hi : π / 4 ≤ 8 / 10 := by linarith only [Real.pi_lt_d4]
  have hfac_mul : (π / 4) * (Real.log ((n ! : ℕ) : ℝ) - Real.log (((n / 2)! : ℕ) : ℝ) -
      2 * Real.log (((n / 5)! : ℕ) : ℝ) - Real.log (((n / 15)! : ℕ) : ℝ) -
      Real.log (((n / 30)! : ℕ) : ℝ)) ≤
      (1013 / 1000 : ℝ) * (n : ℝ) + 5 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hfac_combo hpi_nn
    have h2 : (π / 4) * (((8 / 15 : ℝ) * Real.log 2 + (1 / 10 : ℝ) * Real.log 3 +
        (1 / 2 : ℝ) * Real.log 5) * (n : ℝ)) ≤ (1013 / 1000 : ℝ) * (n : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right pi_div_four_log_combo_le (Nat.cast_nonneg n)
    have h3 : (π / 4) * ((11 / 2 : ℝ) * Real.log (n : ℝ)) ≤ 5 * Real.log (n : ℝ) := by
      have h3' : (π / 4) * (11 / 2 : ℝ) ≤ 5 := by linarith only [hpi_hi]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3' hlogn_nn
    linarith only [h1, h2, h3]
  have herr_total :
      ((85 / 100 : ℝ) * √(n : ℝ) + 1) * Real.log (n : ℝ) + (17 / 10 : ℝ) * √(n : ℝ) +
        Real.log (n : ℝ) + 1 +
      ((85 / 100 : ℝ) * (√(n : ℝ) / √2) * Real.log (n : ℝ) + (17 / 10 : ℝ) * (√(n : ℝ) / √2) +
        2 * Real.log (n : ℝ) + 1) +
      2 * ((85 / 100 : ℝ) * (√(n : ℝ) / √5) * Real.log (n : ℝ) + (17 / 10 : ℝ) * (√(n : ℝ) / √5) +
        2 * Real.log (n : ℝ) + 1) +
      ((85 / 100 : ℝ) * (√(n : ℝ) / √15) * Real.log (n : ℝ) + (17 / 10 : ℝ) * (√(n : ℝ) / √15) +
        2 * Real.log (n : ℝ) + 1) +
      ((85 / 100 : ℝ) * (√(n : ℝ) / √30) * Real.log (n : ℝ) + (17 / 10 : ℝ) * (√(n : ℝ) / √30) +
        2 * Real.log (n : ℝ) + 1) ≤
      (259 / 100 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) + (518 / 100 : ℝ) * √(n : ℝ) +
        12 * Real.log (n : ℝ) + 6 := by
    have halg1 : (85 / 100 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) +
        (85 / 100 : ℝ) * (√(n : ℝ) / √2) * Real.log (n : ℝ) +
        2 * ((85 / 100 : ℝ) * (√(n : ℝ) / √5) * Real.log (n : ℝ)) +
        (85 / 100 : ℝ) * (√(n : ℝ) / √15) * Real.log (n : ℝ) +
        (85 / 100 : ℝ) * (√(n : ℝ) / √30) * Real.log (n : ℝ) =
        ((85 / 100 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30)) * (√(n : ℝ) * Real.log (n : ℝ)) := by
      ring
    have halg2 : (17 / 10 : ℝ) * √(n : ℝ) + (17 / 10 : ℝ) * (√(n : ℝ) / √2) +
        2 * ((17 / 10 : ℝ) * (√(n : ℝ) / √5)) + (17 / 10 : ℝ) * (√(n : ℝ) / √15) +
        (17 / 10 : ℝ) * (√(n : ℝ) / √30) =
        ((17 / 10 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30)) * √(n : ℝ) := by
      ring
    have hc1 : ((85 / 100 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30)) *
        (√(n : ℝ) * Real.log (n : ℝ)) ≤ (259 / 100 : ℝ) * (√(n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hsc]) hsnl_nn
    have hc2 : ((17 / 10 : ℝ) * (1 + 1 / √2 + 2 / √5 + 1 / √15 + 1 / √30)) * √(n : ℝ) ≤
        (518 / 100 : ℝ) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hsc]) hsn_nn
    linarith only [halg1, halg2, hc1, hc2]
  linarith only [hT1, hT2, hT5, hT15, hT30, he2, he5, he15, he30, hfac_mul, herr_total]

/-- Exact convolution identity for `L(n)` in terms of `FReal (n / q)`. -/
lemma L_eq_sum_FReal (n : ℕ) :
    (∑ m ∈ Icc 1 n, r m * Real.log (m : ℝ)) -
    (∑ m ∈ Icc 1 (n / 2), r m * Real.log (m : ℝ)) -
    2 * (∑ m ∈ Icc 1 (n / 5), r m * Real.log (m : ℝ)) -
    (∑ m ∈ Icc 1 (n / 15), r m * Real.log (m : ℝ)) -
    (∑ m ∈ Icc 1 (n / 30), r m * Real.log (m : ℝ)) =
      ∑ q ∈ Icc 1 n, (1 + chi4 q) * Λ q * FReal (n / q) := by
  have hext : ∀ a : ℕ, 1 ≤ a →
      ∑ m ∈ Icc 1 (n / a), r m * Real.log (m : ℝ) =
        ∑ q ∈ Icc 1 n, (1 + chi4 q) * Λ q * R ((n / q) / a) := by
    intro a ha1
    rw [sum_r_mul_log (n / a)]
    have hsub : Icc 1 (n / a) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self n a)
    have hsum1 : ∑ q ∈ Icc 1 (n / a), Λ q * (1 + chi4 q) * R ((n / a) / q) =
        ∑ q ∈ Icc 1 n, Λ q * (1 + chi4 q) * R ((n / a) / q) := by
      refine Finset.sum_subset hsub fun q hq hqnot => ?_
      simp only [mem_Icc] at hq hqnot
      have hgt : n / a < q := by omega
      rw [Nat.div_eq_of_lt hgt, R_zero, mul_zero]
    rw [hsum1]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hdiv : (n / a) / q = (n / q) / a := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm a q]
    rw [hdiv]
    ring
  have h1 := hext 1 (by norm_num)
  simp only [Nat.div_one] at h1
  rw [h1, hext 2 (by norm_num), hext 5 (by norm_num), hext 15 (by norm_num), hext 30 (by norm_num)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold FReal
  ring

private lemma rpow_four_fifths_inv_bound {d : ℕ} {b : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ b)
    (hpow : (1 : ℝ) ≤ (d : ℝ) ^ 4 * b ^ 5) :
    ((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ) ≤ b := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h5 : (((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) ≤ b ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast (((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [inv_le_iff_one_le_mul₀ (pow_pos hd_pos 4), mul_comm]
    exact hpow
  by_contra hlt
  push Not at hlt
  have hstrict : b ^ (5 : ℕ) < (((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt hb (by norm_num)
  linarith

private lemma rpow_three_tenths_4001_bound :
    ((1 : ℝ) / (4001 : ℝ)) ^ (3 / 10 : ℝ) ≤ 835 / 10000 := by
  have h10 : (((1 : ℝ) / (4001 : ℝ)) ^ (3 / 10 : ℝ)) ^ (10 : ℕ) ≤ (835 / 10000 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast (((1 : ℝ) / (4001 : ℝ)) ^ (3 / 10 : ℝ)) 10,
      ← Real.rpow_mul (by positivity)]
    norm_num
  by_contra hlt
  push Not at hlt
  have hstrict : (835 / 10000 : ℝ) ^ (10 : ℕ) <
      (((1 : ℝ) / (4001 : ℝ)) ^ (3 / 10 : ℝ)) ^ (10 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

private lemma sublinear_bounds_143743 {n : ℕ} (hn : 143743 ≤ n) :
    √(n : ℝ) ≤ (1 / 35 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) ∧
    √(n : ℝ) * Real.log (n : ℝ) ≤ (36 / 100 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) ∧
    Real.log (n : ℝ) ≤ (1248 / 14364100 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (143743 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_ge : (379 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    linarith only [hn_ge, show (379 : ℝ) ^ 2 ≤ 143743 by norm_num]
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := by linarith only [hsn_ge]
  have hsn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsn_le_n : √(n : ℝ) ≤ (1 / 379 : ℝ) * (n : ℝ) := by nlinarith only [hsn_ge, hsn_sq]
  have hlog379 : Real.log 379 < 624 / 100 := by
    have hpow : (379 : ℝ) < (2 : ℝ) ^ 9 := by norm_num
    have h := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at h; push_cast at h
    linarith only [h, Real.log_two_lt_d9]
  have hlog_le_sn : Real.log (n : ℝ) ≤ (1048 / 100 : ℝ) + (2 / 379 : ℝ) * √(n : ℝ) := by
    have hlog_sn : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow]; norm_num
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsn_pos (by norm_num : (0 : ℝ) < 379))
    rw [Real.log_div hsn_pos.ne' (by norm_num)] at h1
    linarith only [hlog_sn, h1, hlog379]
  have hsn_log_le : √(n : ℝ) * Real.log (n : ℝ) ≤ (1248 / 37900 : ℝ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le_sn hsn_pos.le
    nlinarith only [hmul, hsn_sq, hsn_le_n]
  have hlog_le_n : Real.log (n : ℝ) ≤ (1248 / 14364100 : ℝ) * (n : ℝ) := by
    nlinarith only [hsn_ge, hsn_log_le]
  have h310_ge : (35 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
    have h10 : (35 : ℝ) ^ (10 : ℕ) ≤ ((n : ℝ) ^ (3 / 10 : ℝ)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 10 : ℝ)) 10, ← Real.rpow_mul hn_pos.le]
      norm_num
      have h3 : (143743 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_ge 3
      linarith only [h3, show (35 : ℝ) ^ 10 ≤ (143743 : ℝ) ^ 3 by norm_num]
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 10 ≠ 0)
    linarith only [h10, this]
  have hmul_rpow : √(n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hsn_le_n45 : √(n : ℝ) ≤ (1 / 35 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
    nlinarith only [h310_ge, hmul_rpow, hsn_pos]
  have hsn_log_le_n45 : √(n : ℝ) * Real.log (n : ℝ) ≤ (36 / 100 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
    have h310_pos : (0 : ℝ) < (n : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hlog35 : Real.log 35 < 37 / 10 := by
      have hpow : (35 : ℝ) ^ 3 < (2 : ℝ) ^ 16 := by norm_num
      have h := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h
      linarith only [h, Real.log_two_lt_d9]
    have hlog_310 : Real.log (n : ℝ) = (10 / 3 : ℝ) * Real.log ((n : ℝ) ^ (3 / 10 : ℝ)) := by
      rw [Real.log_rpow hn_pos]; ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos h310_pos (by norm_num : (0 : ℝ) < 35))
    rw [Real.log_div h310_pos.ne' (by norm_num)] at h1
    have hlog_ub : Real.log (n : ℝ) ≤ (9 : ℝ) + (10 / 105 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := by
      linarith only [hlog_310, h1, hlog35]
    have hmul := mul_le_mul_of_nonneg_left hlog_ub hsn_pos.le
    have hexp : √(n : ℝ) * ((9 : ℝ) + (10 / 105 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)) =
        9 * √(n : ℝ) + (10 / 105 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← hmul_rpow]; ring
    have hrnn : 0 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by positivity
    linarith only [hmul, hexp, hsn_le_n45, hrnn]
  exact ⟨hsn_le_n45, hsn_log_le_n45, hlog_le_n⟩

/-- Explicit upper bound `ψ₁(n) ≤ (133 / 100) * n + 10 * n ^ (4 / 5)` for all `n : ℕ`. -/
theorem psi1_le (n : ℕ) :
    psi1 (n : ℝ) ≤ (133 / 100 : ℝ) * (n : ℝ) + 10 * (n : ℝ) ^ (4 / 5 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn_small : n ≤ 143742
    · -- Base range: `psi1 n ≤ (226 / 100) * n ≤ (133 / 100) * n + 10 * n^(4/5)`.
      have h226 := psi1_le_226_mul (Nat.cast_nonneg n)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos_nat
      · simp [psi1]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      have hpow5 : ((93 / 100 : ℝ) * (n : ℝ)) ^ (5 : ℕ) ≤ (10 * (n : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (4 / 5 : ℝ)) 5,
          ← Real.rpow_mul hn_pos.le]
        norm_num
        have hn_leR : (n : ℝ) ≤ 143742 := by exact_mod_cast hn_small
        have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        have hcoeff : (93 / 100 : ℝ) ^ 5 * (n : ℝ) ≤ 10 ^ 5 := by linarith only [hn_leR]
        calc (6956883693 / 10000000000 : ℝ) * (n : ℝ) ^ 5
            = ((93 / 100 : ℝ) ^ 5 * (n : ℝ)) * (n : ℝ) ^ 4 := by ring
          _ ≤ 10 ^ 5 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hcoeff hn4
          _ = 100000 * (n : ℝ) ^ 4 := by norm_num
      have h93 : (93 / 100 : ℝ) * (n : ℝ) ≤ 10 * (n : ℝ) ^ (4 / 5 : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hstrict := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 5 ≠ 0)
        linarith only [hpow5, hstrict]
      linarith only [h226, h93]
    · -- Inductive step: `n ≥ 143743`.
      push Not at hn_small
      have hn30 : 30 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hL_up := L_le hn30
      rw [L_eq_sum_FReal n] at hL_up
      -- Split `Icc 1 n` into `Q1 = (n/10, n]`, `Q2 = (n/4001, n/10]`, `Q3 = [1, n/4001]`.
      let Q1 := Icc (n / 10 + 1) n
      let Q2 := Icc (n / 4001 + 1) (n / 10)
      let Q3 := Icc 1 (n / 4001)
      have hpart : Icc 1 n = Q3 ∪ Q2 ∪ Q1 := by
        ext q; simp only [Q1, Q2, Q3, mem_Icc, mem_union]; omega
      have hd32 : Disjoint Q3 Q2 := by
        rw [Finset.disjoint_left]; intro q h3 h2; simp only [Q2, Q3, mem_Icc] at h2 h3; omega
      have hd321 : Disjoint (Q3 ∪ Q2) Q1 := by
        rw [Finset.disjoint_left]; intro q h32 h1
        simp only [Q1, Q2, Q3, mem_union, mem_Icc] at h32 h1; omega
      have hsplit_sum : ∑ q ∈ Icc 1 n, (1 + chi4 q) * Λ q * FReal (n / q) =
          (∑ q ∈ Q3, (1 + chi4 q) * Λ q * FReal (n / q)) +
          (∑ q ∈ Q2, (1 + chi4 q) * Λ q * FReal (n / q)) +
          (∑ q ∈ Q1, (1 + chi4 q) * Λ q * FReal (n / q)) := by
        rw [hpart, Finset.sum_union hd321, Finset.sum_union hd32]
      -- Range 1 (`Q1`): `1 ≤ n/q ≤ 9`, so `FReal (n/q) ≥ 1`, sum `≥ psi1 n - psi1 (n/10)`.
      have hQ1_ge : psi1 (n : ℝ) - psi1 ((n / 10 : ℕ) : ℝ) ≤
          ∑ q ∈ Q1, (1 + chi4 q) * Λ q * FReal (n / q) := by
        have hQ1_eq : psi1 (n : ℝ) - psi1 ((n / 10 : ℕ) : ℝ) =
            ∑ q ∈ Q1, (1 + chi4 q) * Λ q := by
          rw [psi1_nat, psi1_nat]
          have hsp : Icc 1 n = Icc 1 (n / 10) ∪ Q1 := by
            ext q; simp only [Q1, mem_Icc, mem_union]; omega
          have hdj : Disjoint (Icc 1 (n / 10)) Q1 := by
            rw [Finset.disjoint_left]; intro q h1 h2; simp only [Q1, mem_Icc] at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]; ring
        rw [hQ1_eq]
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Q1, mem_Icc] at hq
        have hu1 : 1 ≤ n / q := Nat.div_pos hq.2 (by omega)
        have hu9 : n / q ≤ 9 := by
          have h10q : n < 10 * q := by
            have := Nat.lt_div_mul_add (a := n) (b := 10) (by norm_num)
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        have hF1 := FReal_ge_one_of_le_nine hu1 hu9
        have ha_nn : 0 ≤ (1 + chi4 q) * Λ q :=
          mul_nonneg (one_add_chi4_nonneg q) ArithmeticFunction.vonMangoldt_nonneg
        nlinarith
      -- Range 2 (`Q2`): `10 ≤ n/q ≤ 4000`, so `-FReal (n/q) ≤ hStep (n/q)`.
      have hQ2_ge : -(psi1 ((n / 50 : ℕ) : ℝ) + psi1 ((n / 100 : ℕ) : ℝ) +
          2 * psi1 ((n / 260 : ℕ) : ℝ) + psi1 ((n / 530 : ℕ) : ℝ) +
          psi1 ((n / 650 : ℕ) : ℝ) + psi1 ((n / 1360 : ℕ) : ℝ) +
          psi1 ((n / 1850 : ℕ) : ℝ) + psi1 ((n / 2775 : ℕ) : ℝ)) ≤
          ∑ q ∈ Q2, (1 + chi4 q) * Λ q * FReal (n / q) := by
        have hind : ∀ d : ℕ, 1 ≤ d →
            ∑ q ∈ Q2, (1 + chi4 q) * Λ q * (if d ≤ n / q then (1 : ℝ) else 0) ≤
              psi1 ((n / d : ℕ) : ℝ) := by
          intro d hd
          rw [psi1_nat]
          have hsub : Q2.filter (fun q => d ≤ n / q) ⊆ Icc 1 (n / d) := by
            intro q hq
            simp only [Q2, mem_filter, mem_Icc] at hq ⊢
            refine ⟨by omega, ?_⟩
            have h1 : d * q ≤ n := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hq.2
              linarith [Nat.mul_comm q d]
            exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h1)
          calc ∑ q ∈ Q2, (1 + chi4 q) * Λ q * (if d ≤ n / q then (1 : ℝ) else 0)
              = ∑ q ∈ Q2.filter (fun q => d ≤ n / q), (1 + chi4 q) * Λ q := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
            _ ≤ ∑ q ∈ Icc 1 (n / d), (1 + chi4 q) * Λ q :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
                  mul_nonneg (one_add_chi4_nonneg q) ArithmeticFunction.vonMangoldt_nonneg
        have hQ2_step : ∑ q ∈ Q2, (1 + chi4 q) * Λ q * (-(hStep (n / q) : ℝ)) ≤
            ∑ q ∈ Q2, (1 + chi4 q) * Λ q * FReal (n / q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Q2, mem_Icc] at hq
          have hu10 : 10 ≤ n / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by
            have := Nat.div_mul_le_self n 10; nlinarith)
          have hu4000 : n / q ≤ 4000 := by
            have h4001q : n < 4001 * q := by
              have := Nat.lt_div_mul_add (a := n) (b := 4001) (by norm_num)
              omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
          exact mul_le_mul_of_nonneg_left (FReal_ge_neg_hStep hu10 hu4000)
            (mul_nonneg (one_add_chi4_nonneg q) ArithmeticFunction.vonMangoldt_nonneg)
        have hstep_sum : ∑ q ∈ Q2, (1 + chi4 q) * Λ q * (hStep (n / q) : ℝ) ≤
            psi1 ((n / 50 : ℕ) : ℝ) + psi1 ((n / 100 : ℕ) : ℝ) +
            2 * psi1 ((n / 260 : ℕ) : ℝ) + psi1 ((n / 530 : ℕ) : ℝ) +
            psi1 ((n / 650 : ℕ) : ℝ) + psi1 ((n / 1360 : ℕ) : ℝ) +
            psi1 ((n / 1850 : ℕ) : ℝ) + psi1 ((n / 2775 : ℕ) : ℝ) := by
          have hexp : ∀ q : ℕ, (1 + chi4 q) * Λ q * (hStep (n / q) : ℝ) =
              (1 + chi4 q) * Λ q * (if 50 ≤ n / q then (1 : ℝ) else 0) +
              (1 + chi4 q) * Λ q * (if 100 ≤ n / q then (1 : ℝ) else 0) +
              2 * ((1 + chi4 q) * Λ q * (if 260 ≤ n / q then (1 : ℝ) else 0)) +
              (1 + chi4 q) * Λ q * (if 530 ≤ n / q then (1 : ℝ) else 0) +
              (1 + chi4 q) * Λ q * (if 650 ≤ n / q then (1 : ℝ) else 0) +
              (1 + chi4 q) * Λ q * (if 1360 ≤ n / q then (1 : ℝ) else 0) +
              (1 + chi4 q) * Λ q * (if 1850 ≤ n / q then (1 : ℝ) else 0) +
              (1 + chi4 q) * Λ q * (if 2775 ≤ n / q then (1 : ℝ) else 0) := by
            intro q; unfold hStep hStepNat
            push_cast
            have h2if : (if 260 ≤ n / q then (2 : ℝ) else 0) =
                2 * (if 260 ≤ n / q then (1 : ℝ) else 0) := by split_ifs <;> ring
            rw [h2if]; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith [hind 50 (by norm_num), hind 100 (by norm_num), hind 260 (by norm_num),
            hind 530 (by norm_num), hind 650 (by norm_num), hind 1360 (by norm_num),
            hind 1850 (by norm_num), hind 2775 (by norm_num)]
        have hneg : ∑ q ∈ Q2, (1 + chi4 q) * Λ q * (-(hStep (n / q) : ℝ)) =
            - ∑ q ∈ Q2, (1 + chi4 q) * Λ q * (hStep (n / q) : ℝ) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        linarith
      -- Range 3 (`Q3`): `n/q ≥ 4001`, so `-FReal (n/q) ≤ (259/100) * √(n/q) + 10`.
      have hQ3_ge : -((259 / 100 : ℝ) * √(n : ℝ) *
            (2 * (133 / 100 : ℝ) * √((n / 4001 : ℕ) : ℝ) +
              (8 / 3 : ℝ) * 10 * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)) +
            10 * psi1 ((n / 4001 : ℕ) : ℝ)) ≤
          ∑ q ∈ Q3, (1 + chi4 q) * Λ q * FReal (n / q) := by
        have hstep3 : ∑ q ∈ Q3, (1 + chi4 q) * Λ q * (-FReal (n / q)) ≤
            ∑ q ∈ Q3, ((259 / 100 : ℝ) * √(n : ℝ) * ((1 + chi4 q) * Λ q / √(q : ℝ)) +
              10 * ((1 + chi4 q) * Λ q)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Q3, mem_Icc] at hq
          have hu4001 : 4001 ≤ n / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by
            have := Nat.div_mul_le_self n 4001; nlinarith)
          have htail := neg_FReal_le_tail (by omega : 30 ≤ n / q)
          have hsq_le : √((n / q : ℕ) : ℝ) ≤ √(n : ℝ) / √(q : ℝ) := by
            rw [← Real.sqrt_div (Nat.cast_nonneg n)]
            refine Real.sqrt_le_sqrt ?_
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < q))]
            exact_mod_cast Nat.div_mul_le_self n q
          have ha_nn : 0 ≤ (1 + chi4 q) * Λ q :=
            mul_nonneg (one_add_chi4_nonneg q) ArithmeticFunction.vonMangoldt_nonneg
          have h1 : -FReal (n / q) ≤ (259 / 100 : ℝ) * (√(n : ℝ) / √(q : ℝ)) + 10 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 ha_nn
          refine h2.trans_eq ?_
          ring
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hstep3
        have hpsi_Q3 : ∑ q ∈ Q3, (1 + chi4 q) * Λ q = psi1 ((n / 4001 : ℕ) : ℝ) := by
          rw [psi1_nat]
        have hIH_Q3 : ∀ m ≤ n / 4001, psi1 (m : ℝ) ≤ (133 / 100 : ℝ) * (m : ℝ) +
            10 * (m : ℝ) ^ (4 / 5 : ℝ) := fun m hm => ih m (by omega)
        have habel := sum_a_div_sqrt_le (X := n / 4001) (C := 133 / 100) (K := 10)
          (by norm_num) (by norm_num) hIH_Q3
        have hmul_abel := mul_le_mul_of_nonneg_left habel (by positivity : 0 ≤ (259 / 100 : ℝ) * √(n : ℝ))
        have hneg : ∑ q ∈ Q3, (1 + chi4 q) * Λ q * (-FReal (n / q)) =
            - ∑ q ∈ Q3, (1 + chi4 q) * Λ q * FReal (n / q) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpsi_Q3, hneg] at hstep3
        linarith
      -- Apply IH to each `psi1 (n / d)` term!
      have hIH_div : ∀ d : ℕ, 2 ≤ d →
          psi1 ((n / d : ℕ) : ℝ) ≤
            (133 / 100 : ℝ) * ((n : ℝ) / (d : ℝ)) +
            10 * ((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
        intro d hd
        have h1 := ih (n / d) (Nat.div_lt_self (by omega) (by omega))
        have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
          exact_mod_cast Nat.div_mul_le_self n d
        have hrpow : ((n / d : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤
            ((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
          calc ((n / d : ℕ) : ℝ) ^ (4 / 5 : ℝ)
              ≤ ((n : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by norm_num)
            _ = (((1 : ℝ) / (d : ℝ)) * (n : ℝ)) ^ (4 / 5 : ℝ) := by ring_nf
            _ = ((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) :=
                Real.mul_rpow (by positivity) hn_pos.le
        linarith
      -- Numerical upper bounds on `(1 / d)^(4/5)` for our 10 divisors `d`:
      have hp10 := rpow_four_fifths_inv_bound (d := 10) (b := 159 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hp50 := rpow_four_fifths_inv_bound (d := 50) (b := 44 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hp100 := rpow_four_fifths_inv_bound (d := 100) (b := 26 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hp260 := rpow_four_fifths_inv_bound (d := 260) (b := 12 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have hp530 := rpow_four_fifths_inv_bound (d := 530) (b := 67 / 10000) (by norm_num) (by norm_num) (by norm_num)
      have hp650 := rpow_four_fifths_inv_bound (d := 650) (b := 57 / 10000) (by norm_num) (by norm_num) (by norm_num)
      have hp1360 := rpow_four_fifths_inv_bound (d := 1360) (b := 32 / 10000) (by norm_num) (by norm_num) (by norm_num)
      have hp1850 := rpow_four_fifths_inv_bound (d := 1850) (b := 25 / 10000) (by norm_num) (by norm_num) (by norm_num)
      have hp2775 := rpow_four_fifths_inv_bound (d := 2775) (b := 18 / 10000) (by norm_num) (by norm_num) (by norm_num)
      have hp4001 := rpow_four_fifths_inv_bound (d := 4001) (b := 14 / 10000) (by norm_num) (by norm_num) (by norm_num)
      have hdiv_bound : ∀ d : ℕ, ∀ b : ℝ, 2 ≤ d → ((1 : ℝ) / (d : ℝ)) ^ (4 / 5 : ℝ) ≤ b →
          psi1 ((n / d : ℕ) : ℝ) ≤ (133 / 100 : ℝ) * ((n : ℝ) / (d : ℝ)) +
            10 * b * (n : ℝ) ^ (4 / 5 : ℝ) := by
        intro d b hd hb
        have h1 := hIH_div d hd
        have hrnn : 0 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by positivity
        nlinarith
      have hb10 := hdiv_bound 10 _ (by norm_num) hp10
      have hb50 := hdiv_bound 50 _ (by norm_num) hp50
      have hb100 := hdiv_bound 100 _ (by norm_num) hp100
      have hb260 := hdiv_bound 260 _ (by norm_num) hp260
      have hb530 := hdiv_bound 530 _ (by norm_num) hp530
      have hb650 := hdiv_bound 650 _ (by norm_num) hp650
      have hb1360 := hdiv_bound 1360 _ (by norm_num) hp1360
      have hb1850 := hdiv_bound 1850 _ (by norm_num) hp1850
      have hb2775 := hdiv_bound 2775 _ (by norm_num) hp2775
      have hb4001 := hdiv_bound 4001 _ (by norm_num) hp4001
      push_cast at hb10 hb50 hb100 hb260 hb530 hb650 hb1360 hb1850 hb2775 hb4001
      -- Bound the Range 3 sqrt & rpow terms:
      have hsq4001 : √(n : ℝ) * √((n / 4001 : ℕ) : ℝ) ≤ (n : ℝ) / 6325 * 100 := by
        have hdiv : ((n / 4001 : ℕ) : ℝ) ≤ (n : ℝ) / 4001 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4001)]
          exact_mod_cast Nat.div_mul_le_self n 4001
        have h1 : √((n / 4001 : ℕ) : ℝ) ≤ √(n : ℝ) / √4001 := by
          rw [← Real.sqrt_div hn_pos.le]; exact Real.sqrt_le_sqrt hdiv
        have h4001_lo : (6325 / 100 : ℝ) ≤ √4001 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hinv : 1 / √4001 ≤ 100 / 6325 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6325 / 100) h4001_lo
          linarith [show (1 : ℝ) / (6325 / 100 : ℝ) = 100 / 6325 by norm_num]
        calc √(n : ℝ) * √((n / 4001 : ℕ) : ℝ)
            ≤ √(n : ℝ) * (√(n : ℝ) / √4001) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = (n : ℝ) * (1 / √4001) := by
              rw [show √(n : ℝ) * (√(n : ℝ) / √4001) = (√(n : ℝ) * √(n : ℝ)) * (1 / √4001) by ring,
                Real.mul_self_sqrt hn_pos.le]
          _ ≤ (n : ℝ) * (100 / 6325) := mul_le_mul_of_nonneg_left hinv hn_pos.le
          _ = (n : ℝ) / 6325 * 100 := by ring
      have hrp4001 : √(n : ℝ) * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ) ≤
          (835 / 10000 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
        have hdiv : ((n / 4001 : ℕ) : ℝ) ≤ (n : ℝ) / 4001 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4001)]
          exact_mod_cast Nat.div_mul_le_self n 4001
        have h1 : ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ) ≤
            ((1 : ℝ) / 4001) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := by
          calc ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)
              ≤ ((n : ℝ) / 4001) ^ (3 / 10 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by norm_num)
            _ = (((1 : ℝ) / 4001) * (n : ℝ)) ^ (3 / 10 : ℝ) := by ring_nf
            _ = ((1 : ℝ) / 4001) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) :=
                Real.mul_rpow (by positivity) hn_pos.le
        have h2 : √(n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
        have h3 := rpow_three_tenths_4001_bound
        calc √(n : ℝ) * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)
            ≤ √(n : ℝ) * (((1 : ℝ) / 4001) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = ((1 : ℝ) / 4001) ^ (3 / 10 : ℝ) * (√(n : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)) := by ring
          _ = ((1 : ℝ) / 4001) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by rw [h2]
          _ ≤ (835 / 10000 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
      obtain ⟨hsn_le_n45, hsn_log_le_n45, hlog_le_n⟩ := sublinear_bounds_143743 (n := n) (by omega)
      -- Combine EVERYTHING!
      have hpsi1_bound : psi1 (n : ℝ) ≤
          (1013 / 1000 : ℝ) * (n : ℝ) + (259 / 100 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) +
          (518 / 100 : ℝ) * √(n : ℝ) + 17 * Real.log (n : ℝ) + 7 +
          psi1 ((n / 10 : ℕ) : ℝ) +
          (psi1 ((n / 50 : ℕ) : ℝ) + psi1 ((n / 100 : ℕ) : ℝ) +
            2 * psi1 ((n / 260 : ℕ) : ℝ) + psi1 ((n / 530 : ℕ) : ℝ) +
            psi1 ((n / 650 : ℕ) : ℝ) + psi1 ((n / 1360 : ℕ) : ℝ) +
            psi1 ((n / 1850 : ℕ) : ℝ) + psi1 ((n / 2775 : ℕ) : ℝ)) +
          ((259 / 100 : ℝ) * √(n : ℝ) *
            (2 * (133 / 100 : ℝ) * √((n / 4001 : ℕ) : ℝ) +
              (8 / 3 : ℝ) * 10 * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)) +
            10 * psi1 ((n / 4001 : ℕ) : ℝ)) := by
        linarith only [hL_up, hsplit_sum, hQ1_ge, hQ2_ge, hQ3_ge]
      have hQ3_expand : (259 / 100 : ℝ) * √(n : ℝ) *
            (2 * (133 / 100 : ℝ) * √((n / 4001 : ℕ) : ℝ) +
              (8 / 3 : ℝ) * 10 * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)) ≤
          (259 / 100 : ℝ) * (2 * (133 / 100 : ℝ)) * ((n : ℝ) / 6325 * 100) +
          (259 / 100 : ℝ) * ((8 / 3 : ℝ) * 10) * ((835 / 10000 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ)) := by
        have heq : (259 / 100 : ℝ) * √(n : ℝ) *
            (2 * (133 / 100 : ℝ) * √((n / 4001 : ℕ) : ℝ) +
              (8 / 3 : ℝ) * 10 * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)) =
            (259 / 100 : ℝ) * (2 * (133 / 100 : ℝ)) * (√(n : ℝ) * √((n / 4001 : ℕ) : ℝ)) +
            (259 / 100 : ℝ) * ((8 / 3 : ℝ) * 10) * (√(n : ℝ) * ((n / 4001 : ℕ) : ℝ) ^ (3 / 10 : ℝ)) := by
          ring
        rw [heq]
        linarith only [hsq4001, hrp4001]
      have hn_ge : (143743 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
      have h7_le : (7 : ℝ) ≤ (7 / 143743 : ℝ) * (n : ℝ) := by linarith only [hn_ge]
      have hrnn : 0 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by positivity
      linarith only [hpsi1_bound, hQ3_expand, hb10, hb50, hb100, hb260, hb530, hb650, hb1360, hb1850,
        hb2775, hb4001, hsn_log_le_n45, hsn_le_n45, hlog_le_n, h7_le, hn_pos, hrnn]

end OpenProofs.Lib.Chi4PsiUpper
