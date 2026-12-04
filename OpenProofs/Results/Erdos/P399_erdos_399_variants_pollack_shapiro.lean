import FormalConjectures.ErdosProblems.«399»
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Factorization
import OpenProofs.Lib.ChebyshevExplicit
import OpenProofs.Lib.Chi4DivisorSum
import OpenProofs.Lib.PollackShapiroSmall

/-!
# `Erdos399.erdos_399.variants.pollack_shapiro`

Upstream: `Erdos399.erdos_399.variants.pollack_shapiro` (category research solved), `FormalConjectures/ErdosProblems/399.lean` line 68.
Proof idea: If `n ! + 1 = x ^ 4`, then small cases `n < 4` fail directly, while for `n ≥ 4`
the factorization `n ! = (x ^ 2 - 1) * (x ^ 2 + 1)` forces `x` odd, `v_2(x ^ 2 + 1) = 1`, and
every odd prime dividing `x ^ 2 + 1` to satisfy `p ≡ 1 (mod 4)`. Hence `x ^ 2 + 1 ∣ 2 * A₁(n)`
where `A₁(n)` is the `p ≡ 1 (mod 4)` part of `n !`, giving `n ! < (x ^ 2 + 1) ^ 2 ≤ 4 * A₁(n) ^ 2`,
i.e. `log (n !) < 2 log A₁(n) + 2 log 2`. We refute this for all `n ≥ 4`: for `4 ≤ n ≤ 15000`
via exact arithmetic (`n ≤ 30`) and 39 verified scale-6 integer-log checkpoints
(`OpenProofs.Lib.PollackShapiroSmall`); for `n ≥ 15000` via the exact Dirichlet-convolution
identity `∑_{m=1}^n r(m) log m = ∑_{q=1}^n Λ(q) (1 + χ₄(q)) R(⌊n/q⌋)` (`OpenProofs.Lib.Chi4DivisorSum`),
explicit Dirichlet hyperbola bounds on `R(m)`, exact rational values of `R(m)` for `m ≤ 100`,
and explicit Chebyshev-30 bounds `0.91 x ≤ ψ(x) ≤ 1.13 x` (`OpenProofs.Lib.ChebyshevExplicit`).
-/

open Nat Finset Real ArithmeticFunction
open Erdos399
open OpenProofs.Lib.ChebyshevExplicit (psi_le_113_mul psi_ge_91_mul)
open OpenProofs.Lib.Chi4DivisorSum (chi4 chi4Int r R RInt R_eq_RInt R_nonneg R_zero
  one_add_chi4_nonneg one_add_chi4_le_two chi4_eq_one_of_mod_four_eq_one chi4_eq_zero_of_even
  sum_r_mul_log abs_R_sub_pi_div_four_le pi_div_four_sub_R_le_of_ge_101
  sum_r_mul_log_sub_pi_div_four_le)
open OpenProofs.Lib.PollackShapiroSmall (logA1 pollack_shapiro_ineq_small)

namespace OpenProofs.Erdos399

/- ## Section 1: Arithmetic reduction from `n ! + 1 = x ^ 4` to `log (n !) < 2 log A₁(n) + 2 log 2` -/

private lemma odd_prime_dvd_sq_add_one_mod_four {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ x ^ 2 + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(x : ZMod p), ?_⟩
    have h0 : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination -h0
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  omega

private lemma factorization_two_sq_add_one_of_odd {x : ℕ} (hx : x % 2 = 1) :
    (x ^ 2 + 1).factorization 2 = 1 := by
  have hne : x ^ 2 + 1 ≠ 0 := by positivity
  have hmod : (x ^ 2 + 1) % 4 = 2 := by
    have : x = 2 * (x / 2) + 1 := by omega
    rw [this]
    have hcalc : (2 * (x / 2) + 1) ^ 2 + 1 = 4 * ((x / 2) ^ 2 + x / 2) + 2 := by ring
    omega
  have hd2 : 2 ^ 1 ∣ x ^ 2 + 1 := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ x ^ 2 + 1 := by omega
  have hge : 1 ≤ (x ^ 2 + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hd2
  have hlt : (x ^ 2 + 1).factorization 2 < 2 := by
    by_contra h2
    push Not at h2
    exact hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h2)
  omega

private lemma log_factorial_lt_of_eq_pow_four {n x : ℕ} (hn : 4 ≤ n) (heq : n ! + 1 = x ^ 4) :
    Real.log ((n ! : ℕ) : ℝ) < 2 * logA1 n + 2 * Real.log 2 := by
  have hfac_even : 2 ∣ n ! := Nat.prime_two.dvd_factorial.mpr (by omega)
  have hx_odd : x % 2 = 1 := by
    by_contra h
    have hx2 : 2 ∣ x := by omega
    have hx4 : 2 ∣ x ^ 4 := dvd_pow hx2 (by norm_num)
    rw [← heq] at hx4
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hfac_even).mp hx4
    omega
  have hge1 : 1 ≤ x ^ 2 := by
    have : 1 ≤ x := by omega
    nlinarith
  have hdvd_fac : x ^ 2 + 1 ∣ n ! := by
    refine ⟨x ^ 2 - 1, ?_⟩
    have hmul : (x ^ 2 + 1) * (x ^ 2 - 1) + 1 = x ^ 4 := by
      zify [hge1]; ring
    omega
  let A1 : ℕ := ∏ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 1), p ^ (n !).factorization p
  have hA1_pos : 0 < A1 := by
    dsimp [A1]
    refine Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.1.pos _
  have hA1_ne : 2 * A1 ≠ 0 := by positivity
  have hx2_ne : x ^ 2 + 1 ≠ 0 := by positivity
  have hdvd_2A1 : x ^ 2 + 1 ∣ 2 * A1 := by
    rw [← Nat.factorization_le_iff_dvd hx2_ne hA1_ne]
    intro p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        rw [factorization_two_sq_add_one_of_odd hx_odd,
          Nat.factorization_mul (by norm_num) hA1_pos.ne']
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two]
        omega
      · by_cases hpdvd : p ∣ x ^ 2 + 1
        · have hp1 : p % 4 = 1 := odd_prime_dvd_sq_add_one_mod_four hp hp2 hpdvd
          have hpn : p ≤ n := hp.dvd_factorial.mp (dvd_trans hpdvd hdvd_fac)
          have hmem : p ∈ (Icc 1 n).filter (fun q => q.Prime ∧ q % 4 = 1) := by
            simp only [mem_filter, mem_Icc]; exact ⟨⟨hp.one_le, hpn⟩, hp, hp1⟩
          have hle_fac : (x ^ 2 + 1).factorization p ≤ (n !).factorization p :=
            (Nat.factorization_le_iff_dvd hx2_ne (Nat.factorial_ne_zero n)).mpr hdvd_fac p
          have hpow_dvd : p ^ (n !).factorization p ∣ A1 := Finset.dvd_prod_of_mem _ hmem
          have hfac_A1 : (n !).factorization p ≤ A1.factorization p :=
            (hp.pow_dvd_iff_le_factorization hA1_pos.ne').mp hpow_dvd
          rw [Nat.factorization_mul (by norm_num) hA1_pos.ne']
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
          exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hle_2A1 : x ^ 2 + 1 ≤ 2 * A1 := Nat.le_of_dvd (by positivity) hdvd_2A1
  have hlt_sq : n ! < (2 * A1) ^ 2 := by
    have h1 : n ! < (x ^ 2 + 1) ^ 2 := by
      have : (x ^ 2 + 1) ^ 2 = x ^ 4 + 2 * x ^ 2 + 1 := by ring
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hle_2A1 2)
  have hlogA1 : Real.log (A1 : ℝ) = logA1 n := by
    dsimp [A1]
    unfold logA1
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact_mod_cast (pow_pos (mem_filter.mp hp).2.1.pos _).ne'
  have hltR : ((n ! : ℕ) : ℝ) < (2 * (A1 : ℝ)) ^ 2 := by exact_mod_cast hlt_sq
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), hlogA1] at hlog
  push_cast at hlog
  linarith

/- ## Section 2: Linking `logA1 n` to `∑_{q ∈ S1 n} Λ(q) ⌊n/q⌋` and Abel summation -/

/-- Prime powers `q = p^k ≤ n` with `p ≡ 1 (mod 4)`. -/
private def S1 (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun q => IsPrimePow q ∧ q.minFac % 4 = 1)

/-- Powers of `2` up to `n`. -/
private def S2 (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun q => IsPrimePow q ∧ q.minFac = 2)

/-- Fixed finite set of even powers of small primes `≡ 3 (mod 4)`. -/
private def Q3 : Finset ℕ := {9, 81, 729, 49, 121, 361, 529, 961}

private lemma mem_S1_chi4 {n q : ℕ} (hq : q ∈ S1 n) : chi4 q = 1 := by
  simp only [S1, mem_filter, mem_Icc] at hq
  obtain ⟨_, hpp, hmod⟩ := hq
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hr, hk, rfl⟩ := hpp
  have hp : p.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hr)
  have hmf : (p ^ k).minFac = p := hp.pow_minFac hk.ne'
  rw [hmf] at hmod
  apply chi4_eq_one_of_mod_four_eq_one
  rw [Nat.pow_mod, hmod, one_pow]
  norm_num

private lemma mem_S2_chi4 {n q : ℕ} (hq : q ∈ S2 n) : chi4 q = 0 := by
  simp only [S2, mem_filter, mem_Icc] at hq
  obtain ⟨⟨hq1, _⟩, _, hmf⟩ := hq
  apply chi4_eq_zero_of_even
  rw [← hmf]
  exact Nat.minFac_dvd q

private lemma logA1_eq_sum_S1 (n : ℕ) :
    logA1 n = ∑ q ∈ S1 n, Λ q * ((n / q : ℕ) : ℝ) := by
  unfold logA1
  have hfac_eq : ∀ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 1),
      ((n !).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ k ∈ Icc 1 (Nat.log p n), Λ (p ^ k) * ((n / p ^ k : ℕ) : ℝ) := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp
    have hleg := Nat.factorization_factorial hp.2.1 (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
    rw [hleg, Nat.cast_sum, Finset.sum_mul]
    have hIco : Ico 1 (Nat.log p n + 1) = Icc 1 (Nat.log p n) := rfl
    rw [hIco]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2.1, mul_comm]
  rw [Finset.sum_congr rfl hfac_eq, Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => a.1 ^ a.2) ?_ ?_ ?_ ?_
  · intro ⟨p, k⟩ ha
    simp only [mem_sigma, mem_filter, mem_Icc] at ha
    obtain ⟨⟨⟨_, hpn⟩, hp, hp4⟩, ⟨hk1, hkl⟩⟩ := ha
    have hpk_le : p ^ k ≤ n := Nat.pow_le_of_le_log (by omega) hkl
    have hpk_pos : 1 ≤ p ^ k := one_le_pow₀ hp.one_le
    have hpp : IsPrimePow (p ^ k) := (isPrimePow_pow_iff (by omega)).mpr hp.isPrimePow
    have hmf : (p ^ k).minFac = p := hp.pow_minFac (by omega)
    simp only [S1, mem_filter, mem_Icc]
    exact ⟨⟨hpk_pos, hpk_le⟩, hpp, by rwa [hmf]⟩
  · intro ⟨p₁, k₁⟩ ha₁ ⟨p₂, k₂⟩ ha₂ heq
    simp only [mem_sigma, mem_filter, mem_Icc] at ha₁ ha₂
    have h1 := ha₁.1.2.1.pow_inj' ha₂.1.2.1 (by omega : k₁ ≠ 0) (by omega : k₂ ≠ 0) heq
    rcases h1 with ⟨rfl, rfl⟩
    rfl
  · intro q hq
    simp only [S1, mem_filter, mem_Icc] at hq
    obtain ⟨⟨hq1, hqn⟩, hpp, hmf4⟩ := hq
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hr, hk, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hr)
    have hmf : (p ^ k).minFac = p := hp.pow_minFac hk.ne'
    rw [hmf] at hmf4
    have hpn : p ≤ n := (Nat.le_self_pow hk.ne' p).trans hqn
    have hkl : k ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hqn
    refine ⟨⟨p, k⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_filter, mem_Icc]
    exact ⟨⟨⟨hp.one_le, hpn⟩, hp, hmf4⟩, ⟨by omega, hkl⟩⟩
  · intro ⟨_, _⟩ _; rfl

/-- Abel summation identity for any `f : ℕ → ℝ` with `f 0 = 0`:
`∑_{q=1}^n Λ(q) f(⌊n / q⌋) = ∑_{m=1}^n (f(m) - f(m - 1)) ψ(n / m)`. -/
private lemma sum_vonMangoldt_mul_div (f : ℕ → ℝ) (hf0 : f 0 = 0) (n : ℕ) :
    ∑ q ∈ Icc 1 n, Λ q * f (n / q) =
      ∑ m ∈ Icc 1 n, (f m - f (m - 1)) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) := by
  have htele : ∀ k : ℕ, f k = ∑ m ∈ Icc 1 k, (f m - f (m - 1)) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ← ih]
      simp only [Nat.add_sub_cancel]
      ring
  have h1 : ∑ q ∈ Icc 1 n, Λ q * f (n / q) =
      ∑ q ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / q), Λ q * (f m - f (m - 1)) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [htele (n / q), Finset.mul_sum]
  have h2 : ∑ m ∈ Icc 1 n, (f m - f (m - 1)) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) =
      ∑ m ∈ Icc 1 n, ∑ q ∈ Icc 1 (n / m), Λ q * (f m - f (m - 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hfl : ⌊(n : ℝ) / (m : ℝ)⌋₊ = n / m := Nat.floor_div_eq_div n m
    rw [Chebyshev.psi, hfl, ← Finset.Icc_add_one_left_eq_Ioc]
    simp only [Nat.zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨q, m⟩ ha
    simp only [mem_sigma, mem_Icc] at ha ⊢
    obtain ⟨⟨hq1, hqn⟩, ⟨hm1, hmq⟩⟩ := ha
    have hqm : q * m ≤ n := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hmq
      linarith [Nat.mul_comm m q]
    have hmn : m ≤ n := (Nat.le_mul_of_pos_left m (by omega : 0 < q)).trans hqm
    have hqm' : q ≤ n / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hqm
    exact ⟨⟨hm1, hmn⟩, ⟨hq1, hqm'⟩⟩
  · intro ⟨q₁, m₁⟩ _ ⟨q₂, m₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    cases heq.1; cases heq.2; rfl
  · intro ⟨m, q⟩ hb
    simp only [mem_sigma, mem_Icc] at hb
    obtain ⟨⟨hm1, hmn⟩, ⟨hq1, hqm⟩⟩ := hb
    have hqm_le : q * m ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hqm
    have hqn : q ≤ n := (Nat.le_mul_of_pos_right q (by omega : 0 < m)).trans hqm_le
    have hmq' : m ≤ n / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
      (by rw [Nat.mul_comm]; exact hqm_le)
    refine ⟨⟨q, m⟩, ?_, rfl⟩
    simp only [mem_sigma, mem_Icc]
    exact ⟨⟨hq1, hqn⟩, ⟨hm1, hmq'⟩⟩
  · intro ⟨_, _⟩ _; rfl

/- ## Section 3: Pure-rational `M = 100` loss bound -/

/-- Depth-`d` binary-tree sum over `ℤ` via `Nat.rec` (tiny kernel recursion depth). -/
private def treeSumZ (f : ℕ → ℤ) (d lo : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ)
    (fun lo => f (lo + 1))
    (fun d ih lo => ih lo + ih (lo + 2 ^ d))
    d lo

private lemma treeSumZ_zero (f : ℕ → ℤ) (lo : ℕ) : treeSumZ f 0 lo = f (lo + 1) := rfl

private lemma treeSumZ_succ (f : ℕ → ℤ) (d lo : ℕ) :
    treeSumZ f (d + 1) lo = treeSumZ f d lo + treeSumZ f d (lo + 2 ^ d) := rfl

private lemma treeSumZ_eq (f : ℕ → ℤ) (d lo : ℕ) :
    treeSumZ f d lo = ∑ m ∈ Icc (lo + 1) (lo + 2 ^ d), f m := by
  induction d generalizing lo with
  | zero => simp [treeSumZ_zero]
  | succ d ih =>
    rw [treeSumZ_succ, ih lo, ih (lo + 2 ^ d)]
    have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow]
    have hsplit : Icc (lo + 1) (lo + 2 ^ d + 2 ^ d) =
        Icc (lo + 1) (lo + 2 ^ d) ∪ Icc (lo + 2 ^ d + 1) (lo + 2 ^ d + 2 ^ d) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc (lo + 1) (lo + 2 ^ d)) (Icc (lo + 2 ^ d + 1) (lo + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]

/-- Depth-7 binary-tree evaluation of `RInt m` for `m ≤ 128`, keeping kernel recursion depth tiny. -/
private def RIntFast (m : ℕ) : ℤ :=
  treeSumZ (fun d => chi4Int d * ((m / d : ℕ) : ℤ)) 7 0

private lemma RIntFast_eq {m : ℕ} (hm : m ≤ 128) : RIntFast m = RInt m := by
  unfold RIntFast RInt
  rw [treeSumZ_eq]
  symm
  refine Finset.sum_subset (Icc_subset_Icc_right (by omega)) fun d hd hd' => ?_
  simp only [mem_Icc] at hd hd'
  have hlt : m < d := by omega
  simp [Nat.div_eq_of_lt hlt]

/-- Exact integer upper bound `max(0, 7854 * m - 10000 * RInt m)` representing `10000 * dBound m`
for `1 ≤ m ≤ 100`. -/
private def dBoundZ (m : ℕ) : ℤ :=
  if m = 0 then 0 else max 0 (7854 * (m : ℤ) - 10000 * RIntFast m)

/-- Real piecewise upper bound on `(π / 4) * m - R(m)` for all `m ≥ 0`. -/
private noncomputable def dBound (m : ℕ) : ℝ :=
  if m ≤ 100 then (dBoundZ m : ℝ) / 10000 else (74 / 100 : ℝ) * √(m : ℝ) + 1

private lemma dBound_zero : dBound 0 = 0 := by simp [dBound, dBoundZ]

private lemma dBound_nonneg (m : ℕ) : 0 ≤ dBound m := by
  unfold dBound
  split_ifs
  · unfold dBoundZ
    split_ifs
    · norm_num
    · have h0 : (0 : ℤ) ≤ max 0 (7854 * (m : ℤ) - 10000 * RIntFast m) := le_max_left 0 _
      have hR : (0 : ℝ) ≤ ((max (0 : ℤ) (7854 * (m : ℤ) - 10000 * RIntFast m) : ℤ) : ℝ) := by
        exact_mod_cast h0
      linarith
  · positivity

private lemma pi_div_four_sub_R_le_dBound (m : ℕ) (hm : 1 ≤ m) :
    (π / 4) * (m : ℝ) - R m ≤ dBound m := by
  unfold dBound
  split_ifs with h100
  · unfold dBoundZ
    rw [if_neg (by omega), R_eq_RInt, ← RIntFast_eq (by omega)]
    have hpi : π / 4 < (7854 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmaxZ : 7854 * (m : ℤ) - 10000 * RIntFast m ≤
        max 0 (7854 * (m : ℤ) - 10000 * RIntFast m) := le_max_right 0 _
    have hmaxR : (7854 : ℝ) * (m : ℝ) - 10000 * (RIntFast m : ℝ) ≤
        ((max (0 : ℤ) (7854 * (m : ℤ) - 10000 * RIntFast m) : ℤ) : ℝ) := by
      exact_mod_cast hmaxZ
    nlinarith
  · exact pi_div_four_sub_R_le_of_ge_101 m (by omega)

/-- Integer upper bound (in units of `10⁻⁹`) on the `m`-th Abel-summation term for `1 ≤ m ≤ 100`. -/
private def lossTermZ (m : ℕ) : ℤ :=
  if 1 ≤ m ∧ m ≤ 100 then
    let diff := dBoundZ m - dBoundZ (m - 1)
    if 0 ≤ diff then
      (((113 * diff.toNat * 1000 + (m - 1)) / m : ℕ) : ℤ)
    else
      -(((91 * (-diff).toNat * 1000) / m : ℕ) : ℤ)
  else 0

private lemma treeSumZ_lossTermZ_eq : treeSumZ lossTermZ 7 0 = 199898577 := by decide

private lemma dBoundZ_100_eq : dBoundZ 100 = 0 := by decide

private lemma lossTermZ_bound {m : ℕ} (hm1 : 1 ≤ m) (hm100 : m ≤ 100) :
    (if 0 ≤ dBoundZ m - dBoundZ (m - 1) then (113 / 100 : ℝ) else (91 / 100 : ℝ)) *
      (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) / (m : ℝ) ≤
    ((lossTermZ m : ℤ) : ℝ) / 1000000000 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hloss : lossTermZ m =
      if 0 ≤ dBoundZ m - dBoundZ (m - 1) then
        (((113 * (dBoundZ m - dBoundZ (m - 1)).toNat * 1000 + (m - 1)) / m : ℕ) : ℤ)
      else
        -(((91 * (-(dBoundZ m - dBoundZ (m - 1))).toNat * 1000) / m : ℕ) : ℤ) := by
    unfold lossTermZ
    rw [if_pos ⟨hm1, hm100⟩]
  rw [hloss]
  set diff : ℤ := dBoundZ m - dBoundZ (m - 1)
  by_cases hd : 0 ≤ diff
  · rw [if_pos hd, if_pos hd]
    have hdiff_eq : (diff.toNat : ℤ) = diff := Int.toNat_of_nonneg hd
    have hdiff_R : (diff.toNat : ℝ) = (diff : ℝ) := by exact_mod_cast hdiff_eq
    set a : ℕ := 113 * diff.toNat * 1000
    have hdiv_ge : a ≤ ((a + (m - 1)) / m) * m := by
      have hdm := Nat.div_add_mod (a + (m - 1)) m
      have hml := Nat.mod_lt (a + (m - 1)) (by omega : 0 < m)
      have hcomm : m * ((a + (m - 1)) / m) = ((a + (m - 1)) / m) * m := Nat.mul_comm _ _
      omega
    have hdiv_R : (a : ℝ) ≤ (((a + (m - 1)) / m : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hdiv_ge
    have ha_R : (a : ℝ) = 113 * (diff : ℝ) * 1000 := by
      dsimp [a]; push_cast; rw [hdiff_R]
    rw [ha_R] at hdiv_R
    rw [div_le_iff₀ hm_pos, Int.cast_natCast]
    linarith only [hdiv_R]
  · rw [if_neg hd, if_neg hd]
    have hneg_nn : 0 ≤ -diff := by omega
    have hneg_eq : ((-diff).toNat : ℤ) = -diff := Int.toNat_of_nonneg hneg_nn
    have hneg_R : ((-diff).toNat : ℝ) = -(diff : ℝ) := by exact_mod_cast hneg_eq
    set b : ℕ := 91 * (-diff).toNat * 1000
    have hdiv_le : (b / m) * m ≤ b := Nat.div_mul_le_self b m
    have hdiv_R : ((b / m : ℕ) : ℝ) * (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdiv_le
    have hb_R : (b : ℝ) = 91 * (-(diff : ℝ)) * 1000 := by
      dsimp [b]; push_cast; rw [hneg_R]
    rw [hb_R] at hdiv_R
    rw [div_le_iff₀ hm_pos, Int.cast_neg, Int.cast_natCast]
    linarith only [hdiv_R]

private lemma sum_sqrt_diff_div_le (n : ℕ) (hn : 102 ≤ n) :
    ∑ m ∈ Icc 102 n, (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) / (m : ℝ) ≤ (1 / 10 : ℝ) := by
  have hstep : ∑ m ∈ Icc 102 n, (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) / (m : ℝ) ≤
      ∑ m ∈ Icc 102 n, (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm102 : 102 ≤ m := (mem_Icc.mp hm).1
    have hsm : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
    have hsm1 : (0 : ℝ) < √((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m - 1))
    have hle_sqrt : √((m - 1 : ℕ) : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
    have hdiff_nn : 0 ≤ √(m : ℝ) - √((m - 1 : ℕ) : ℝ) := by linarith
    have heq : 1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ) =
        (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) / (√((m - 1 : ℕ) : ℝ) * √(m : ℝ)) := by
      field_simp [hsm.ne', hsm1.ne']
    rw [heq]
    refine div_le_div_of_nonneg_left hdiff_nn (by positivity) ?_
    have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
    nlinarith
  have htele : ∀ N : ℕ, 102 ≤ N →
      ∑ m ∈ Icc 102 N, (1 / √((m - 1 : ℕ) : ℝ) - 1 / √(m : ℝ)) =
        1 / √(101 : ℝ) - 1 / √(N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 102 ≤ k + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htele n hn] at hstep
  have h101 : (10 : ℝ) ≤ √(101 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hinv101 : 1 / √(101 : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) h101
  have hnn : 0 ≤ 1 / √(n : ℝ) := by positivity
  linarith

/-- Total loss upper bound for `n ≥ 15000`:
`2 * ∑_{q=1}^n Λ(q) * dBound(n / q) ≤ (757 / 1000) * n`. -/
private lemma total_loss_le {n : ℕ} (hn : 15000 ≤ n) :
    2 * ∑ q ∈ Icc 1 n, Λ q * dBound (n / q) ≤ (757 / 1000 : ℝ) * (n : ℝ) := by
  rw [sum_vonMangoldt_mul_div dBound dBound_zero n]
  have hsplit : Icc 1 n = Icc 1 100 ∪ ({101} ∪ Icc 102 n) := by
    ext m; simp only [mem_Icc, mem_union, mem_singleton]; omega
  have hd1 : Disjoint (Icc 1 100) ({101} ∪ Icc 102 n) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [mem_Icc, mem_union, mem_singleton] at h1 h2; omega
  have hd2 : Disjoint ({101} : Finset ℕ) (Icc 102 n) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [mem_singleton, mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  -- Piece A: `m ∈ Icc 1 100`.
  have hA : ∑ m ∈ Icc 1 100, (dBound m - dBound (m - 1)) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) ≤
      ((199898577 : ℝ) / 1000000000) * (n : ℝ) := by
    have hsum_eq : ∑ m ∈ Icc 1 100, lossTermZ m = (199898577 : ℤ) := by
      rw [← treeSumZ_lossTermZ_eq, treeSumZ_eq]
      refine Finset.sum_subset (Icc_subset_Icc_right (by norm_num)) fun m hm hm' => ?_
      simp only [mem_Icc] at hm hm'
      have : ¬ (1 ≤ m ∧ m ≤ 100) := by omega
      simp [lossTermZ, this]
    have hsumR : ∑ m ∈ Icc 1 100, ((lossTermZ m : ℤ) : ℝ) / 1000000000 * (n : ℝ) =
        ((199898577 : ℝ) / 1000000000) * (n : ℝ) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Int.cast_sum, hsum_eq]
      norm_num
    rw [← hsumR]
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hm1, hm100⟩ := mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv_ge100 : (100 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hn' : (15000 : ℝ) ≤ n := by exact_mod_cast hn
      have hm' : (m : ℝ) ≤ 100 := by exact_mod_cast hm100
      linarith only [hn', hm']
    have hpsi_hi := psi_le_113_mul (by linarith only [hdiv_ge100] : (0 : ℝ) ≤ (n : ℝ) / (m : ℝ))
    have hpsi_lo := psi_ge_91_mul hdiv_ge100
    have hd_eq : dBound m - dBound (m - 1) =
        (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) := by
      have h1 : m ≤ 100 := hm100
      have h2 : m - 1 ≤ 100 := by omega
      simp only [dBound, h1, h2, ↓reduceIte, Int.cast_sub]
      ring
    rw [hd_eq]
    have hterm := mul_le_mul_of_nonneg_right (lossTermZ_bound hm1 hm100) hn_nn
    by_cases hdiff : 0 ≤ dBoundZ m - dBoundZ (m - 1)
    · rw [if_pos hdiff] at hterm
      have hdiffR : (0 : ℝ) ≤ ((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) := by exact_mod_cast hdiff
      have hmul1 : (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) ≤
          (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) * ((113 / 100 : ℝ) * ((n : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hpsi_hi (div_nonneg hdiffR (by norm_num))
      have heq : (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) * ((113 / 100 : ℝ) * ((n : ℝ) / (m : ℝ))) =
          (113 / 100 : ℝ) * (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) / (m : ℝ) * (n : ℝ) := by ring
      linarith only [hmul1, heq, hterm]
    · rw [if_neg hdiff] at hterm
      have hdiffR : ((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast (show dBoundZ m - dBoundZ (m - 1) ≤ 0 by omega)
      have hmul1 : (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) ≤
          (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) * ((91 / 100 : ℝ) * ((n : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonpos_left hpsi_lo (div_nonpos_of_nonpos_of_nonneg hdiffR (by norm_num))
      have heq : (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) * ((91 / 100 : ℝ) * ((n : ℝ) / (m : ℝ))) =
          (91 / 100 : ℝ) * (((dBoundZ m - dBoundZ (m - 1) : ℤ) : ℝ) / 10000) / (m : ℝ) * (n : ℝ) := by ring
      linarith only [hmul1, heq, hterm]
  -- Piece B: `m = 101`.
  have hB : (dBound 101 - dBound 100) * Chebyshev.psi ((n : ℝ) / (101 : ℝ)) ≤
      ((84740 / 10000 : ℝ) * (113 / 100 : ℝ) / 101) * (n : ℝ) := by
    have h101_sqrt : √(101 : ℝ) ≤ (101 / 10 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hd101 : dBound 101 - dBound 100 ≤ (84740 / 10000 : ℝ) := by
      have h1 : dBound 101 = (74 / 100 : ℝ) * √(101 : ℝ) + 1 := by
        simp only [dBound, show ¬ (101 ≤ 100) by omega, ↓reduceIte, Nat.cast_ofNat]
      have h2 : dBound 100 = 0 := by
        simp only [dBound, show (100 ≤ 100) by omega, ↓reduceIte, dBoundZ_100_eq, Int.cast_zero, zero_div]
      rw [h1, h2]
      linarith only [h101_sqrt]
    have hpsi_nn : 0 ≤ Chebyshev.psi ((n : ℝ) / 101) := Chebyshev.psi_nonneg _
    have hpsi_hi := psi_le_113_mul (div_nonneg (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) ≤ 101))
    have hmul1 := mul_le_mul_of_nonneg_right hd101 hpsi_nn
    have hmul2 := mul_le_mul_of_nonneg_left hpsi_hi (by norm_num : (0 : ℝ) ≤ 84740 / 10000)
    linarith only [hmul1, hmul2]
  -- Piece C: `m ∈ Icc 102 n`.
  have hC : ∑ m ∈ Icc 102 n, (dBound m - dBound (m - 1)) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) ≤
      ((74 / 100 : ℝ) * (113 / 100 : ℝ) / 10) * (n : ℝ) := by
    have hstep : ∑ m ∈ Icc 102 n, (dBound m - dBound (m - 1)) * Chebyshev.psi ((n : ℝ) / (m : ℝ)) ≤
        (74 / 100 : ℝ) * (113 / 100 : ℝ) * (n : ℝ) *
          ∑ m ∈ Icc 102 n, (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) / (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm102 : 102 ≤ m := (mem_Icc.mp hm).1
      have hd_eq : dBound m - dBound (m - 1) = (74 / 100 : ℝ) * (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) := by
        have h1 : ¬ m ≤ 100 := by omega
        have h2 : ¬ m - 1 ≤ 100 := by omega
        simp only [dBound, h1, h2, ↓reduceIte]
        ring
      rw [hd_eq]
      have hdiff_nn : 0 ≤ √(m : ℝ) - √((m - 1 : ℕ) : ℝ) := by
        have hsq := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ))
        linarith only [hsq]
      have hpsi_hi := psi_le_113_mul (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))
      have hmul := mul_le_mul_of_nonneg_left hpsi_hi
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 74 / 100) hdiff_nn)
      have heq : (74 / 100 : ℝ) * (√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) * ((113 / 100 : ℝ) * ((n : ℝ) / (m : ℝ))) =
          (74 / 100 : ℝ) * (113 / 100 : ℝ) * (n : ℝ) * ((√(m : ℝ) - √((m - 1 : ℕ) : ℝ)) / (m : ℝ)) := by ring
      linarith only [hmul, heq]
    have hsum10 := sum_sqrt_diff_div_le n (by omega)
    have hnn : 0 ≤ (74 / 100 : ℝ) * (113 / 100 : ℝ) * (n : ℝ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg n)
    have hmul := mul_le_mul_of_nonneg_left hsum10 hnn
    linarith only [hstep, hmul]
  have hrat : (2 : ℝ) * ((199898577 : ℝ) / 1000000000 +
      ((84740 / 10000 : ℝ) * (113 / 100 : ℝ) / 101) +
      ((74 / 100 : ℝ) * (113 / 100 : ℝ) / 10)) ≤ (757 / 1000 : ℝ) := by
    norm_num
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcomb := mul_le_mul_of_nonneg_right hrat hn_nn
  linarith only [hA, hB, hC, hcomb]

/- ## Section 4: Lower bounds on the `p = 2` and `Q3` gain terms -/

/-- Geometric sum `∑_{k=1}^L (1 / √2)^k ≤ 5 / 2`. -/
private lemma sum_inv_sqrt_two_pow_le (L : ℕ) :
    ∑ k ∈ Icc 1 L, ((1 : ℝ) / √2) ^ k ≤ 5 / 2 := by
  have hrt2_lo : (141 / 100 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt2_pos : (0 : ℝ) < √2 := by linarith
  have hr_pos : (0 : ℝ) < 1 / √2 := by positivity
  have hr_lt1 : (1 : ℝ) / √2 < 1 := by rw [div_lt_one hrt2_pos]; linarith
  have htele : ∀ M : ℕ, (1 - 1 / √2) * ∑ k ∈ Icc 1 M, ((1 : ℝ) / √2) ^ k =
      1 / √2 - ((1 : ℝ) / √2) ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), mul_add, ih, pow_succ]
      ring
  have h1 := htele L
  have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / √2) ^ (L + 1) := by positivity
  have hbound : (1 - 1 / √2) * ∑ k ∈ Icc 1 L, ((1 : ℝ) / √2) ^ k ≤ 1 / √2 := by linarith
  have hcoef : (1 - 1 / √2) * (5 / 2 : ℝ) ≥ 1 / √2 := by
    have hmul : (1 - 1 / √2) * (5 / 2 : ℝ) - 1 / √2 = (5 * √2 - 7) / (2 * √2) := by
      field_simp [hrt2_pos.ne']; ring
    rw [ge_iff_le, ← sub_nonneg, hmul]
    exact div_nonneg (by linarith) (by positivity)
  nlinarith

/-- Lower bound on `∑_{q ∈ S2 n} Λ(q) * R(n / q)` for `n ≥ 2`. -/
private lemma term2_ge {n : ℕ} (hn : 2 ≤ n) :
    (π / 4) * Real.log 2 * (n : ℝ) - (π / 4) * (2 * Real.log 2 + Real.log (n : ℝ)) -
      Real.log 2 * ((85 / 100 : ℝ) * (5 / 2 : ℝ) * √(n : ℝ)) - Real.log (n : ℝ) ≤
    ∑ q ∈ S2 n, Λ q * R (n / q) := by
  let L := Nat.log 2 n
  have hL1 : 1 ≤ L := by
    dsimp [L]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  -- Biject `Icc 1 L` with `S2 n` via `k ↦ 2^k`.
  have hbij : ∑ q ∈ S2 n, Λ q * R (n / q) = ∑ k ∈ Icc 1 L, Real.log 2 * R (n / 2 ^ k) := by
    symm
    refine Finset.sum_bij (fun k _ => 2 ^ k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc] at hk
      simp only [S2, mem_filter, mem_Icc]
      refine ⟨⟨one_le_pow₀ (by norm_num), Nat.pow_le_of_le_log (by omega) hk.2⟩,
        (isPrimePow_pow_iff (by omega)).mpr Nat.prime_two.isPrimePow,
        Nat.prime_two.pow_minFac (by omega)⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.pow_right_injective (by norm_num) heq
    · intro q hq
      simp only [S2, mem_filter, mem_Icc] at hq
      obtain ⟨⟨hq1, hqn⟩, hpp, hmf⟩ := hq
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hr, hk, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hr)
      rw [hp.pow_minFac hk.ne'] at hmf
      subst hmf
      exact ⟨k, mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le (by norm_num) hqn⟩, rfl⟩
    · intro k hk
      have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
  rw [hbij, ← Finset.mul_sum]
  -- Bound each `R (n / 2^k)` from below.
  have hR_sum : ∑ k ∈ Icc 1 L, ((π / 4) * ((n : ℝ) / (2 : ℝ) ^ k - 1) -
        ((85 / 100 : ℝ) * (√(n : ℝ) * ((1 : ℝ) / √2) ^ k) + 1)) ≤
      ∑ k ∈ Icc 1 L, R (n / 2 ^ k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h2k_le : 2 ^ k ≤ n := Nat.pow_le_of_le_log (by omega) (mem_Icc.mp hk).2
    have hdiv1 : 1 ≤ n / 2 ^ k := Nat.div_pos h2k_le (by positivity)
    have hR := (abs_le.mp (abs_R_sub_pi_div_four_le (n / 2 ^ k) hdiv1)).1
    have hfl_ge : (n : ℝ) / (2 : ℝ) ^ k - 1 ≤ ((n / 2 ^ k : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := n) (b := 2 ^ k) (by positivity)
      have hcast : (n : ℝ) < ((n / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k := by exact_mod_cast this
      linarith
    have hsq2k : √((2 : ℝ) ^ k) = (√2) ^ k := by
      have hgen : ∀ j : ℕ, √((2 : ℝ) ^ j) = (√2) ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
      exact hgen k
    have hsq_le : √((n / 2 ^ k : ℕ) : ℝ) ≤ √(n : ℝ) * ((1 : ℝ) / √2) ^ k := by
      have hdiv_le : ((n / 2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n (2 ^ k)
      calc √((n / 2 ^ k : ℕ) : ℝ)
          ≤ √((n : ℝ) / (2 : ℝ) ^ k) := Real.sqrt_le_sqrt hdiv_le
        _ = √(n : ℝ) / √((2 : ℝ) ^ k) := Real.sqrt_div (Nat.cast_nonneg n) _
        _ = √(n : ℝ) / (√2) ^ k := by rw [hsq2k]
        _ = √(n : ℝ) * ((1 : ℝ) / √2) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]
    have hpi4_pos : 0 < π / 4 := by linarith [Real.pi_gt_d4]
    nlinarith
  -- Evaluate the geometric sums.
  have hgeom2 : ∑ k ∈ Icc 1 L, ((n : ℝ) / (2 : ℝ) ^ k) = (n : ℝ) * (1 - 1 / (2 : ℝ) ^ L) := by
    have hg : ∀ M : ℕ, ∑ k ∈ Icc 1 M, ((1 : ℝ) / (2 : ℝ) ^ k) = 1 - 1 / (2 : ℝ) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, pow_succ]
        field_simp
        ring
    have heq : ∑ k ∈ Icc 1 L, ((n : ℝ) / (2 : ℝ) ^ k) = (n : ℝ) * ∑ k ∈ Icc 1 L, ((1 : ℝ) / (2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq, hg L]
  have h2L_ge : (n : ℝ) / (2 : ℝ) ^ L ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hcast : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hlt
    rw [pow_succ] at hcast
    linarith
  have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hle : (2 : ℝ) ^ L ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow] at hlog
  have hsum_split : ∑ k ∈ Icc 1 L, ((π / 4) * ((n : ℝ) / (2 : ℝ) ^ k - 1) -
        ((85 / 100 : ℝ) * (√(n : ℝ) * ((1 : ℝ) / √2) ^ k) + 1)) =
      (π / 4) * ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ L) - (L : ℝ)) -
        ((85 / 100 : ℝ) * √(n : ℝ) * ∑ k ∈ Icc 1 L, ((1 : ℝ) / √2) ^ k + (L : ℝ)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hgeom2]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    ring
  rw [hsum_split] at hR_sum
  have hrt2_sum := sum_inv_sqrt_two_pow_le L
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi4_pos : 0 < π / 4 := by linarith [Real.pi_gt_d4]
  have h1 : (n : ℝ) - 2 ≤ (n : ℝ) * (1 - 1 / (2 : ℝ) ^ L) := by
    have : (n : ℝ) * (1 - 1 / (2 : ℝ) ^ L) = (n : ℝ) - (n : ℝ) / (2 : ℝ) ^ L := by ring
    linarith
  have h2 : (π / 4) * ((n : ℝ) - 2 - (L : ℝ)) - ((85 / 100 : ℝ) * √(n : ℝ) * (5 / 2 : ℝ) + (L : ℝ)) ≤
      ∑ k ∈ Icc 1 L, R (n / 2 ^ k) := by
    have hsn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left h2 hlog2_pos.le
  nlinarith

/-- Helper: lower bound on `2 * log p * R (n / q)` where `q = r * r`, `1 ≤ r`, and `q ≤ n`. -/
private lemma q3_term_ge {n p q r : ℕ} (hq : q = r * r) (hr : 1 ≤ r) (hqn : q ≤ n) :
    2 * Real.log (p : ℝ) * ((π / 4) * ((n : ℝ) / (q : ℝ)) -
      ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / (r : ℝ) + 1)) ≤
    2 * Real.log (p : ℝ) * R (n / q) := by
  subst hq
  have hq : 1 ≤ r * r := Nat.mul_pos (by omega) (by omega)
  have hdiv1 : 1 ≤ n / (r * r) := Nat.div_pos hqn (by omega)
  have hR := (abs_le.mp (abs_R_sub_pi_div_four_le (n / (r * r)) hdiv1)).1
  have hfl_ge : (n : ℝ) / ((r * r : ℕ) : ℝ) - 1 ≤ ((n / (r * r) : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := n) (b := r * r) (by omega)
    have hcast : (n : ℝ) < ((n / (r * r) : ℕ) : ℝ) * ((r * r : ℕ) : ℝ) + ((r * r : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hsq_le : √((n / (r * r) : ℕ) : ℝ) ≤ √(n : ℝ) / (r : ℝ) := by
    have hdiv_le : ((n / (r * r) : ℕ) : ℝ) ≤ (n : ℝ) / ((r * r : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n (r * r)
    have hsqr : √((r * r : ℕ) : ℝ) = (r : ℝ) := by
      push_cast
      exact Real.sqrt_mul_self (Nat.cast_nonneg r)
    calc √((n / (r * r) : ℕ) : ℝ)
        ≤ √((n : ℝ) / ((r * r : ℕ) : ℝ)) := Real.sqrt_le_sqrt hdiv_le
      _ = √(n : ℝ) / √((r * r : ℕ) : ℝ) := Real.sqrt_div (Nat.cast_nonneg n) _
      _ = √(n : ℝ) / (r : ℝ) := by rw [hsqr]
  have hpi4_pos : 0 < π / 4 := by linarith [Real.pi_gt_d4]
  have hinner : (π / 4) * ((n : ℝ) / ((r * r : ℕ) : ℝ)) -
      ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / (r : ℝ) + 1) ≤ R (n / (r * r)) := by
    rw [mul_div_assoc]
    nlinarith
  exact mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * Real.log (p : ℝ))

/-- Prime logarithm bounds via small powers of `2`. -/
private lemma log_prime_bounds :
    (19 / 12 : ℝ) * Real.log 2 < Real.log 3 ∧ Real.log 3 < (8 / 5 : ℝ) * Real.log 2 ∧
    (14 / 5 : ℝ) * Real.log 2 < Real.log 7 ∧ Real.log 7 < (20 / 7 : ℝ) * Real.log 2 ∧
    (24 / 7 : ℝ) * Real.log 2 < Real.log 11 ∧ Real.log 11 < (7 / 2 : ℝ) * Real.log 2 ∧
    (21 / 5 : ℝ) * Real.log 2 < Real.log 19 ∧ Real.log 19 < (9 / 2 : ℝ) * Real.log 2 ∧
    (9 / 2 : ℝ) * Real.log 2 < Real.log 23 ∧ Real.log 23 < (14 / 3 : ℝ) * Real.log 2 ∧
    (24 / 5 : ℝ) * Real.log 2 < Real.log 31 ∧ Real.log 31 < (5 : ℝ) * Real.log 2 := by
  have log_pow_lt : ∀ (a b c d : ℕ), 0 < a → 0 < c → a ^ b < c ^ d →
      (b : ℝ) * Real.log (a : ℝ) < (d : ℝ) * Real.log (c : ℝ) := by
    intro a b c d ha hc hlt
    have hR : ((a : ℝ) ^ b) < ((c : ℝ) ^ d) := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hR
    rwa [Real.log_pow, Real.log_pow] at hlog
  have h3lo := log_pow_lt 2 19 3 12 (by norm_num) (by norm_num) (by norm_num)
  have h3hi := log_pow_lt 3 10 2 16 (by norm_num) (by norm_num) (by norm_num)
  have h7lo := log_pow_lt 2 14 7 5 (by norm_num) (by norm_num) (by norm_num)
  have h7hi := log_pow_lt 7 7 2 20 (by norm_num) (by norm_num) (by norm_num)
  have h11lo := log_pow_lt 2 24 11 7 (by norm_num) (by norm_num) (by norm_num)
  have h11hi := log_pow_lt 11 2 2 7 (by norm_num) (by norm_num) (by norm_num)
  have h19lo := log_pow_lt 2 21 19 5 (by norm_num) (by norm_num) (by norm_num)
  have h19hi := log_pow_lt 19 2 2 9 (by norm_num) (by norm_num) (by norm_num)
  have h23lo := log_pow_lt 2 9 23 2 (by norm_num) (by norm_num) (by norm_num)
  have h23hi := log_pow_lt 23 3 2 14 (by norm_num) (by norm_num) (by norm_num)
  have h31lo := log_pow_lt 2 24 31 5 (by norm_num) (by norm_num) (by norm_num)
  have h31hi := log_pow_lt 31 1 2 5 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h3lo h3hi h7lo h7hi h11lo h11hi h19lo h19hi h23lo h23hi h31lo h31hi
  refine ⟨by linarith [h3lo], by linarith [h3hi], by linarith [h7lo], by linarith [h7hi],
    by linarith [h11lo], by linarith [h11hi], by linarith [h19lo], by linarith [h19hi],
    by linarith [h23lo], by linarith [h23hi], by linarith [h31lo], by linarith [h31hi]⟩

/-- Evaluate `∑_{q ∈ Q3} Λ(q) (1 + χ₄(q)) R(n / q)` and bound it from below for `n ≥ 15000`. -/
private lemma term3_ge {n : ℕ} (hn : 15000 ≤ n) :
    (3355 / 10000 : ℝ) * (n : ℝ) - (248 / 100 : ℝ) * √(n : ℝ) - 65 ≤
      ∑ q ∈ Q3, Λ q * (1 + chi4 q) * R (n / q) := by
  have heval : ∑ q ∈ Q3, Λ q * (1 + chi4 q) * R (n / q) =
      2 * Real.log 3 * R (n / 9) + 2 * Real.log 3 * R (n / 81) +
      2 * Real.log 3 * R (n / 729) + 2 * Real.log 7 * R (n / 49) +
      2 * Real.log 11 * R (n / 121) + 2 * Real.log 19 * R (n / 361) +
      2 * Real.log 23 * R (n / 529) + 2 * Real.log 31 * R (n / 961) := by
    unfold Q3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have hL : ∀ p k : ℕ, p.Prime → k ≠ 0 → Λ (p ^ k) = Real.log (p : ℝ) := fun p k hp hk => by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
    have h9 : Λ 9 = Real.log 3 := by simpa using hL 3 2 (by decide) (by norm_num)
    have h81 : Λ 81 = Real.log 3 := by simpa using hL 3 4 (by decide) (by norm_num)
    have h729 : Λ 729 = Real.log 3 := by simpa using hL 3 6 (by decide) (by norm_num)
    have h49 : Λ 49 = Real.log 7 := by simpa using hL 7 2 (by decide) (by norm_num)
    have h121 : Λ 121 = Real.log 11 := by simpa using hL 11 2 (by decide) (by norm_num)
    have h361 : Λ 361 = Real.log 19 := by simpa using hL 19 2 (by decide) (by norm_num)
    have h529 : Λ 529 = Real.log 23 := by simpa using hL 23 2 (by decide) (by norm_num)
    have h961 : Λ 961 = Real.log 31 := by simpa using hL 31 2 (by decide) (by norm_num)
    have hc9 : chi4 9 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc81 : chi4 81 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc729 : chi4 729 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc49 : chi4 49 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc121 : chi4 121 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc361 : chi4 361 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc529 : chi4 529 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    have hc961 : chi4 961 = 1 := chi4_eq_one_of_mod_four_eq_one (by decide)
    rw [h9, h81, h729, h49, h121, h361, h529, h961,
      hc9, hc81, hc729, hc49, hc121, hc361, hc529, hc961]
    ring
  rw [heval]
  have h9 := q3_term_ge (n := n) (p := 3) (q := 9) (r := 3) rfl (by omega) (by omega)
  have h81 := q3_term_ge (n := n) (p := 3) (q := 81) (r := 9) rfl (by omega) (by omega)
  have h729 := q3_term_ge (n := n) (p := 3) (q := 729) (r := 27) rfl (by omega) (by omega)
  have h49 := q3_term_ge (n := n) (p := 7) (q := 49) (r := 7) rfl (by omega) (by omega)
  have h121 := q3_term_ge (n := n) (p := 11) (q := 121) (r := 11) rfl (by omega) (by omega)
  have h361 := q3_term_ge (n := n) (p := 19) (q := 361) (r := 19) rfl (by omega) (by omega)
  have h529 := q3_term_ge (n := n) (p := 23) (q := 529) (r := 23) rfl (by omega) (by omega)
  have h961 := q3_term_ge (n := n) (p := 31) (q := 961) (r := 31) rfl (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h9 h81 h729 h49 h121 h361 h529 h961
  obtain ⟨h3lo, h3hi, h7lo, h7hi, h11lo, h11hi, h19lo, h19hi, h23lo, h23hi, h31lo, h31hi⟩ := log_prime_bounds
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hpi_lo : (7853 / 10000 : ℝ) < π / 4 := by linarith only [Real.pi_gt_d4]
  have hpi_hi : π / 4 < (7854 / 10000 : ℝ) := by linarith only [Real.pi_lt_d4]
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsn_nn : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
  -- Group the `n` coefficient, `√n` coefficient, and constant term separately.
  have hmain : (3355 / 10000 : ℝ) * (n : ℝ) ≤
      (π / 4) * (2 * Real.log 3 * (1 / 9 + 1 / 81 + 1 / 729) +
        2 * Real.log 7 * (1 / 49) + 2 * Real.log 11 * (1 / 121) +
        2 * Real.log 19 * (1 / 361) + 2 * Real.log 23 * (1 / 529) +
        2 * Real.log 31 * (1 / 961)) * (n : ℝ) := by
    have hcoeff : (3355 / 10000 : ℝ) ≤
        (π / 4) * (2 * Real.log 3 * (1 / 9 + 1 / 81 + 1 / 729) +
          2 * Real.log 7 * (1 / 49) + 2 * Real.log 11 * (1 / 121) +
          2 * Real.log 19 * (1 / 361) + 2 * Real.log 23 * (1 / 529) +
          2 * Real.log 31 * (1 / 961)) := by
      have hsum_lo : (4273 / 10000 : ℝ) ≤
          2 * Real.log 3 * (1 / 9 + 1 / 81 + 1 / 729) +
          2 * Real.log 7 * (1 / 49) + 2 * Real.log 11 * (1 / 121) +
          2 * Real.log 19 * (1 / 361) + 2 * Real.log 23 * (1 / 529) +
          2 * Real.log 31 * (1 / 961) := by
        linarith only [h3lo, h7lo, h11lo, h19lo, h23lo, h31lo, hl2_lo]
      nlinarith only [hsum_lo, hpi_lo]
    exact mul_le_mul_of_nonneg_right hcoeff hn_nn
  have herr_sqrt : (2 * Real.log 3 * (1 / 3 + 1 / 9 + 1 / 27) +
        2 * Real.log 7 * (1 / 7) + 2 * Real.log 11 * (1 / 11) +
        2 * Real.log 19 * (1 / 19) + 2 * Real.log 23 * (1 / 23) +
        2 * Real.log 31 * (1 / 31)) * ((85 / 100 : ℝ) * √(n : ℝ)) ≤ (248 / 100 : ℝ) * √(n : ℝ) := by
    have hcoeff : (2 * Real.log 3 * (1 / 3 + 1 / 9 + 1 / 27) +
        2 * Real.log 7 * (1 / 7) + 2 * Real.log 11 * (1 / 11) +
        2 * Real.log 19 * (1 / 19) + 2 * Real.log 23 * (1 / 23) +
        2 * Real.log 31 * (1 / 31)) * (85 / 100 : ℝ) ≤ 248 / 100 := by
      linarith only [h3hi, h7hi, h11hi, h19hi, h23hi, h31hi, hl2_hi]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hsn_nn
    linarith only [hmul]
  have herr_const : (2 * Real.log 3 * 3 + 2 * Real.log 7 + 2 * Real.log 11 +
        2 * Real.log 19 + 2 * Real.log 23 + 2 * Real.log 31) * (π / 4 + 1) ≤ 65 := by
    have hsum_hi : 2 * Real.log 3 * 3 + 2 * Real.log 7 + 2 * Real.log 11 +
        2 * Real.log 19 + 2 * Real.log 23 + 2 * Real.log 31 ≤ 36 := by
      linarith only [h3hi, h7hi, h11hi, h19hi, h23hi, h31hi, hl2_hi]
    have hsum_nn : 0 ≤ 2 * Real.log 3 * 3 + 2 * Real.log 7 + 2 * Real.log 11 +
        2 * Real.log 19 + 2 * Real.log 23 + 2 * Real.log 31 := by
      linarith only [h3lo, h7lo, h11lo, h19lo, h23lo, h31lo, hl2_lo]
    nlinarith only [hsum_hi, hsum_nn, hpi_hi]
  have halg :
      2 * Real.log 3 * ((π / 4) * ((n : ℝ) / 9) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 3 + 1)) +
      2 * Real.log 3 * ((π / 4) * ((n : ℝ) / 81) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 9 + 1)) +
      2 * Real.log 3 * ((π / 4) * ((n : ℝ) / 729) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 27 + 1)) +
      2 * Real.log 7 * ((π / 4) * ((n : ℝ) / 49) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 7 + 1)) +
      2 * Real.log 11 * ((π / 4) * ((n : ℝ) / 121) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 11 + 1)) +
      2 * Real.log 19 * ((π / 4) * ((n : ℝ) / 361) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 19 + 1)) +
      2 * Real.log 23 * ((π / 4) * ((n : ℝ) / 529) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 23 + 1)) +
      2 * Real.log 31 * ((π / 4) * ((n : ℝ) / 961) - ((π / 4) + (85 / 100 : ℝ) * √(n : ℝ) / 31 + 1)) =
      (π / 4) * (2 * Real.log 3 * (1 / 9 + 1 / 81 + 1 / 729) +
        2 * Real.log 7 * (1 / 49) + 2 * Real.log 11 * (1 / 121) +
        2 * Real.log 19 * (1 / 361) + 2 * Real.log 23 * (1 / 529) +
        2 * Real.log 31 * (1 / 961)) * (n : ℝ) -
      (2 * Real.log 3 * (1 / 3 + 1 / 9 + 1 / 27) +
        2 * Real.log 7 * (1 / 7) + 2 * Real.log 11 * (1 / 11) +
        2 * Real.log 19 * (1 / 19) + 2 * Real.log 23 * (1 / 23) +
        2 * Real.log 31 * (1 / 31)) * ((85 / 100 : ℝ) * √(n : ℝ)) -
      (2 * Real.log 3 * 3 + 2 * Real.log 7 + 2 * Real.log 11 +
        2 * Real.log 19 + 2 * Real.log 23 + 2 * Real.log 31) * (π / 4 + 1) := by
    ring
  linarith only [h9, h81, h729, h49, h121, h361, h529, h961, halg, hmain, herr_sqrt, herr_const]

/- ## Section 5: Large-`n` theorem (`n ≥ 15000`) and final theorem -/

private lemma pollack_shapiro_ineq_large {n : ℕ} (hn : 15000 ≤ n) :
    2 * logA1 n + 2 * Real.log 2 ≤ Real.log ((n ! : ℕ) : ℝ) := by
  -- Step 1: Upper bound on `∑ r(m) log m` from summation by parts.
  have hLHS := sum_r_mul_log_sub_pi_div_four_le n (by omega)
  -- Step 2: Split `∑_{q=1}^n Λ(q) (1 + χ₄(q)) R(n/q)` over disjoint `S1 n`, `S2 n`, `Q3`.
  have hS1_sub : S1 n ⊆ Icc 1 n := filter_subset _ _
  have hS2_sub : S2 n ⊆ Icc 1 n := filter_subset _ _
  have hQ3_sub : Q3 ⊆ Icc 1 n := by
    intro q hq
    simp only [Q3, mem_insert, mem_singleton] at hq
    simp only [mem_Icc]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd12 : Disjoint (S1 n) (S2 n) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [S1, S2, mem_filter] at h1 h2; omega
  have hQ3_mf : ∀ q ∈ Q3, q.minFac % 4 = 3 := by
    have hpow : ∀ p k : ℕ, p.Prime → k ≠ 0 → p % 4 = 3 → (p ^ k).minFac % 4 = 3 := by
      intro p k hp hk h3; rwa [hp.pow_minFac hk]
    intro q hq
    simp only [Q3, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpow 3 2 (by decide) (by norm_num) (by norm_num)
    · exact hpow 3 4 (by decide) (by norm_num) (by norm_num)
    · exact hpow 3 6 (by decide) (by norm_num) (by norm_num)
    · exact hpow 7 2 (by decide) (by norm_num) (by norm_num)
    · exact hpow 11 2 (by decide) (by norm_num) (by norm_num)
    · exact hpow 19 2 (by decide) (by norm_num) (by norm_num)
    · exact hpow 23 2 (by decide) (by norm_num) (by norm_num)
    · exact hpow 31 2 (by decide) (by norm_num) (by norm_num)
  have hd13 : Disjoint (S1 n) Q3 := by
    rw [Finset.disjoint_left]; intro q h1 h3
    have hmf1 : q.minFac % 4 = 1 := (mem_filter.mp h1).2.2
    have hmf3 := hQ3_mf q h3
    omega
  have hd23 : Disjoint (S2 n) Q3 := by
    rw [Finset.disjoint_left]; intro q h2 h3
    have hmf2 : q.minFac = 2 := (mem_filter.mp h2).2.2
    have hmf3 := hQ3_mf q h3
    omega
  have hRHS_ge : (∑ q ∈ S1 n, Λ q * (1 + chi4 q) * R (n / q)) +
        (∑ q ∈ S2 n, Λ q * (1 + chi4 q) * R (n / q)) +
        (∑ q ∈ Q3, Λ q * (1 + chi4 q) * R (n / q)) ≤
      ∑ q ∈ Icc 1 n, Λ q * (1 + chi4 q) * R (n / q) := by
    have hunion : S1 n ∪ S2 n ∪ Q3 ⊆ Icc 1 n :=
      Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hQ3_sub
    have hge : ∑ q ∈ S1 n ∪ S2 n ∪ Q3, Λ q * (1 + chi4 q) * R (n / q) ≤
        ∑ q ∈ Icc 1 n, Λ q * (1 + chi4 q) * R (n / q) :=
      Finset.sum_le_sum_of_subset_of_nonneg hunion fun q _ _ =>
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (one_add_chi4_nonneg q))
          (R_nonneg (n / q))
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12] at hge
    exact hge
  -- Rewrite the `S1 n` and `S2 n` sums.
  have hT1_eq : ∑ q ∈ S1 n, Λ q * (1 + chi4 q) * R (n / q) =
      2 * ∑ q ∈ S1 n, Λ q * R (n / q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_S1_chi4 hq]; ring
  have hT2_eq : ∑ q ∈ S2 n, Λ q * (1 + chi4 q) * R (n / q) =
      ∑ q ∈ S2 n, Λ q * R (n / q) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_S2_chi4 hq]; ring
  -- Lower bound on `T1`: `2 * ∑_{q ∈ S1 n} Λ(q) R(n/q) ≥ (π/2) logA1 n - total_loss`.
  have hT1_ge : (π / 4) * (2 * logA1 n) - (757 / 1000 : ℝ) * (n : ℝ) ≤
      ∑ q ∈ S1 n, Λ q * (1 + chi4 q) * R (n / q) := by
    rw [hT1_eq, logA1_eq_sum_S1]
    have hdiff_le : ∑ q ∈ S1 n, Λ q * ((π / 4) * ((n / q : ℕ) : ℝ) - R (n / q)) ≤
        ∑ q ∈ Icc 1 n, Λ q * dBound (n / q) := by
      calc ∑ q ∈ S1 n, Λ q * ((π / 4) * ((n / q : ℕ) : ℝ) - R (n / q))
          ≤ ∑ q ∈ S1 n, Λ q * dBound (n / q) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqn : q ≤ n := (mem_Icc.mp (mem_filter.mp hq).1).2
            have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
            have hdiv1 : 1 ≤ n / q := Nat.div_pos hqn (by omega)
            exact mul_le_mul_of_nonneg_left (pi_div_four_sub_R_le_dBound (n / q) hdiv1)
              ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ ∑ q ∈ Icc 1 n, Λ q * dBound (n / q) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun q _ _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (dBound_nonneg _)
    have hloss := total_loss_le hn
    have hlin : ∑ q ∈ S1 n, Λ q * ((π / 4) * ((n / q : ℕ) : ℝ) - R (n / q)) =
        (π / 4) * (∑ q ∈ S1 n, Λ q * ((n / q : ℕ) : ℝ)) - ∑ q ∈ S1 n, Λ q * R (n / q) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith
  have hT2_ge := term2_ge (n := n) (by omega)
  have hT3_ge := term3_ge hn
  have hid := sum_r_mul_log n
  -- Step 3: Linearize all sublinear terms for `n ≥ 15000`.
  have hn_ge : (15000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsn_ge : (12247 / 100 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    linarith [show ((12247 / 100 : ℝ)) ^ 2 ≤ 15000 by norm_num]
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := by linarith
  have hsn_le_n : √(n : ℝ) ≤ (100 / 12247 : ℝ) * (n : ℝ) := by
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hlog15k : Real.log 15000 < (9618 / 1000 : ℝ) := by
    have hpowN : (15000 : ℕ) ^ 8 < (2 : ℕ) ^ 111 := by norm_num
    have hpow : (15000 : ℝ) ^ 8 < (2 : ℝ) ^ 111 := by exact_mod_cast hpowN
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have h2 := Real.log_two_lt_d9
    linarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (9618 / 15000000 : ℝ) * (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 15000))
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
    linarith
  -- Key trick: `√n * log n = 2 √n * log (√n) ≤ (9618 / 1000) / (12247 / 100) * n`.
  have hsn_log_le : √(n : ℝ) * Real.log (n : ℝ) ≤ (9618 / 122470 : ℝ) * (n : ℝ) := by
    have hlog_sn : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
      have hsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      conv_lhs => rw [hsq]
      rw [Real.log_pow]; norm_num
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsn_pos (by norm_num : (0 : ℝ) < 12247 / 100))
    rw [Real.log_div hsn_pos.ne' (by norm_num)] at h1
    have hlog_s0 : Real.log (12247 / 100 : ℝ) ≤ Real.log 15000 / 2 := by
      have hsq : ((12247 / 100 : ℝ)) ^ 2 ≤ 15000 := by norm_num
      have h := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hlog_bound : Real.log (n : ℝ) ≤ (9618 / 1000 : ℝ) - 2 + (200 / 12247 : ℝ) * √(n : ℝ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_bound hsn_pos.le
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hpi_lo : (7853 / 10000 : ℝ) < π / 4 := by linarith [Real.pi_gt_d4]
  have hpi_hi : π / 4 < (7854 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < π / 4 := by linarith
  -- Put everything together to get `(π / 4) * (2 logA1 n + 2 log 2) ≤ (π / 4) * log (n !)`.
  have hfinal : (π / 4) * (2 * logA1 n + 2 * Real.log 2) ≤ (π / 4) * Real.log ((n ! : ℕ) : ℝ) := by
    have hcomb : (π / 4) * (2 * logA1 n) - (757 / 1000 : ℝ) * (n : ℝ) +
        ((π / 4) * Real.log 2 * (n : ℝ) - (π / 4) * (2 * Real.log 2 + Real.log (n : ℝ)) -
          Real.log 2 * ((85 / 100 : ℝ) * (5 / 2 : ℝ) * √(n : ℝ)) - Real.log (n : ℝ)) +
        ((3355 / 10000 : ℝ) * (n : ℝ) - (248 / 100 : ℝ) * √(n : ℝ) - 65) ≤
        (π / 4) * Real.log ((n ! : ℕ) : ℝ) +
          ((85 / 100 : ℝ) * √(n : ℝ) + 1) * Real.log (n : ℝ) +
            (17 / 10 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) + 1 := by
      linarith [hLHS, hRHS_ge, hT1_ge, hT2_ge, hT3_ge, hid, hT2_eq]
    have hgap : (π / 4) * (2 * Real.log 2) +
        ((85 / 100 : ℝ) * √(n : ℝ) + 1) * Real.log (n : ℝ) +
          (17 / 10 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) + 1 +
        (π / 4) * (2 * Real.log 2 + Real.log (n : ℝ)) +
          Real.log 2 * ((85 / 100 : ℝ) * (5 / 2 : ℝ) * √(n : ℝ)) + Real.log (n : ℝ) +
        (248 / 100 : ℝ) * √(n : ℝ) + 65 ≤
        ((π / 4) * Real.log 2 + (3355 / 10000 : ℝ) - (757 / 1000 : ℝ)) * (n : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hmain_lo : (1228 / 10000 : ℝ) * (n : ℝ) ≤
          ((π / 4) * Real.log 2 + (3355 / 10000 : ℝ) - (757 / 1000 : ℝ)) * (n : ℝ) := by
        have : (1228 / 10000 : ℝ) ≤ (π / 4) * Real.log 2 + (3355 / 10000 : ℝ) - (757 / 1000 : ℝ) := by
          nlinarith
        nlinarith
      nlinarith
    linarith
  exact le_of_mul_le_mul_left hfinal hpi_pos

theorem erdos_399.variants.pollack_shapiro (n x : ℕ) : n ! + 1 ≠ x ^ 4 := by
  intro heq
  rcases lt_or_ge n 4 with hn4 | hn4
  · -- Small cases `n ∈ {0, 1, 2, 3}`: `n ! + 1 ∈ {2, 2, 3, 7}`, none is a 4th power.
    have hle7 : x ^ 4 ≤ 7 := by
      have : n ! + 1 ≤ 7 := by interval_cases n <;> decide
      omega
    have hge2 : 2 ≤ x ^ 4 := by
      have : 1 ≤ n ! := Nat.factorial_pos n
      omega
    have hxlt2 : x < 2 := by
      by_contra hx2
      push Not at hx2
      have : 2 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
      omega
    interval_cases x <;> omega
  · have hlt := log_factorial_lt_of_eq_pow_four hn4 heq
    have hge : 2 * logA1 n + 2 * Real.log 2 ≤ Real.log ((n ! : ℕ) : ℝ) := by
      rcases le_or_gt n 15000 with hsmall | hlarge
      · exact pollack_shapiro_ineq_small hn4 hsmall
      · exact pollack_shapiro_ineq_large (by omega)
    linarith

end OpenProofs.Erdos399
