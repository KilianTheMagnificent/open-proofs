import FormalConjectures.ErdosProblems.«413»
import OpenProofs.Lib.BarrierSieveOps

/-!
# `Erdos413.erdos_413.parts.ii`

Upstream: `Erdos413.erdos_413.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/413.lean` line 88.
Proof idea: For any sufficiently large `K ≥ 100`, set `W₀ = K^4`, `W = W₀#`, `X = 2^(2^K)`,
`R_j = 2^⌊2^K / (100 j^2)⌋` for `1 ≤ j ≤ K`, and `Z_k = 2^⌊(2^K + 1) / (20 k)⌋`. On integers
`n ∈ (X, 2X]` with `W ∣ n`, we place a `K`-dimensional Maynard-type sieve weight `w(n)` whose
transform is a product of quadratic ramps `(1 - log r_j / log R_j)_+^2`. Since `W ∣ n`, every
shift `n - k` has at most `k` prime factors `≤ W₀`, and deterministically at most `40 k` prime
factors `> Z_k`. Using exact matrix diagonalization, monotonicity, and Markov's inequality on the
second falling moment for primes in `(W₀, R_k]` (`1 ≤ k ≤ K`) and the `k`-th falling moment for
primes in `(R_k, Z_k]` (`1 ≤ k ≤ K`) and good primes in `(W₀, Z_k]` (`K < k ≤ Kmax`), the total
sieve weight of integers violating `ω(n - k) ≤ 10000 k` is strictly less than the total weight,
yielding a `(1/10000)`-barrier in `(X, 2X]` for every `K ≥ 100`.
-/

open ArithmeticFunction Finset Real
open scoped omega Omega
open Erdos413 OpenProofs.Lib.BarrierMertens OpenProofs.Lib.BarrierSieveCore OpenProofs.Lib.BarrierSieveOps

namespace OpenProofs.Erdos413

/- Elementary numeric and combinatorial helpers -/

private lemma p413_poly_le_two_pow {K : ℕ} (hK : 100 ≤ K) :
    10000 * K ^ 10 ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 10 ≤ 2 * k ^ 10 := by
      have h1 : (k + 1) * 100 ≤ 101 * k := by omega
      have h2 : ((k + 1) * 100) ^ 10 ≤ (101 * k) ^ 10 := Nat.pow_le_pow_left h1 10
      have h3 : 101 ^ 10 ≤ 2 * 100 ^ 10 := by norm_num
      have h4 : (k + 1) ^ 10 * 100 ^ 10 ≤ (2 * k ^ 10) * 100 ^ 10 := by
        calc (k + 1) ^ 10 * 100 ^ 10 = ((k + 1) * 100) ^ 10 := (mul_pow _ _ _).symm
          _ ≤ (101 * k) ^ 10 := h2
          _ = 101 ^ 10 * k ^ 10 := mul_pow _ _ _
          _ ≤ (2 * 100 ^ 10) * k ^ 10 := Nat.mul_le_mul_right _ h3
          _ = (2 * k ^ 10) * 100 ^ 10 := by ring
      exact Nat.le_of_mul_le_mul_right h4 (by positivity)
    calc 10000 * (k + 1) ^ 10 ≤ 10000 * (2 * k ^ 10) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (10000 * k ^ 10) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma p413_exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  have h2 := one_div_le_one_div_of_le hpos h1
  simpa [one_div] using h2

private lemma p413_choose_mul_factorial_ge (C k : ℕ) (hC : 2 ≤ C) :
    (((C - 1) * k : ℕ) : ℝ) ^ k ≤ (Nat.choose (C * k) k : ℝ) * (k.factorial : ℝ) := by
  have hdesc : ∀ j : ℕ, j ≤ k → ((C - 1) * k) ^ j ≤ (C * k).descFactorial j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      have hfactor : (C - 1) * k ≤ C * k - j := by
        have h1 : (C - 1) * k + k = C * k := by
          calc (C - 1) * k + k = (C - 1 + 1) * k := by ring
            _ = C * k := by rw [Nat.sub_add_cancel (by omega)]
        omega
      exact Nat.mul_le_mul hfactor (ih (by omega))
  have hnat : ((C - 1) * k) ^ k ≤ Nat.choose (C * k) k * k.factorial := by
    conv_rhs => rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact hdesc k le_rfl
  exact_mod_cast hnat

private lemma p413_card_powersetCard_le_pow {P : Finset ℕ} {Z k : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z) :
    (P.powersetCard k).card ≤ Z ^ k := by
  have hle : (P.powersetCard k).card ≤ (Finset.Icc 1 (Z ^ k)).card := by
    refine Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Finset.one_le_prod' fun p hp => (hP p (hS.1 hp)).1.one_le, ?_⟩
      calc ∏ p ∈ S, p ≤ ∏ _p ∈ S, Z := Finset.prod_le_prod' fun p hp => (hP p (hS.1 hp)).2
        _ = Z ^ S.card := Finset.prod_const Z
        _ = Z ^ k := by rw [hS.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
      dsimp at heq
      have h1 := primeFactors_prod_primes fun p hp => (hP p (hS₁.1 hp)).1
      have h2 := primeFactors_prod_primes fun p hp => (hP p (hS₂.1 hp)).1
      rw [← h1, ← h2, heq]
  simpa using hle

private lemma p413_geom10 (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 / 10 : ℝ) ^ k ≤ 1 / 9 := by
  have hshift : ∑ k ∈ Finset.Icc 1 N, (1 / 10 : ℝ) ^ k =
      (1 / 10 : ℝ) * ∑ m ∈ Finset.range N, (1 / 10 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
    · intro m hm; simp only [mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [mem_Icc] at hk
      have hsub : k - 1 + 1 = k := by omega
      conv_lhs => rw [← hsub, pow_succ']
  rw [hshift, geom_sum_eq (by norm_num : (1 / 10 : ℝ) ≠ 1)]
  have hval : (1 / 10 : ℝ) * (((1 / 10 : ℝ) ^ N - 1) / ((1 / 10 : ℝ) - 1)) =
      (1 - (1 / 10 : ℝ) ^ N) / 9 := by ring
  have hnonneg : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ N := by positivity
  linarith

/-- Weighted Markov inequality for prime divisors in a given finset `U` of primes. -/
private lemma p413_weighted_markov_primes {I U : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ I, 0 ≤ w n) (hU : ∀ p ∈ U, p.Prime)
    (k t M : ℕ) (hpos : ∀ n ∈ I, 1 ≤ n - k) :
    (Nat.choose M t : ℝ) *
      ∑ n ∈ I.filter (fun n => M ≤ ((n - k).primeFactors.filter (· ∈ U)).card), w n ≤
      ∑ S ∈ U.powersetCard t, ∑ n ∈ I.filter (fun n => (∏ p ∈ S, p) ∣ n - k), w n := by
  have h1 : (Nat.choose M t : ℝ) *
      ∑ n ∈ I.filter (fun n => M ≤ ((n - k).primeFactors.filter (· ∈ U)).card), w n ≤
      ∑ n ∈ I, w n * ((((n - k).primeFactors.filter (· ∈ U)).powersetCard t).card : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ I.filter (fun n => M ≤ ((n - k).primeFactors.filter (· ∈ U)).card),
            (Nat.choose M t : ℝ) * w n
        ≤ ∑ n ∈ I.filter (fun n => M ≤ ((n - k).primeFactors.filter (· ∈ U)).card),
            w n * ((((n - k).primeFactors.filter (· ∈ U)).powersetCard t).card : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter] at hn
          rw [Finset.card_powersetCard, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose t hn.2) (hw n hn.1)
      _ ≤ ∑ n ∈ I, w n * ((((n - k).primeFactors.filter (· ∈ U)).powersetCard t).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n hn _ => mul_nonneg (hw n hn) (Nat.cast_nonneg _)
  have h2 : ∑ n ∈ I, w n * ((((n - k).primeFactors.filter (· ∈ U)).powersetCard t).card : ℝ) =
      ∑ S ∈ U.powersetCard t, ∑ n ∈ I.filter (fun n => (∏ p ∈ S, p) ∣ n - k), w n := by
    have hinner : ∀ n ∈ I,
        w n * ((((n - k).primeFactors.filter (· ∈ U)).powersetCard t).card : ℝ) =
        ∑ S ∈ U.powersetCard t, if (∏ p ∈ S, p) ∣ n - k then w n else 0 := by
      intro n hn
      have hn0 : n - k ≠ 0 := by have := hpos n hn; omega
      have hsub : ((n - k).primeFactors.filter (· ∈ U)).powersetCard t =
          (U.powersetCard t).filter (fun S => (∏ p ∈ S, p) ∣ n - k) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hSU, hcard⟩
          refine ⟨⟨fun p hp => (Finset.mem_filter.mp (hSU hp)).2, hcard⟩, ?_⟩
          apply prod_dvd_of_pairwise_coprime
          · intro p hp
            exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hSU hp)).1
          · intro p₁ hp₁ p₂ hp₂ hne
            have h1' := hU p₁ (Finset.mem_filter.mp (hSU hp₁)).2
            have h2' := hU p₂ (Finset.mem_filter.mp (hSU hp₂)).2
            exact (h1'.coprime_iff_not_dvd).mpr fun hd =>
              hne ((Nat.prime_dvd_prime_iff_eq h1' h2').mp hd)
        · rintro ⟨⟨hSU, hcard⟩, hdvd⟩
          refine ⟨fun p hp => Finset.mem_filter.mpr ⟨?_, hSU hp⟩, hcard⟩
          rw [Nat.mem_primeFactors]
          exact ⟨hU p (hSU hp), dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd, hn0⟩
      rw [hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_filter]
  linarith

private lemma p413_bad_primes_card_le {K k Z : ℕ} (hK : 100 ≤ K) (hKk : K < k) :
    (((Finset.Ioc (K ^ 4) Z).filter Nat.Prime).filter
      (fun p => ∃ j : Fin K, p ∣ k - (j.1 + 1))).card ≤ k := by
  set B := ((Finset.Ioc (K ^ 4) Z).filter Nat.Prime).filter
    (fun p => ∃ j : Fin K, p ∣ k - (j.1 + 1))
  by_cases hkW : k ≤ K ^ 4
  · have hemp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [B, mem_filter, mem_Ioc] at hp
      obtain ⟨j, hpd⟩ := hp.2
      have hpos : 0 < k - (j.1 + 1) := by have := j.2; omega
      have hle : p ≤ k - (j.1 + 1) := Nat.le_of_dvd hpos hpd
      omega
    rw [hemp]; simp
  push Not at hkW
  have hprod_dvd : (∏ p ∈ B, p) ∣ ∏ j : Fin K, (k - (j.1 + 1)) := by
    apply prod_dvd_of_pairwise_coprime
    · intro p hp
      obtain ⟨j, hpd⟩ := (Finset.mem_filter.mp hp).2
      exact dvd_trans hpd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    · intro p₁ hp₁ p₂ hp₂ hne
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      exact (h1.coprime_iff_not_dvd).mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp hd)
  have hrhs_pos : 0 < ∏ j : Fin K, (k - (j.1 + 1)) :=
    Finset.prod_pos fun j _ => by have := j.2; omega
  have h2pow : 2 ^ B.card ≤ k ^ K := by
    calc 2 ^ B.card = ∏ _p ∈ B, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      _ ≤ ∏ j : Fin K, (k - (j.1 + 1)) := Nat.le_of_dvd hrhs_pos hprod_dvd
      _ ≤ ∏ _j : Fin K, k := Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
      _ = k ^ K := by simp
  have hkK_le : k ^ K ≤ 2 ^ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlog_le : (K : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log 2 := by
      set u := (k : ℝ) ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hk_pos _
      have hu4 : u ^ 4 = (k : ℝ) := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
        norm_num
      have hlogk : Real.log (k : ℝ) ≤ 4 * u := by
        calc Real.log (k : ℝ) = Real.log (u ^ 4) := by rw [hu4]
          _ = 4 * Real.log u := by rw [Real.log_pow]; ring
          _ ≤ 4 * u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
      have hKu : (K : ℝ) ≤ u := by
        have h1 : (K : ℝ) ^ 4 ≤ u ^ 4 := by
          rw [hu4]; exact_mod_cast hkW.le
        by_contra hlt
        push Not at hlt
        have : u ^ 4 < (K : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
        linarith
      have hu_ge : (100 : ℝ) ≤ u := le_trans (by exact_mod_cast hK) hKu
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hu2_ge : (10000 : ℝ) ≤ u ^ 2 := by nlinarith
      have hu2 : 4 * u ^ 2 ≤ (1 / 2 : ℝ) * u ^ 4 := by
        have h4eq : u ^ 4 = u ^ 2 * u ^ 2 := by ring
        rw [h4eq]; nlinarith
      calc (K : ℝ) * Real.log (k : ℝ)
          ≤ u * (4 * u) := mul_le_mul hKu hlogk (Real.log_natCast_nonneg k) hu_pos.le
        _ = 4 * u ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * (k : ℝ) := by rw [← hu4]; exact hu2
        _ ≤ (k : ℝ) * Real.log 2 := by nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [show (K : ℝ) * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ K) by rw [Real.log_pow],
        show (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) by rw [Real.log_pow],
        Real.exp_log (pow_pos hk_pos K), Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans h2pow hkK_le)

private lemma p413_coprimeU_le_720_coordI {K e : ℕ} (hK : 100 ≤ K) (he : 100 * K ^ 8 ≤ e) :
    coprimeU (primorial (K ^ 4)) (2 ^ e) ≤ 720 * coordI (primorial (K ^ 4)) (2 ^ e) := by
  set W₀ := K ^ 4
  set W := primorial W₀
  have hW₀1 : 1 ≤ W₀ := Nat.one_le_pow 4 K (by omega)
  have hW1 : 1 ≤ W := primorial_pos W₀
  have hW_le : W ≤ 2 ^ (2 * W₀) := by
    calc W ≤ 4 ^ W₀ := primorial_le_four_pow W₀
      _ = (2 ^ 2) ^ W₀ := by norm_num
      _ = 2 ^ (2 * W₀) := (pow_mul 2 2 W₀).symm
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have he100 : 100 ≤ e := le_trans (by have : 1 ≤ K ^ 8 := Nat.one_le_pow 8 K (by omega); omega) he
  have hK4_le : 2 * W₀ ≤ e / 4 := by
    dsimp [W₀]
    have h1 : 8 * K ^ 4 ≤ 100 * K ^ 8 := by
      have : K ^ 4 ≤ K ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  -- Lower bound on coordI W (2 ^ e)
  have hI_lower : (1 / 80 : ℝ) * ((W.totient : ℝ) / (W : ℝ)) * Real.log ((2 ^ e : ℕ) : ℝ) ≤
      coordI W (2 ^ e) := by
    set Y := 2 ^ (e / 2)
    have h1 : (1 / 16 : ℝ) * coprimeU W Y ≤ coordI W (2 ^ e) :=
      coordI_ge_coprimeU_half (by omega)
    have h2 : ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((Y / W : ℕ) : ℝ) - 1) ≤ coprimeU W Y :=
      (sum_inv_coprime_ge hW1).trans (sum_inv_coprime_le_coprimeU W Y)
    have hYW : 2 ^ (e / 4) ≤ Y / W := by
      rw [Nat.le_div_iff_mul_le hW1]
      calc 2 ^ (e / 4) * W ≤ 2 ^ (e / 4) * 2 ^ (2 * W₀) := Nat.mul_le_mul_left _ hW_le
        _ = 2 ^ (e / 4 + 2 * W₀) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (e / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlog_YW : (1 / 5 : ℝ) * Real.log ((2 ^ e : ℕ) : ℝ) ≤ Real.log ((Y / W : ℕ) : ℝ) - 1 := by
      have hlog_ge : ((e / 4 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((Y / W : ℕ) : ℝ) := by
        calc ((e / 4 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 ^ (e / 4) : ℕ) : ℝ) := by
              push_cast; rw [Real.log_pow]
          _ ≤ Real.log ((Y / W : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hYW)
      have he4 : (e : ℝ) / 4 - 1 ≤ ((e / 4 : ℕ) : ℝ) := by
        have hnat : e < 4 * (e / 4 + 1) := by omega
        have hcast : (e : ℝ) < 4 * (((e / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        linarith
      have hlogR : Real.log ((2 ^ e : ℕ) : ℝ) = (e : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]
      have heR : (100 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he100
      rw [hlogR]
      nlinarith
    have htot_nonneg : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
    have h3 : (1 / 5 : ℝ) * ((W.totient : ℝ) / (W : ℝ)) * Real.log ((2 ^ e : ℕ) : ℝ) ≤
        ((W.totient : ℝ) / (W : ℝ)) * (Real.log ((Y / W : ℕ) : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left hlog_YW htot_nonneg
      linarith
    linarith
  -- Upper bound on coprimeU W (2 ^ e)
  have hU_upper : coprimeU W (2 ^ e) ≤
      9 * ((W.totient : ℝ) / (W : ℝ)) * Real.log ((2 ^ e : ℕ) : ℝ) := by
    have h1 := coprimeU_le_three_mul_sum_inv_coprime W (2 ^ e)
    have h2 := sum_inv_coprime_le hW1 (Nat.one_le_pow e 2 (by norm_num))
    have hlogW : 1 + Real.log (W : ℝ) ≤ ((W.totient : ℝ) / (W : ℝ)) * Real.log ((2 ^ e : ℕ) : ℝ) := by
      have hlw : Real.log (W : ℝ) ≤ (2 * (W₀ : ℝ)) * Real.log 2 := by
        calc Real.log (W : ℝ) ≤ Real.log ((2 ^ (2 * W₀) : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast hW1) (by exact_mod_cast hW_le)
          _ = (2 * (W₀ : ℝ)) * Real.log 2 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      have htot := totient_primorial_div_ge hW₀1
      have hlogR : Real.log ((2 ^ e : ℕ) : ℝ) = (e : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]
      have heK : (100 : ℝ) * (W₀ : ℝ) ^ 2 ≤ (e : ℝ) := by
        have hnat : 100 * W₀ ^ 2 = 100 * K ^ 8 := by dsimp [W₀]; ring
        rw [← hnat] at he
        exact_mod_cast he
      have hW₀_ge : (1 : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast hW₀1
      have hprod_ge : 69 * (W₀ : ℝ) ≤ ((W.totient : ℝ) / (W : ℝ)) * Real.log ((2 ^ e : ℕ) : ℝ) := by
        have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by linarith
        have h1' : (1 : ℝ) / (W₀ : ℝ) * (69 * (W₀ : ℝ) ^ 2) ≤
            ((W.totient : ℝ) / (W : ℝ)) * Real.log ((2 ^ e : ℕ) : ℝ) := by
          apply mul_le_mul htot _ (by positivity) (by positivity)
          rw [hlogR]; nlinarith
        have hEq : (1 : ℝ) / (W₀ : ℝ) * (69 * (W₀ : ℝ) ^ 2) = 69 * (W₀ : ℝ) := by field_simp
        linarith
      nlinarith
    have h1_le : (1 : ℝ) ≤ Real.log ((2 ^ e : ℕ) : ℝ) := by
      have hlogR : Real.log ((2 ^ e : ℕ) : ℝ) = (e : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]
      have heR : (100 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he100
      rw [hlogR]; nlinarith
    have htot_nonneg : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
    nlinarith
  linarith

/- Parameters and basic bounds for a fixed scale `K ≥ 100` -/

private def p413_e (K : ℕ) (j : Fin K) : ℕ := 2 ^ K / (100 * (j.1 + 1) ^ 2)
private def p413_R (K : ℕ) (j : Fin K) : ℕ := 2 ^ (p413_e K j)
private def p413_Kmax (K : ℕ) : ℕ := (2 ^ K + 1) / 20
private def p413_f (K k : ℕ) : ℕ := (2 ^ K + 1) / (20 * k)
private def p413_Z (K k : ℕ) : ℕ := 2 ^ (p413_f K k)

private noncomputable def p413_lam (K : ℕ) : (Fin K → ℕ) → ℝ :=
  lamFromY K (primorial (K ^ 4)) (p413_R K) (yTuple K (primorial (K ^ 4)) (p413_R K))

private def p413_I (K : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ (2 ^ K)) (2 * 2 ^ (2 ^ K))).filter (fun n => primorial (K ^ 4) ∣ n)

private noncomputable def p413_w (K : ℕ) (n : ℕ) : ℝ :=
  (sieveEval K (primorial (K ^ 4)) (p413_R K) (p413_lam K) n) ^ 2

private noncomputable def p413_S₀ (K : ℕ) : ℝ :=
  ∑ n ∈ p413_I K, p413_w K n

private lemma p413_W₀_ge_two {K : ℕ} (hK : 100 ≤ K) : 2 ≤ K ^ 4 := by
  calc 2 ≤ K := by omega
    _ = K ^ 1 := (pow_one K).symm
    _ ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma p413_K_le_W₀ (K : ℕ) : K ≤ K ^ 4 :=
  Nat.le_self_pow (by norm_num) K

private lemma p413_e_ge {K : ℕ} (hK : 100 ≤ K) (j : Fin K) :
    100 * K ^ 8 ≤ p413_e K j := by
  unfold p413_e
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hj : j.1 + 1 ≤ K := j.2
  have hj2 : (j.1 + 1) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hj 2
  calc 100 * K ^ 8 * (100 * (j.1 + 1) ^ 2)
      ≤ 100 * K ^ 8 * (100 * K ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj2)
    _ = 10000 * K ^ 10 := by ring
    _ ≤ 2 ^ K := p413_poly_le_two_pow hK

private lemma p413_e_pos {K : ℕ} (hK : 100 ≤ K) (j : Fin K) : 1 ≤ p413_e K j :=
  le_trans (by have : 1 ≤ K ^ 8 := Nat.one_le_pow 8 K (by omega); omega) (p413_e_ge hK j)

private lemma p413_R_ge_two {K : ℕ} (hK : 100 ≤ K) (j : Fin K) : 2 ≤ p413_R K j := by
  unfold p413_R
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (p413_e K j) := Nat.pow_le_pow_right (by norm_num) (p413_e_pos hK j)

private lemma p413_K_lt_Kmax {K : ℕ} (hK : 100 ≤ K) : K < p413_Kmax K := by
  unfold p413_Kmax
  have hpoly := p413_poly_le_two_pow hK
  have hK1 : K ≤ K ^ 10 := Nat.le_self_pow (by norm_num) K
  omega

private lemma p413_Kmax_lt_X {K : ℕ} : p413_Kmax K < 2 ^ (2 ^ K) := by
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
  have h1 : p413_Kmax K ≤ 2 ^ K := by unfold p413_Kmax; omega
  have h2 : 2 ^ K < 2 ^ (2 ^ K) := Nat.lt_two_pow_self
  omega

private lemma p413_KW_ratio {K : ℕ} (hK : 100 ≤ K) :
    (K : ℝ) ^ 2 / (((K ^ 4 : ℕ) : ℝ) - 1) ≤ 1 / 100 := by
  have hKR : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK2 : (10000 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hK4eq : ((K ^ 4 : ℕ) : ℝ) = (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := by push_cast; ring
  have hW₀R : (100 : ℝ) * (K : ℝ) ^ 2 + 1 ≤ ((K ^ 4 : ℕ) : ℝ) := by rw [hK4eq]; nlinarith
  have hden : (0 : ℝ) < ((K ^ 4 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((K ^ 4 : ℕ) : ℝ) := by exact_mod_cast p413_W₀_ge_two hK
    linarith
  rw [div_le_iff₀ hden]; linarith

private lemma p413_exp_le {K : ℕ} (hK : 100 ≤ K) :
    Real.exp ((K : ℝ) ^ 2 / (((K ^ 4 : ℕ) : ℝ) - 1)) ≤ 11 / 10 := by
  have hratio := p413_KW_ratio hK
  have h1 := p413_exp_le_inv_one_sub (by linarith : (K : ℝ) ^ 2 / (((K ^ 4 : ℕ) : ℝ) - 1) < 1)
  have h2 : (1 : ℝ) / (1 - (K : ℝ) ^ 2 / (((K ^ 4 : ℕ) : ℝ) - 1)) ≤ 1 / (1 - 1 / 100) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma p413_one_add_KW_sq {K : ℕ} (hK : 100 ≤ K) :
    (1 + (K : ℝ) / ((K ^ 4 : ℕ) : ℝ)) ^ 2 ≤ 103 / 100 := by
  have hKR : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK2 : (10000 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hK4eq : ((K ^ 4 : ℕ) : ℝ) = (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := by push_cast; ring
  have hW₀pos : (0 : ℝ) < ((K ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < K ^ 4 by have := p413_W₀_ge_two hK; omega)
  have h1 : (K : ℝ) / ((K ^ 4 : ℕ) : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hW₀pos, hK4eq]
    have hK3 : (10000 : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h0 : (0 : ℝ) ≤ (K : ℝ) / ((K ^ 4 : ℕ) : ℝ) := by positivity
  nlinarith

private lemma p413_R_prod6_le {K : ℕ} :
    (∏ j : Fin K, (p413_R K j : ℝ)) ^ 6 ≤ (2 : ℝ) ^ (2 ^ K / 8) := by
  have hsum_e : ∑ j : Fin K, p413_e K j ≤ 2 ^ K / 50 := by
    have hsumR : ∑ j : Fin K, (p413_e K j : ℝ) ≤ (2 ^ K : ℝ) / 50 := by
      calc ∑ j : Fin K, (p413_e K j : ℝ)
          ≤ ∑ j : Fin K, ((2 ^ K : ℝ) / (100 * ((j.1 + 1 : ℕ) : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum; intro j _
            unfold p413_e
            have hden : (0 : ℝ) < (100 * ((j.1 + 1 : ℕ) : ℝ) ^ 2) := by positivity
            rw [le_div_iff₀ hden]
            have hnat : (2 ^ K / (100 * (j.1 + 1) ^ 2)) * (100 * (j.1 + 1) ^ 2) ≤ 2 ^ K :=
              Nat.div_mul_le_self _ _
            exact_mod_cast hnat
        _ = ((2 ^ K : ℝ) / 100) * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((j : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
            · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
            · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
            · intro m hm
              rw [Finset.mem_Icc] at hm
              exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
            · intro j _; ring
        _ ≤ ((2 ^ K : ℝ) / 100) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le K) (by positivity)
        _ = (2 ^ K : ℝ) / 50 := by ring
    have hnat : (∑ j : Fin K, p413_e K j) * 50 ≤ 2 ^ K := by
      have h1 : ((∑ j : Fin K, p413_e K j : ℕ) : ℝ) * 50 ≤ (2 ^ K : ℝ) := by
        rw [Nat.cast_sum]; linarith
      exact_mod_cast h1
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr hnat
  have hnat : (∏ j : Fin K, p413_R K j) ^ 6 ≤ 2 ^ (2 ^ K / 8) := by
    calc (∏ j : Fin K, p413_R K j) ^ 6 = (2 ^ (∑ j : Fin K, p413_e K j)) ^ 6 := by
          unfold p413_R; rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (6 * ∑ j : Fin K, p413_e K j) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ K / 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa only [Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] using
    (show (((∏ j : Fin K, p413_R K j) ^ 6 : ℕ) : ℝ) ≤ ((2 ^ (2 ^ K / 8) : ℕ) : ℝ) by
      exact_mod_cast hnat)

private lemma p413_XW_big {K : ℕ} (hK : 100 ≤ K) :
    (2 : ℝ) ^ (2 ^ K / 4) ≤ ((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ) := by
  have hW1 : 1 ≤ primorial (K ^ 4) := primorial_pos (K ^ 4)
  have hWpos : (0 : ℝ) < (primorial (K ^ 4) : ℝ) := by exact_mod_cast hW1
  rw [le_div_iff₀ hWpos]
  have hW_le : primorial (K ^ 4) ≤ 2 ^ (2 * K ^ 4) := by
    calc primorial (K ^ 4) ≤ 4 ^ (K ^ 4) := primorial_le_four_pow (K ^ 4)
      _ = (2 ^ 2) ^ (K ^ 4) := by norm_num
      _ = 2 ^ (2 * K ^ 4) := (pow_mul 2 2 (K ^ 4)).symm
  have hpoly := p413_poly_le_two_pow hK
  have h2W : 2 * K ^ 4 ≤ 2 ^ K / 2 := by
    have : K ^ 4 ≤ K ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnat : 2 ^ (2 ^ K / 4) * primorial (K ^ 4) ≤ 2 ^ (2 ^ K) := by
    calc 2 ^ (2 ^ K / 4) * primorial (K ^ 4)
        ≤ 2 ^ (2 ^ K / 4) * 2 ^ (2 * K ^ 4) := Nat.mul_le_mul_left _ hW_le
      _ = 2 ^ (2 ^ K / 4 + 2 * K ^ 4) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast hnat

private lemma p413_err_tiny {K : ℕ} (hK : 100 ≤ K) :
    (2 : ℝ) ^ (2 ^ K / 10) * (∏ j : Fin K, (p413_R K j : ℝ)) ^ 6 ≤
      (1 / 1000 : ℝ) * (((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ)) := by
  have h1 : (2 : ℝ) ^ (2 ^ K / 10) * (∏ j : Fin K, (p413_R K j : ℝ)) ^ 6 ≤
      (2 : ℝ) ^ (2 ^ K / 10 + 2 ^ K / 8) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left p413_R_prod6_le (by positivity)
  have h2 : (2 : ℝ) ^ (2 ^ K / 10 + 2 ^ K / 8) * 1000 ≤ (2 : ℝ) ^ (2 ^ K / 4) := by
    have h1000 : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    calc (2 : ℝ) ^ (2 ^ K / 10 + 2 ^ K / 8) * 1000
        ≤ (2 : ℝ) ^ (2 ^ K / 10 + 2 ^ K / 8) * (2 : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_left h1000 (by positivity)
      _ = (2 : ℝ) ^ (2 ^ K / 10 + 2 ^ K / 8 + 10) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ (2 ^ K / 4) := by
          apply pow_le_pow_right₀ (by norm_num)
          have hpoly := p413_poly_le_two_pow hK
          have hK10 : 1 ≤ K ^ 10 := Nat.one_le_pow 10 K (by omega)
          omega
  have hXW := p413_XW_big hK
  linarith

private lemma p413_diag_ge_prod {K : ℕ} (hK : 100 ≤ K) :
    (9 / 10 : ℝ) * (∏ j : Fin K, coordI (primorial (K ^ 4)) (p413_R K j)) ≤
      diagSum K (primorial (K ^ 4)) (p413_R K) (yTuple K (primorial (K ^ 4)) (p413_R K)) := by
  have h1 := diagSum_yTuple_ge (R := p413_R K) (p413_W₀_ge_two hK) (p413_R_ge_two hK)
  have hprod_nonneg : 0 ≤ ∏ j : Fin K, coordI (primorial (K ^ 4)) (p413_R K j) :=
    Finset.prod_nonneg fun j _ => coordI_nonneg _ _
  have hratio := p413_KW_ratio hK
  have h2 : (9 / 10 : ℝ) ≤ 1 - (K : ℝ) ^ 2 / (((K ^ 4 : ℕ) : ℝ) - 1) := by linarith
  exact (mul_le_mul_of_nonneg_right h2 hprod_nonneg).trans h1

private lemma p413_diag_ge_half {K : ℕ} (hK : 100 ≤ K) :
    (9 / 10 : ℝ) ≤
      diagSum K (primorial (K ^ 4)) (p413_R K) (yTuple K (primorial (K ^ 4)) (p413_R K)) := by
  have hprod1 : (1 : ℝ) ≤ ∏ j : Fin K, coordI (primorial (K ^ 4)) (p413_R K j) := by
    have : (∏ _j : Fin K, (1 : ℝ)) ≤ ∏ j : Fin K, coordI (primorial (K ^ 4)) (p413_R K j) :=
      Finset.prod_le_prod (fun _ _ => by norm_num)
        fun j _ => coordI_ge_one (le_trans (by norm_num) (p413_R_ge_two hK j))
    simpa using this
  linarith [p413_diag_ge_prod hK]

private lemma p413_S₀_ge {K : ℕ} (hK : 100 ≤ K) :
    (4 / 5 : ℝ) * (((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ)) *
      diagSum K (primorial (K ^ 4)) (p413_R K) (yTuple K (primorial (K ^ 4)) (p413_R K)) ≤
      p413_S₀ K := by
  set W₀ := K ^ 4
  set W := primorial W₀
  set X := 2 ^ (2 ^ K)
  set R := p413_R K
  set lam := p413_lam K
  have hS₀_eq : p413_S₀ K = sieveWeightSum K W R lam X 0 1 := by
    unfold p413_S₀ p413_I p413_w sieveWeightSum
    dsimp only [X, W, W₀, R, lam]
    congr 1; ext n; simp
  rw [hS₀_eq]
  have hX_ge_K : K ≤ X := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    have : 2 ^ K < 2 ^ (2 ^ K) := Nat.lt_two_pow_self
    omega
  have happrox := sieveWeightSum_approx (R := R) (k := 0) (q := 1) (α := lam) (p413_K_le_W₀ K)
    (max_le hX_ge_K (Nat.zero_le X)) le_rfl (Nat.coprime_one_left W)
    (fun _ _ ⟨_, hnc⟩ => absurd (Nat.coprime_one_right _) hnc)
  have hquad := quadForm_bounds_of_monotone (R := R) (α := lam) (p413_W₀_ge_two hK)
    (fun r hr => by
      dsimp [lam, p413_lam]
      rw [maynardTransform_lamFromY _ hr]; exact yTuple_nonneg K W R r)
    (fun r t hr ht hdvd => by
      dsimp [lam, p413_lam]
      rw [maynardTransform_lamFromY _ hr, maynardTransform_lamFromY _ ht]
      exact yTuple_antitone_dvd (p413_R_ge_two hK) hr ht hdvd)
  have hdiag_lam : diagSum K W R (maynardTransform K W R lam) =
      diagSum K W R (yTuple K W R) := by
    unfold diagSum
    apply Finset.sum_congr rfl; intro u hu
    dsimp [lam, p413_lam]
    rw [maynardTransform_lamFromY _ hu]
  rw [hdiag_lam] at hquad
  have hdiag_ge := p413_diag_ge_half hK
  have hexp := p413_exp_le hK
  have hquad_lo : (9 / 10 : ℝ) * diagSum K W R (yTuple K W R) ≤ quadForm K W R lam := by
    have h1 := (abs_le.mp hquad).1
    have hD0 : 0 ≤ diagSum K W R (yTuple K W R) := by linarith
    nlinarith
  have hL1 : (∑ d ∈ admissible K W R, |lam d|) ^ 2 ≤ (∏ j : Fin K, (R j : ℝ)) ^ 6 := by
    have h1 : ∑ d ∈ admissible K W R, |lam d| ≤ (∏ j : Fin K, (R j : ℝ)) ^ 3 :=
      sum_abs_lamFromY_le fun r _ => by
        rw [abs_of_nonneg (yTuple_nonneg K W R r)]; exact yTuple_le_one (p413_R_ge_two hK) r
    have h2 : ((∏ j : Fin K, (R j : ℝ)) ^ 3) ^ 2 = (∏ j : Fin K, (R j : ℝ)) ^ 6 := by ring
    exact h2 ▸ pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2
  have hL1_tiny : (∏ j : Fin K, (R j : ℝ)) ^ 6 ≤ (1 / 1000 : ℝ) * ((X : ℝ) / (W : ℝ)) := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ K / 10) := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ (∏ j : Fin K, (R j : ℝ)) ^ 6 := by positivity
    have herr := p413_err_tiny hK
    nlinarith
  have hlo := (abs_le.mp happrox).1
  simp only [Nat.cast_one, mul_one] at hlo
  have hXW_pos : 0 ≤ (X : ℝ) / (W : ℝ) := by positivity
  nlinarith

private lemma p413_S₀_pos {K : ℕ} (hK : 100 ≤ K) : 0 < p413_S₀ K := by
  have h1 : (0 : ℝ) < ((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (2 ^ K / 4) := by positivity
    linarith [p413_XW_big hK]
  have h2 := p413_diag_ge_half hK
  have h3 := p413_S₀_ge hK
  nlinarith

private lemma p413_CRT_budget {K : ℕ} (hK : 100 ≤ K) :
    (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ j : Fin K, (p413_R K j : ℝ)) ^ 6 ≤
      (1 / 100 : ℝ) * p413_S₀ K := by
  have hS₀_half : (1 / 2 : ℝ) * (((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ)) ≤
      p413_S₀ K := by
    have h1 : (0 : ℝ) ≤ ((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ) := by positivity
    nlinarith [p413_S₀_ge hK, p413_diag_ge_half hK]
  have hKmax_le : (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) ≤ (2 : ℝ) ^ (2 ^ K / 10) := by
    have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    have hKmax_nat : p413_Kmax K ≤ 2 ^ K := by unfold p413_Kmax; omega
    have hpoly := p413_poly_le_two_pow hK
    have hK_pow : 2 ^ K ≤ 2 ^ (2 ^ K / 25) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have : K ≤ K ^ 10 := Nat.le_self_pow (by norm_num) K
      omega
    have hnat : p413_Kmax K * 2 ^ ((2 ^ K + 1) / 20) ≤ 2 ^ (2 ^ K / 10) := by
      calc p413_Kmax K * 2 ^ ((2 ^ K + 1) / 20)
          ≤ 2 ^ (2 ^ K / 25) * 2 ^ ((2 ^ K + 1) / 20) :=
            Nat.mul_le_mul_right _ (le_trans hKmax_nat hK_pow)
        _ = 2 ^ (2 ^ K / 25 + (2 ^ K + 1) / 20) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 ^ K / 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have h1 := mul_le_mul_of_nonneg_right hKmax_le
    (show (0 : ℝ) ≤ (∏ j : Fin K, (p413_R K j : ℝ)) ^ 6 by positivity)
  have hx0 : (0 : ℝ) ≤ ((2 ^ (2 ^ K) : ℕ) : ℝ) / ((primorial (K ^ 4) : ℕ) : ℝ) := by positivity
  linarith [p413_err_tiny hK]

/- Case 2A: primes in `(W₀, R_j]` via 2nd falling moment -/

private def p413_BadA (K : ℕ) (j : Fin K) : Finset ℕ :=
  let U := (Finset.Ioc (K ^ 4) (p413_R K j)).filter Nat.Prime
  (p413_I K).filter (fun n => 5000 * (j.1 + 1) ≤ ((n - (j.1 + 1)).primeFactors.filter (· ∈ U)).card)

private noncomputable def p413_F (K : ℕ) (j : Fin K) (p : ℕ) : ℝ :=
  Real.log (p : ℝ) / Real.log (p413_R K j : ℝ) + (K : ℝ) / ((p : ℝ) - 1)

private lemma p413_badA_pair_bound {K : ℕ} (hK : 100 ≤ K) (j : Fin K) {S : Finset ℕ}
    (hS : S ∈ ((Finset.Ioc (K ^ 4) (p413_R K j)).filter Nat.Prime).powersetCard 2) :
    ∑ n ∈ (p413_I K).filter (fun n => (∏ p ∈ S, p) ∣ n - (j.1 + 1)), p413_w K n ≤
      4400 * p413_S₀ K * (∏ p ∈ S, (p413_F K j p ^ 2 / (p : ℝ))) +
      (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
  set W₀ := K ^ 4
  set W := primorial W₀
  set X := 2 ^ (2 ^ K)
  set R := p413_R K
  set U := (Finset.Ioc W₀ (R j)).filter Nat.Prime
  have hW₀2 : 2 ≤ W₀ := p413_W₀_ge_two hK
  have hKW : K ≤ W₀ := p413_K_le_W₀ K
  have hR2 : ∀ i, 2 ≤ R i := p413_R_ge_two hK
  have hX_ge_K : K ≤ X := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    have : 2 ^ K < 2 ^ (2 ^ K) := Nat.lt_two_pow_self
    omega
  rw [Finset.mem_powersetCard] at hS
  obtain ⟨p₁, p₂, hpne, rfl⟩ := Finset.card_eq_two.mp hS.2
  have hp₁U : p₁ ∈ U := hS.1 (Finset.mem_insert_self _ _)
  have hp₂U : p₂ ∈ U := hS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hp₁ : p₁.Prime := (Finset.mem_filter.mp hp₁U).2
  have hp₂ : p₂.Prime := (Finset.mem_filter.mp hp₂U).2
  have hp₁W : W₀ < p₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁U).1).1
  have hp₂W : W₀ < p₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂U).1).1
  have hprod_S : ∏ p ∈ ({p₁, p₂} : Finset ℕ), p = p₁ * p₂ := Finset.prod_pair hpne
  have hprod_F : ∏ p ∈ ({p₁, p₂} : Finset ℕ), (p413_F K j p ^ 2 / (p : ℝ)) =
      (p413_F K j p₁ ^ 2 / (p₁ : ℝ)) * (p413_F K j p₂ ^ 2 / (p₂ : ℝ)) := Finset.prod_pair hpne
  have hsum_eq :
      ∑ n ∈ (p413_I K).filter (fun n => (∏ p ∈ ({p₁, p₂} : Finset ℕ), p) ∣ n - (j.1 + 1)), p413_w K n =
      sieveWeightSum K W R (lamFromY K W R (yTuple K W R)) X (j.1 + 1) (p₁ * p₂) := by
    rw [hprod_S]
    unfold p413_I p413_w p413_lam sieveWeightSum
    dsimp only [X, W, W₀, R]
    congr 1; ext n; simp only [mem_filter, and_assoc]
  rw [hsum_eq, hprod_F]
  have hpair := sieveWeightSum_pair_le (X := X) hKW hW₀2 hR2 hX_ge_K j hp₁ hp₂ hp₁W hp₂W hpne
  dsimp only at hpair
  have hU_le : coprimeU W (R j) ≤ 720 * coordI W (R j) :=
    p413_coprimeU_le_720_coordI hK (p413_e_ge hK j)
  have hprod_I : coordI W (R j) * (∏ i ∈ Finset.univ.erase j, coordI W (R i)) =
      ∏ i : Fin K, coordI W (R i) :=
    Finset.mul_prod_erase Finset.univ (fun i => coordI W (R i)) (Finset.mem_univ j)
  have hprod_I_le : ∏ i : Fin K, coordI W (R i) ≤ (10 / 9 : ℝ) * diagSum K W R (yTuple K W R) := by
    linarith [p413_diag_ge_prod hK]
  have hXWD_le : ((X : ℝ) / (W : ℝ)) * diagSum K W R (yTuple K W R) ≤ (5 / 4 : ℝ) * p413_S₀ K := by
    linarith [p413_S₀_ge hK]
  have hprod_I_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase j, coordI W (R i) :=
    Finset.prod_nonneg fun i _ => coordI_nonneg W (R i)
  have hmain_le :
      ((X : ℝ) / ((W : ℝ) * ((p₁ * p₂ : ℕ) : ℝ))) *
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        4 * p413_F K j p₁ ^ 2 * p413_F K j p₂ ^ 2 * coprimeU W (R j) *
        (∏ i ∈ Finset.univ.erase j, coordI W (R i)) ≤
      4400 * p413_S₀ K * ((p413_F K j p₁ ^ 2 / (p₁ : ℝ)) * (p413_F K j p₂ ^ 2 / (p₂ : ℝ))) := by
    have h1 : ((X : ℝ) / ((W : ℝ) * ((p₁ * p₂ : ℕ) : ℝ))) *
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        4 * p413_F K j p₁ ^ 2 * p413_F K j p₂ ^ 2 * coprimeU W (R j) *
        (∏ i ∈ Finset.univ.erase j, coordI W (R i)) =
        ((p413_F K j p₁ ^ 2 / (p₁ : ℝ)) * (p413_F K j p₂ ^ 2 / (p₂ : ℝ))) *
        (4 * Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
          ((X : ℝ) / (W : ℝ)) * (coprimeU W (R j) * ∏ i ∈ Finset.univ.erase j, coordI W (R i))) := by
      push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [h1]
    have h2 : 4 * Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        ((X : ℝ) / (W : ℝ)) * (coprimeU W (R j) * ∏ i ∈ Finset.univ.erase j, coordI W (R i)) ≤
        4400 * p413_S₀ K := by
      have ha : coprimeU W (R j) * ∏ i ∈ Finset.univ.erase j, coordI W (R i) ≤
          720 * ((10 / 9 : ℝ) * diagSum K W R (yTuple K W R)) := by
        calc coprimeU W (R j) * ∏ i ∈ Finset.univ.erase j, coordI W (R i)
            ≤ (720 * coordI W (R j)) * ∏ i ∈ Finset.univ.erase j, coordI W (R i) :=
              mul_le_mul_of_nonneg_right hU_le hprod_I_nonneg
          _ = 720 * ∏ i : Fin K, coordI W (R i) := by rw [mul_assoc, hprod_I]
          _ ≤ 720 * ((10 / 9 : ℝ) * diagSum K W R (yTuple K W R)) := by linarith
      have hb : ((X : ℝ) / (W : ℝ)) * (coprimeU W (R j) * ∏ i ∈ Finset.univ.erase j, coordI W (R i)) ≤
          1000 * p413_S₀ K := by
        have hXW0 : 0 ≤ (X : ℝ) / (W : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left ha hXW0
        linarith
      have hc : 0 ≤ ((X : ℝ) / (W : ℝ)) *
          (coprimeU W (R j) * ∏ i ∈ Finset.univ.erase j, coordI W (R i)) :=
        mul_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hprod_I_nonneg)
      have hexp := p413_exp_le hK
      nlinarith
    rw [mul_comm (4400 * p413_S₀ K)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmain_le' :
      ((X : ℝ) / ((W : ℝ) * ((p₁ * p₂ : ℕ) : ℝ))) *
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        4 * (Real.log (p₁ : ℝ) / Real.log (R j : ℝ) + (K : ℝ) / ((p₁ : ℝ) - 1)) ^ 2 *
        (Real.log (p₂ : ℝ) / Real.log (R j : ℝ) + (K : ℝ) / ((p₂ : ℝ) - 1)) ^ 2 *
        coprimeU W (R j) * (∏ i ∈ Finset.univ.erase j, coordI W (R i)) ≤
      4400 * p413_S₀ K * ((p413_F K j p₁ ^ 2 / (p₁ : ℝ)) * (p413_F K j p₂ ^ 2 / (p₂ : ℝ))) := hmain_le
  exact hpair.trans (add_le_add hmain_le' le_rfl)

private lemma p413_badA_F_sum_le {K : ℕ} (hK : 100 ≤ K) (j : Fin K) :
    ∑ p ∈ (Finset.Ioc (K ^ 4) (p413_R K j)).filter Nat.Prime, p413_F K j p ^ 2 / (p : ℝ) ≤ 9 := by
  set W₀ := K ^ 4
  set R := p413_R K
  set U := (Finset.Ioc W₀ (R j)).filter Nat.Prime
  have hW₀2 : 2 ≤ W₀ := p413_W₀_ge_two hK
  have hR2 : 2 ≤ R j := p413_R_ge_two hK j
  have hlogR_pos : 0 < Real.log (R j : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < R j by omega))
  have hpt : ∀ p ∈ U, p413_F K j p ^ 2 / (p : ℝ) ≤
      2 * (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ) +
      2 * (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_ioc := Finset.mem_Ioc.mp hp_mem.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_mem.2.one_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (R j : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_ioc.2)
    have hsq : p413_F K j p ^ 2 ≤ 2 * (Real.log (p : ℝ) / Real.log (R j : ℝ)) ^ 2 +
        2 * ((K : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      unfold p413_F
      nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log (R j : ℝ) - (K : ℝ) / ((p : ℝ) - 1))]
    have hterm1 : (Real.log (p : ℝ) / Real.log (R j : ℝ)) ^ 2 / (p : ℝ) ≤
        (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ) := by
      have hr : Real.log (p : ℝ) / Real.log (R j : ℝ) ≤ 1 := (div_le_one hlogR_pos).mpr hlogp_le
      have hr0 : 0 ≤ Real.log (p : ℝ) / Real.log (R j : ℝ) :=
        div_nonneg (Real.log_natCast_nonneg p) hlogR_pos.le
      have h1 : (Real.log (p : ℝ) / Real.log (R j : ℝ)) ^ 2 ≤ Real.log (p : ℝ) / Real.log (R j : ℝ) := by
        nlinarith
      calc (Real.log (p : ℝ) / Real.log (R j : ℝ)) ^ 2 / (p : ℝ)
          ≤ (Real.log (p : ℝ) / Real.log (R j : ℝ)) / (p : ℝ) :=
            div_le_div_of_nonneg_right h1 hp_pos.le
        _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ) := by ring
    have hterm2 : ((K : ℝ) / ((p : ℝ) - 1)) ^ 2 / (p : ℝ) ≤
        (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      have h1 : ((K : ℝ) / ((p : ℝ) - 1)) ^ 2 / (p : ℝ) ≤ ((K : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
        div_le_self (sq_nonneg _) hp_ge1
      have h2 : ((K : ℝ) / ((p : ℝ) - 1)) ^ 2 = (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
        rw [div_pow]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hsq hp_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    have h2eq : 2 * (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ) =
        2 * ((Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ)) := by ring
    linarith
  have hpart1 : ∑ p ∈ U, 2 * (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ) ≤ 8 := by
    have hsub : U ⊆ (Finset.Icc 1 (2 ^ (p413_e K j))).filter Nat.Prime := by
      intro p hp
      simp only [U, R, p413_R, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2⟩
    have hsum_log : ∑ p ∈ U, Real.log (p : ℝ) / (p : ℝ) ≤ 4 * Real.log (R j : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)).trans
        (sum_log_div_primes_le_pow_two (p413_e K j))
    calc ∑ p ∈ U, 2 * (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ)
        = (2 / Real.log (R j : ℝ)) * ∑ p ∈ U, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (2 / Real.log (R j : ℝ)) * (4 * Real.log (R j : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_log (by positivity)
      _ = 8 := by field_simp; ring
  have hpart2 : ∑ p ∈ U, 2 * (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
    have hsub_sum : ∑ p ∈ U, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
        ∑ n ∈ Finset.Ioc W₀ (R j), (1 : ℝ) / ((n : ℝ) - 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have htele : ∑ n ∈ Finset.Ioc W₀ (R j), (1 : ℝ) / ((n : ℝ) - 1) ^ 2 ≤
        1 / ((W₀ : ℝ) - 1) := sum_inv_pred_sq_Ioc_le hW₀2
    calc ∑ p ∈ U, 2 * (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2)
        = 2 * (K : ℝ) ^ 2 * ∑ p ∈ U, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (K : ℝ) ^ 2 * (1 / ((W₀ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (hsub_sum.trans htele) (by positivity)
      _ = 2 * ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) := by ring
      _ ≤ 1 := by linarith [p413_KW_ratio hK]
  calc ∑ p ∈ U, p413_F K j p ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ U, (2 * (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ) +
          2 * (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2)) := Finset.sum_le_sum hpt
    _ = (∑ p ∈ U, 2 * (Real.log (p : ℝ) / (p : ℝ)) / Real.log (R j : ℝ)) +
        ∑ p ∈ U, 2 * (K : ℝ) ^ 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) := Finset.sum_add_distrib
    _ ≤ 9 := by linarith

private lemma p413_badA_each {K : ℕ} (hK : 100 ≤ K) (j : Fin K) :
    ∑ n ∈ p413_BadA K j, p413_w K n ≤
      (1 / 50 : ℝ) * (1 / ((j.1 + 1 : ℕ) : ℝ) ^ 2) * p413_S₀ K +
      (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
  set U := (Finset.Ioc (K ^ 4) (p413_R K j)).filter Nat.Prime
  have hS₀_pos : 0 < p413_S₀ K := p413_S₀_pos hK
  have hw_nonneg : ∀ n ∈ p413_I K, 0 ≤ p413_w K n := fun _ _ => sq_nonneg _
  have hU_prime : ∀ p ∈ U, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hX_ge_K : K ≤ 2 ^ (2 ^ K) := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    have : 2 ^ K < 2 ^ (2 ^ K) := Nat.lt_two_pow_self
    omega
  have hmarkov := p413_weighted_markov_primes hw_nonneg hU_prime (j.1 + 1) 2 (5000 * (j.1 + 1))
    (fun n hn => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      have := j.2; omega)
  have hF_nonneg : ∀ p ∈ U, 0 ≤ p413_F K j p ^ 2 / (p : ℝ) := fun _ _ => by positivity
  have hpow2 := factorial_mul_sum_powersetCard_prod_le U (fun p => p413_F K j p ^ 2 / (p : ℝ)) hF_nonneg 2
  have hsum_F2 : ∑ S ∈ U.powersetCard 2, ∏ p ∈ S, (p413_F K j p ^ 2 / (p : ℝ)) ≤ 81 / 2 := by
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac2] at hpow2
    have hF_sum_le : ∑ p ∈ U, p413_F K j p ^ 2 / (p : ℝ) ≤ 9 := p413_badA_F_sum_le hK j
    have hsq : (∑ p ∈ U, p413_F K j p ^ 2 / (p : ℝ)) ^ 2 ≤ 81 := by
      have h0 : 0 ≤ ∑ p ∈ U, p413_F K j p ^ 2 / (p : ℝ) := Finset.sum_nonneg hF_nonneg
      nlinarith
    linarith
  have hcard_U2 : ((U.powersetCard 2).card : ℝ) ≤ (2 : ℝ) ^ ((2 ^ K + 1) / 20) := by
    have h1 : (U.powersetCard 2).card ≤ (p413_R K j) ^ 2 :=
      p413_card_powersetCard_le_pow
        fun p hp => ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
    have h2 : (p413_R K j) ^ 2 ≤ 2 ^ ((2 ^ K + 1) / 20) := by
      unfold p413_R
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      have hej : p413_e K j ≤ 2 ^ K / 100 := by
        unfold p413_e
        have h1sq : 1 ≤ (j.1 + 1) ^ 2 := Nat.one_le_pow 2 (j.1 + 1) (by omega)
        exact Nat.div_le_div_left (by omega : 100 ≤ 100 * (j.1 + 1) ^ 2) (by norm_num)
      omega
    exact_mod_cast le_trans h1 h2
  have hsum_all : ∑ S ∈ U.powersetCard 2,
      ∑ n ∈ (p413_I K).filter (fun n => (∏ p ∈ S, p) ∣ n - (j.1 + 1)), p413_w K n ≤
      178200 * p413_S₀ K + (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
    calc _ ≤ ∑ S ∈ U.powersetCard 2,
            (4400 * p413_S₀ K * (∏ p ∈ S, (p413_F K j p ^ 2 / (p : ℝ))) +
             (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6) :=
          Finset.sum_le_sum fun S hS => p413_badA_pair_bound hK j hS
      _ = 4400 * p413_S₀ K * (∑ S ∈ U.powersetCard 2, ∏ p ∈ S, (p413_F K j p ^ 2 / (p : ℝ))) +
          ((U.powersetCard 2).card : ℝ) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4400 * p413_S₀ K * (81 / 2) +
          (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
          have h1 : 4400 * p413_S₀ K * (∑ S ∈ U.powersetCard 2, ∏ p ∈ S, (p413_F K j p ^ 2 / (p : ℝ))) ≤
              4400 * p413_S₀ K * (81 / 2) := mul_le_mul_of_nonneg_left hsum_F2 (by linarith)
          have h2 : ((U.powersetCard 2).card : ℝ) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 ≤
              (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 :=
            mul_le_mul_of_nonneg_right hcard_U2 (by positivity)
          linarith
      _ = 178200 * p413_S₀ K +
          (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by ring
  have hchoose_ge : (10000000 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 ≤
      (Nat.choose (5000 * (j.1 + 1)) 2 : ℝ) := by
    have hnat : 10000000 * (j.1 + 1) ^ 2 ≤ Nat.choose (5000 * (j.1 + 1)) 2 := by
      rw [Nat.choose_two_right]
      have h1 : 20000000 * (j.1 + 1) ^ 2 ≤ 5000 * (j.1 + 1) * (5000 * (j.1 + 1) - 1) := by
        have h2 : 4000 * (j.1 + 1) ≤ 5000 * (j.1 + 1) - 1 := by omega
        calc 20000000 * (j.1 + 1) ^ 2 = 5000 * (j.1 + 1) * (4000 * (j.1 + 1)) := by ring
          _ ≤ 5000 * (j.1 + 1) * (5000 * (j.1 + 1) - 1) := Nat.mul_le_mul_left _ h2
      omega
    exact_mod_cast hnat
  have hden_pos : (0 : ℝ) < (10000000 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hsum_nonneg : 0 ≤ ∑ n ∈ p413_BadA K j, p413_w K n :=
    Finset.sum_nonneg fun n hn => hw_nonneg n (Finset.mem_filter.mp hn).1
  have hcomb : (10000000 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ p413_BadA K j, p413_w K n) ≤
      178200 * p413_S₀ K + (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
    have hle1 := mul_le_mul_of_nonneg_right hchoose_ge hsum_nonneg
    exact (hle1.trans hmarkov).trans hsum_all
  have hdiv := (le_div_iff₀' hden_pos).mpr hcomb
  have h1 : 178200 * p413_S₀ K / ((10000000 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2) ≤
      (1 / 50 : ℝ) * (1 / ((j.1 + 1 : ℕ) : ℝ) ^ 2) * p413_S₀ K := by
    have hEq : 178200 * p413_S₀ K / ((10000000 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2) =
        (178200 / 10000000 : ℝ) * (1 / ((j.1 + 1 : ℕ) : ℝ) ^ 2) * p413_S₀ K := by ring
    rw [hEq]
    have : (0 : ℝ) ≤ (1 / ((j.1 + 1 : ℕ) : ℝ) ^ 2) * p413_S₀ K := by positivity
    nlinarith
  have h2 : (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 /
      ((10000000 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
    apply div_le_self (mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) 6))
    have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j.1 + 1 by omega)
      nlinarith
    nlinarith
  rw [add_div] at hdiv
  exact hdiv.trans (add_le_add h1 h2)

private lemma p413_badA_sum_le {K : ℕ} (hK : 100 ≤ K) :
    ∑ j : Fin K, ∑ n ∈ p413_BadA K j, p413_w K n ≤ (1 / 20 : ℝ) * p413_S₀ K := by
  have hS₀_pos : 0 < p413_S₀ K := p413_S₀_pos hK
  calc ∑ j : Fin K, ∑ n ∈ p413_BadA K j, p413_w K n
      ≤ ∑ j : Fin K, ((1 / 50 : ℝ) * (1 / ((j.1 + 1 : ℕ) : ℝ) ^ 2) * p413_S₀ K +
          (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6) :=
        Finset.sum_le_sum fun j _ => p413_badA_each hK j
    _ = (1 / 50 : ℝ) * p413_S₀ K * (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((j : ℝ) ^ 2)) +
        (K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
          · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
          · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro j _; ring
        · ring
    _ ≤ (1 / 50 : ℝ) * p413_S₀ K * 2 +
        (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
        have h1 : (1 / 50 : ℝ) * p413_S₀ K * (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((j : ℝ) ^ 2)) ≤
            (1 / 50 : ℝ) * p413_S₀ K * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le K) (by linarith)
        have h2 : (K : ℝ) ≤ (p413_Kmax K : ℝ) := by exact_mod_cast (p413_K_lt_Kmax hK).le
        have h3 : (K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 ≤
            (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
          have : 0 ≤ (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by positivity
          nlinarith
        linarith
    _ ≤ (1 / 20 : ℝ) * p413_S₀ K := by linarith [p413_CRT_budget hK]

/- Common `k`-th falling moment helper (Cases 2B and 2C) -/

private lemma p413_moment_k_le {K : ℕ} (hK : 100 ≤ K) (k : ℕ) (U : Finset ℕ)
    (hk1 : 1 ≤ k) (hkmax : k ≤ p413_Kmax K)
    (hU : ∀ p ∈ U, p.Prime ∧ K ^ 4 < p ∧ p ≤ p413_Z K k)
    (hfree : ∀ n ∈ p413_I K, ∀ p ∈ U, p ∣ n - k → ∀ j : Fin K, p ≤ p413_R K j → ¬ p ∣ n - (j.1 + 1))
    (hU_sum : (∑ p ∈ U, (1 : ℝ) / (p : ℝ)) ≤ 84 * (k : ℝ)) :
    ∑ n ∈ (p413_I K).filter (fun n => 1000 * k ≤ ((n - k).primeFactors.filter (· ∈ U)).card), p413_w K n ≤
      2 * ((1 / 10 : ℝ) ^ k) * p413_S₀ K +
      (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
  set W₀ := K ^ 4
  set W := primorial W₀
  set X := 2 ^ (2 ^ K)
  set R := p413_R K
  set lam := p413_lam K
  set I := p413_I K
  set w := p413_w K
  set S₀ := p413_S₀ K
  have hS₀_pos : 0 < S₀ := p413_S₀_pos hK
  have hw_nonneg : ∀ n ∈ I, 0 ≤ w n := fun _ _ => sq_nonneg _
  have hKmax_lt_X : p413_Kmax K < X := p413_Kmax_lt_X
  have hX_ge_K : K ≤ X := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    have : 2 ^ K < 2 ^ (2 ^ K) := Nat.lt_two_pow_self
    omega
  have hmarkov := p413_weighted_markov_primes hw_nonneg (fun p hp => (hU p hp).1) k k (1000 * k)
    (fun n hn => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega)
  have hS_bound : ∀ S ∈ U.powersetCard k,
      ∑ n ∈ I.filter (fun n => (∏ p ∈ S, p) ∣ n - k), w n ≤
        2 * ((103 / 100 : ℝ) ^ k) * S₀ * (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) +
        (∏ i : Fin K, (R i : ℝ)) ^ 6 := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hS_prop : ∀ p ∈ S, p.Prime ∧ W₀ < p := fun p hp =>
      ⟨(hU p (hS.1 hp)).1, (hU p (hS.1 hp)).2.1⟩
    have hsum_eq : ∑ n ∈ I.filter (fun n => (∏ p ∈ S, p) ∣ n - k), w n =
        sieveWeightSum K W R (lamFromY K W R (yTuple K W R)) X k (∏ p ∈ S, p) := by
      unfold sieveWeightSum; dsimp only [I, p413_I, w, p413_w, p413_lam, X, W, W₀, R]
      congr 1; ext n; simp only [mem_filter, and_assoc]
    rw [hsum_eq]
    have hfree_S : ∀ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => W ∣ n ∧ (∏ p ∈ S, p) ∣ n - k),
        ∀ p ∈ S, ∀ j : Fin K, p ≤ R j → ¬ p ∣ n - (j.1 + 1) := by
      intro n hn p hpS j hpR
      simp only [mem_filter] at hn
      exact hfree n (Finset.mem_filter.mpr ⟨hn.1, hn.2.1⟩) p (hS.1 hpS)
        (dvd_trans (Finset.dvd_prod_of_mem _ hpS) hn.2.2) j hpR
    have hres := sieveWeightSum_restrictFinset_le (X := X) (k := k)
      (p413_K_le_W₀ K) (p413_W₀_ge_two hK) (p413_R_ge_two hK)
      (max_le hX_ge_K (by omega)) S hS_prop hfree_S
    dsimp only at hres
    have hpow_103 : (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) ≤ (103 / 100 : ℝ) ^ k := by
      rw [hS.2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (p413_one_add_KW_sq hK) k
    have hprod_inv : (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    have hmain : ((X : ℝ) / ((W : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ))) *
        Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
        (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
        diagSum K W R (yTuple K W R) ≤
        2 * ((103 / 100 : ℝ) ^ k) * S₀ * (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
      have hrew : ((X : ℝ) / ((W : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ))) *
          Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
          (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
          diagSum K W R (yTuple K W R) =
          ((X : ℝ) / (W : ℝ) * diagSum K W R (yTuple K W R)) *
          Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
          (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) *
          (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
        rw [← hprod_inv]; ring
      rw [hrew]
      have hXWD : (X : ℝ) / (W : ℝ) * diagSum K W R (yTuple K W R) ≤ (5 / 4 : ℝ) * S₀ := by
        linarith [p413_S₀_ge hK]
      have h1 : ((X : ℝ) / (W : ℝ) * diagSum K W R (yTuple K W R)) *
          Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) ≤ 2 * S₀ := by
        have h0 : 0 ≤ (X : ℝ) / (W : ℝ) * diagSum K W R (yTuple K W R) := by
          have : 0 ≤ diagSum K W R (yTuple K W R) := by linarith [p413_diag_ge_half hK]
          positivity
        nlinarith [p413_exp_le hK]
      have h2 : ((X : ℝ) / (W : ℝ) * diagSum K W R (yTuple K W R)) *
          Real.exp ((K : ℝ) ^ 2 / ((W₀ : ℝ) - 1)) *
          (1 + (K : ℝ) / (W₀ : ℝ)) ^ (2 * S.card) ≤ 2 * S₀ * (103 / 100 : ℝ) ^ k :=
        mul_le_mul h1 hpow_103 (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2
        (Finset.prod_nonneg fun _ _ => by positivity : 0 ≤ ∏ p ∈ S, (1 : ℝ) / (p : ℝ))
      linarith
    exact hres.trans (add_le_add hmain le_rfl)
  have hcard_Uk : ((U.powersetCard k).card : ℝ) ≤ (2 : ℝ) ^ ((2 ^ K + 1) / 20) := by
    have h1 : (U.powersetCard k).card ≤ (p413_Z K k) ^ k :=
      p413_card_powersetCard_le_pow fun p hp => ⟨(hU p hp).1, (hU p hp).2.2⟩
    have h2 : (p413_Z K k) ^ k ≤ 2 ^ ((2 ^ K + 1) / 20) := by
      unfold p413_Z p413_f; rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      have hmul : (2 ^ K + 1) / (20 * k) * (20 * k) ≤ 2 ^ K + 1 := Nat.div_mul_le_self _ _
      have : ((2 ^ K + 1) / (20 * k) * k) * 20 ≤ 2 ^ K + 1 := by linarith
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr this
    exact_mod_cast le_trans h1 h2
  have hpow_k := factorial_mul_sum_powersetCard_prod_le U (fun p => (1 : ℝ) / (p : ℝ))
    (fun _ _ => by positivity) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsum_inv_k : ∑ S ∈ U.powersetCard k, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      (84 * (k : ℝ)) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀' hfac_pos]
    exact hpow_k.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hU_sum k)
  have hRHS_le : ∑ S ∈ U.powersetCard k, ∑ n ∈ I.filter (fun n => (∏ p ∈ S, p) ∣ n - k), w n ≤
      2 * ((103 / 100 : ℝ) ^ k) * S₀ * ((84 * (k : ℝ)) ^ k / (k.factorial : ℝ)) +
      (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (R i : ℝ)) ^ 6 := by
    calc _ ≤ ∑ S ∈ U.powersetCard k,
            (2 * ((103 / 100 : ℝ) ^ k) * S₀ * (∏ p ∈ S, (1 : ℝ) / (p : ℝ)) +
             (∏ i : Fin K, (R i : ℝ)) ^ 6) := Finset.sum_le_sum hS_bound
      _ = 2 * ((103 / 100 : ℝ) ^ k) * S₀ * (∑ S ∈ U.powersetCard k, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) +
          ((U.powersetCard k).card : ℝ) * (∏ i : Fin K, (R i : ℝ)) ^ 6 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left hsum_inv_k (by positivity : 0 ≤ 2 * ((103 / 100 : ℝ) ^ k) * S₀)
          have h2 := mul_le_mul_of_nonneg_right hcard_Uk (by positivity : 0 ≤ (∏ i : Fin K, (R i : ℝ)) ^ 6)
          linarith
  have hchoose_fac := p413_choose_mul_factorial_ge 1000 k (by norm_num)
  have hchoose_pos : (0 : ℝ) < (Nat.choose (1000 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 1000 * k)
  have hchoose_ge1 : (1 : ℝ) ≤ (Nat.choose (1000 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 1000 * k)
  have hcomb := hmarkov.trans hRHS_le
  have hdiv := (le_div_iff₀' hchoose_pos).mpr hcomb
  rw [add_div] at hdiv
  have hpart1 : 2 * ((103 / 100 : ℝ) ^ k) * S₀ * ((84 * (k : ℝ)) ^ k / (k.factorial : ℝ)) /
      (Nat.choose (1000 * k) k : ℝ) ≤ 2 * ((1 / 10 : ℝ) ^ k) * S₀ := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hden_pos : (0 : ℝ) < (999 * (k : ℝ)) ^ k := by positivity
    have hcf : (999 * (k : ℝ)) ^ k ≤ (Nat.choose (1000 * k) k : ℝ) * (k.factorial : ℝ) := by
      simpa only [show 1000 - 1 = 999 from rfl, Nat.cast_mul, Nat.cast_ofNat] using hchoose_fac
    have hrew : 2 * ((103 / 100 : ℝ) ^ k) * S₀ * ((84 * (k : ℝ)) ^ k / (k.factorial : ℝ)) /
        (Nat.choose (1000 * k) k : ℝ) =
        2 * S₀ * (((103 / 100 : ℝ) * (84 * (k : ℝ))) ^ k /
          ((Nat.choose (1000 * k) k : ℝ) * (k.factorial : ℝ))) := by
      rw [mul_pow (103 / 100 : ℝ) (84 * (k : ℝ)) k]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew]
    have hfrac : ((103 / 100 : ℝ) * (84 * (k : ℝ))) ^ k /
        ((Nat.choose (1000 * k) k : ℝ) * (k.factorial : ℝ)) ≤ (1 / 10 : ℝ) ^ k := by
      calc _ ≤ ((103 / 100 : ℝ) * (84 * (k : ℝ))) ^ k / (999 * (k : ℝ)) ^ k :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hcf
        _ = (((103 / 100 : ℝ) * (84 * (k : ℝ))) / (999 * (k : ℝ))) ^ k := (div_pow _ _ k).symm
        _ ≤ (1 / 10 : ℝ) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            nlinarith
    have := mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ 2 * S₀)
    linarith
  have hpart2 : (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (R i : ℝ)) ^ 6 /
      (Nat.choose (1000 * k) k : ℝ) ≤
      (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (R i : ℝ)) ^ 6 :=
    div_le_self (by positivity) hchoose_ge1
  linarith

/- Case 2B: primes in `(R_j, Z_{j+1}]` for `1 ≤ j + 1 ≤ K` -/

private def p413_BadB (K : ℕ) (j : Fin K) : Finset ℕ :=
  let U := (Finset.Ioc (p413_R K j) (p413_Z K (j.1 + 1))).filter Nat.Prime
  (p413_I K).filter (fun n => 1000 * (j.1 + 1) ≤ ((n - (j.1 + 1)).primeFactors.filter (· ∈ U)).card)

private lemma p413_badB_sum_le {K : ℕ} (hK : 100 ≤ K) :
    ∑ j : Fin K, ∑ n ∈ p413_BadB K j, p413_w K n ≤ (1 / 4 : ℝ) * p413_S₀ K := by
  have hS₀_pos : 0 < p413_S₀ K := p413_S₀_pos hK
  have hBadB_each : ∀ j : Fin K,
      ∑ n ∈ p413_BadB K j, p413_w K n ≤
        2 * ((1 / 10 : ℝ) ^ (j.1 + 1)) * p413_S₀ K +
        (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
    intro j
    set k := j.1 + 1
    set U := (Finset.Ioc (p413_R K j) (p413_Z K k)).filter Nat.Prime
    have hk1_nat : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1_nat
    have he_le_f : p413_e K j ≤ p413_f K k := by
      unfold p413_e p413_f
      have h1 : 2 ^ K / (100 * k ^ 2) ≤ (2 ^ K + 1) / (100 * k ^ 2) := Nat.div_le_div_right (by omega)
      have h2 : (2 ^ K + 1) / (100 * k ^ 2) ≤ (2 ^ K + 1) / (20 * k) :=
        Nat.div_le_div_left (by nlinarith : 20 * k ≤ 100 * k ^ 2) (by positivity)
      exact le_trans h1 h2
    have hU_prop : ∀ p ∈ U, p.Prime ∧ K ^ 4 < p ∧ p ≤ p413_Z K k := by
      intro p hp
      simp only [U, mem_filter, mem_Ioc] at hp
      have hW₀_lt_R : K ^ 4 < p413_R K j := by
        have h1 : K ^ 4 < 2 ^ (K ^ 4) := Nat.lt_two_pow_self
        have h2 : K ^ 4 ≤ p413_e K j := by
          have : K ^ 4 ≤ 100 * K ^ 8 := by
            have : K ^ 4 ≤ K ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact le_trans this (p413_e_ge hK j)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
      exact ⟨hp.2, lt_trans hW₀_lt_R hp.1.1, hp.1.2⟩
    have hfree_B : ∀ n ∈ p413_I K, ∀ p ∈ U, p ∣ n - k → ∀ i : Fin K, p ≤ p413_R K i → ¬ p ∣ n - (i.1 + 1) := by
      intro n hn p hpU hpnk i hpRi hpni
      have hlo : 2 ^ (2 ^ K) < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      have hp_gt_Rj : p413_R K j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpU).1).1
      have hij : i ≠ j := by intro h; subst h; omega
      have hp_gt_W₀ : K ^ 4 < p := (hU_prop p hpU).2.1
      have hKW : K ≤ K ^ 4 := p413_K_le_W₀ K
      have hX_ge_K : K < 2 ^ (2 ^ K) := lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hsub : (n - (i.1 + 1)) - (n - k) = j.1 - i.1 := by
          have := i.2; have := j.2; dsimp [k]; omega
        have hpd : p ∣ j.1 - i.1 := hsub ▸ Nat.dvd_sub hpni hpnk
        have hle : p ≤ j.1 - i.1 := Nat.le_of_dvd (by omega) hpd
        have := j.2; omega
      · have hsub : (n - k) - (n - (i.1 + 1)) = i.1 - j.1 := by
          have := i.2; have := j.2; dsimp [k]; omega
        have hpd : p ∣ i.1 - j.1 := hsub ▸ Nat.dvd_sub hpnk hpni
        have hle : p ≤ i.1 - j.1 := Nat.le_of_dvd (by omega) hpd
        have := i.2; omega
    have hU_sum : ∑ p ∈ U, (1 : ℝ) / (p : ℝ) ≤ 84 * (k : ℝ) := by
      have he1 : 1 ≤ p413_e K j := p413_e_pos hK j
      have h1 := sum_inv_primes_Ioc_pow_two_range (a := p413_e K j) (b := p413_f K k) he1 he_le_f
      have he_pos : (0 : ℝ) < (p413_e K j : ℝ) := by exact_mod_cast he1
      have hratio : ((p413_f K k : ℝ) / (p413_e K j : ℝ)) ≤ 20 * (k : ℝ) := by
        rw [div_le_iff₀ he_pos]
        have hfk_le : (p413_f K k : ℝ) ≤ ((2 ^ K + 1 : ℕ) : ℝ) / (20 * (k : ℝ)) := by
          unfold p413_f
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (2 ^ K + 1) (20 * k)
        have hej_ge : (2 ^ K : ℝ) / (200 * (k : ℝ) ^ 2) ≤ (p413_e K j : ℝ) := by
          have hdiv_ge : 2 ^ K ≤ (p413_e K j + 1) * (100 * k ^ 2) := by
            change 2 ^ K ≤ (2 ^ K / (100 * k ^ 2) + 1) * (100 * k ^ 2)
            have hmod := Nat.div_add_mod (2 ^ K) (100 * k ^ 2)
            have hlt := Nat.mod_lt (2 ^ K) (show 0 < 100 * k ^ 2 by positivity)
            nlinarith
          have h1' : (2 ^ K : ℝ) ≤ ((p413_e K j : ℝ) + 1) * (100 * (k : ℝ) ^ 2) := by
            exact_mod_cast hdiv_ge
          have h2' : (1 : ℝ) ≤ (p413_e K j : ℝ) := by exact_mod_cast he1
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have h2K1 : ((2 ^ K + 1 : ℕ) : ℝ) ≤ 2 * (2 ^ K : ℝ) := by
          have : 2 ^ K + 1 ≤ 2 * 2 ^ K := by
            have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
            omega
          exact_mod_cast this
        have hfk_le2 : (p413_f K k : ℝ) ≤ (2 ^ K : ℝ) / (10 * (k : ℝ)) := by
          calc (p413_f K k : ℝ) ≤ ((2 ^ K + 1 : ℕ) : ℝ) / (20 * (k : ℝ)) := hfk_le
            _ ≤ (2 * (2 ^ K : ℝ)) / (20 * (k : ℝ)) := by
                exact div_le_div_of_nonneg_right h2K1 (by positivity)
            _ = (2 ^ K : ℝ) / (10 * (k : ℝ)) := by ring
        have hmul : (2 ^ K : ℝ) / (10 * (k : ℝ)) = 20 * (k : ℝ) * ((2 ^ K : ℝ) / (200 * (k : ℝ) ^ 2)) := by
          field_simp; ring
        have := mul_le_mul_of_nonneg_left hej_ge (by positivity : 0 ≤ 20 * (k : ℝ))
        linarith
      have hlog_le : Real.log ((p413_f K k : ℝ) / (p413_e K j : ℝ)) ≤ 20 * (k : ℝ) := by
        have hf_pos : (0 : ℝ) < (p413_f K k : ℝ) := by exact_mod_cast (show 0 < p413_f K k by omega)
        have h1' : Real.log ((p413_f K k : ℝ) / (p413_e K j : ℝ)) ≤ Real.log (20 * (k : ℝ)) :=
          Real.log_le_log (div_pos hf_pos he_pos) hratio
        have h2' : Real.log (20 * (k : ℝ)) = Real.log 20 + Real.log (k : ℝ) :=
          Real.log_mul (by norm_num) (ne_of_gt hk_pos)
        have hlog20 : Real.log 20 ≤ 19 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)]
        have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hk_pos]
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_nat
        nlinarith
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_nat
      have h1' : ∑ p ∈ U, (1 : ℝ) / (p : ℝ) ≤
          4 * (1 + Real.log ((p413_f K k : ℝ) / (p413_e K j : ℝ))) := h1
      linarith
    exact p413_moment_k_le hK k U hk1_nat (le_trans j.2 (p413_K_lt_Kmax hK).le) hU_prop hfree_B hU_sum
  calc ∑ j : Fin K, ∑ n ∈ p413_BadB K j, p413_w K n
      ≤ ∑ j : Fin K, (2 * ((1 / 10 : ℝ) ^ (j.1 + 1)) * p413_S₀ K +
          (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6) :=
        Finset.sum_le_sum fun j _ => hBadB_each j
    _ = 2 * p413_S₀ K * (∑ k ∈ Finset.Icc 1 K, (1 / 10 : ℝ) ^ k) +
        (K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j.1 + 1) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
          · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
          · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro j _; ring
        · ring
    _ ≤ 2 * p413_S₀ K * (1 / 9 : ℝ) +
        (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
        have h1 := mul_le_mul_of_nonneg_left (p413_geom10 K) (by linarith : 0 ≤ 2 * p413_S₀ K)
        have h2 : (K : ℝ) ≤ (p413_Kmax K : ℝ) := by exact_mod_cast (p413_K_lt_Kmax hK).le
        have h3 : (K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 ≤
            (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
          have : 0 ≤ (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by positivity
          nlinarith
        linarith
    _ ≤ (1 / 4 : ℝ) * p413_S₀ K := by linarith [p413_CRT_budget hK]

/- Case 2C: good primes in `(W₀, Z_k]` for `K < k ≤ Kmax` -/

private def p413_BadC (K k : ℕ) : Finset ℕ :=
  let U := ((Finset.Ioc (K ^ 4) (p413_Z K k)).filter Nat.Prime).filter
    (fun p => ∀ j : Fin K, ¬ p ∣ k - (j.1 + 1))
  (p413_I K).filter (fun n => 1000 * k ≤ ((n - k).primeFactors.filter (· ∈ U)).card)

private lemma p413_badC_sum_le {K : ℕ} (hK : 100 ≤ K) :
    ∑ k ∈ Finset.Ioc K (p413_Kmax K), ∑ n ∈ p413_BadC K k, p413_w K n ≤
      (1 / 4 : ℝ) * p413_S₀ K := by
  have hS₀_pos : 0 < p413_S₀ K := p413_S₀_pos hK
  have hKmax_lt_X : p413_Kmax K < 2 ^ (2 ^ K) := p413_Kmax_lt_X
  have hBadC_each : ∀ k ∈ Finset.Ioc K (p413_Kmax K),
      ∑ n ∈ p413_BadC K k, p413_w K n ≤
        2 * ((1 / 10 : ℝ) ^ k) * p413_S₀ K +
        (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    set U := ((Finset.Ioc (K ^ 4) (p413_Z K k)).filter Nat.Prime).filter
      (fun p => ∀ j : Fin K, ¬ p ∣ k - (j.1 + 1))
    have hU_prop : ∀ p ∈ U, p.Prime ∧ K ^ 4 < p ∧ p ≤ p413_Z K k := by
      intro p hp
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have h2 := Finset.mem_Ioc.mp h1.1
      exact ⟨h1.2, h2.1, h2.2⟩
    have hfree_C : ∀ n ∈ p413_I K, ∀ p ∈ U, p ∣ n - k → ∀ j : Fin K, p ≤ p413_R K j → ¬ p ∣ n - (j.1 + 1) := by
      intro n hn p hpU hpnk j _ hpnj
      have hlo : 2 ^ (2 ^ K) < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      have hsub : (n - (j.1 + 1)) - (n - k) = k - (j.1 + 1) := by
        have := j.2; omega
      have hpd : p ∣ k - (j.1 + 1) := hsub ▸ Nat.dvd_sub hpnj hpnk
      exact (Finset.mem_filter.mp hpU).2 j hpd
    have hU_sum : ∑ p ∈ U, (1 : ℝ) / (p : ℝ) ≤ 84 * (k : ℝ) := by
      have hW₀2 : 2 ≤ K ^ 4 := p413_W₀_ge_two hK
      have hsub : U ⊆ (Finset.Ioc (2 ^ 1) (2 ^ (2 ^ K + 1))).filter Nat.Prime := by
        intro p hp
        have ⟨hpr, hlo, hhi⟩ := hU_prop p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, hpr⟩
        have hf_le : p413_f K k ≤ 2 ^ K + 1 := Nat.div_le_self _ _
        exact le_trans hhi (Nat.pow_le_pow_right (by norm_num) hf_le)
      have h1 : ∑ p ∈ U, (1 : ℝ) / (p : ℝ) ≤
          4 * (1 + Real.log (((2 ^ K + 1 : ℕ) : ℝ))) := by
        have hstep := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_primes_Ioc_pow_two_range (a := 1) (b := 2 ^ K + 1) le_rfl (Nat.le_add_left 1 (2 ^ K)))
        simpa using hstep
      have hlog_le : Real.log ((2 ^ K + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
        have h2 : 2 ^ K + 1 ≤ 2 ^ (K + 1) := by
          rw [pow_succ']
          have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
          omega
        calc Real.log ((2 ^ K + 1 : ℕ) : ℝ)
            ≤ Real.log ((2 ^ (K + 1) : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast h2)
          _ = ((K + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          _ ≤ ((K + 1 : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
          _ = (K : ℝ) + 1 := by push_cast; ring
      have hKkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.le
      have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      linarith
    exact p413_moment_k_le hK k U (by omega) hk.2 hU_prop hfree_C hU_sum
  have hcard_Ioc : ((Finset.Ioc K (p413_Kmax K)).card : ℝ) ≤ (p413_Kmax K : ℝ) := by
    have : (Finset.Ioc K (p413_Kmax K)).card ≤ p413_Kmax K := by simp
    exact_mod_cast this
  calc ∑ k ∈ Finset.Ioc K (p413_Kmax K), ∑ n ∈ p413_BadC K k, p413_w K n
      ≤ ∑ k ∈ Finset.Ioc K (p413_Kmax K), (2 * ((1 / 10 : ℝ) ^ k) * p413_S₀ K +
          (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6) :=
        Finset.sum_le_sum hBadC_each
    _ = 2 * p413_S₀ K * (∑ k ∈ Finset.Ioc K (p413_Kmax K), (1 / 10 : ℝ) ^ k) +
        ((Finset.Ioc K (p413_Kmax K)).card : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) *
        (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        · ring
    _ ≤ 2 * p413_S₀ K * (1 / 9 : ℝ) +
        (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
        have hsub : Finset.Ioc K (p413_Kmax K) ⊆ Finset.Icc 1 (p413_Kmax K) := by
          intro k hk; simp only [mem_Ioc, mem_Icc] at hk ⊢; omega
        have hg := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (p413_geom10 (p413_Kmax K))
        have h1 := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 2 * p413_S₀ K)
        have h2 : ((Finset.Ioc K (p413_Kmax K)).card : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) *
            (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 ≤
            (p413_Kmax K : ℝ) * (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by
          have : 0 ≤ (2 : ℝ) ^ ((2 ^ K + 1) / 20) * (∏ i : Fin K, (p413_R K i : ℝ)) ^ 6 := by positivity
          nlinarith
        linarith
    _ ≤ (1 / 4 : ℝ) * p413_S₀ K := by linarith [p413_CRT_budget hK]

/- Existence of a `(1/10000)`-barrier in `(2^(2^K), 2 * 2^(2^K)]` and final theorem -/

private lemma p413_exists_barrier {K : ℕ} (hK : 100 ≤ K) :
    ∃ n ∈ Finset.Ioc (2 ^ (2 ^ K)) (2 * 2 ^ (2 ^ K)),
      IsBarrier (fun m => (1 / 10000 : ℝ) * ω m) n := by
  set W₀ := K ^ 4
  set W := primorial W₀
  set X := 2 ^ (2 ^ K)
  set I := p413_I K
  set w := p413_w K
  set S₀ := p413_S₀ K
  let BadAll : Finset ℕ :=
    (Finset.univ.biUnion (p413_BadA K)) ∪
    (Finset.univ.biUnion (p413_BadB K)) ∪
    (Finset.Ioc K (p413_Kmax K)).biUnion (p413_BadC K)
  have hBadAll_sub : BadAll ⊆ I := by
    intro n hn
    simp only [BadAll, mem_union, mem_biUnion, mem_univ, true_and] at hn
    rcases hn with (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨k, _, hk⟩
    · exact (Finset.mem_filter.mp hj).1
    · exact (Finset.mem_filter.mp hj).1
    · exact (Finset.mem_filter.mp hk).1
  have hBadAll_lt : ∑ n ∈ BadAll, w n < S₀ := by
    have h1 : ∑ n ∈ BadAll, w n ≤
        (∑ n ∈ Finset.univ.biUnion (p413_BadA K), w n) +
        (∑ n ∈ Finset.univ.biUnion (p413_BadB K), w n) +
        ∑ n ∈ (Finset.Ioc K (p413_Kmax K)).biUnion (p413_BadC K), w n := by
      have ha := sum_union_le_of_nonneg
        (s := (Finset.univ.biUnion (p413_BadA K)) ∪ (Finset.univ.biUnion (p413_BadB K)))
        (t := (Finset.Ioc K (p413_Kmax K)).biUnion (p413_BadC K))
        (f := w) (fun _ _ => sq_nonneg _)
      have hb := sum_union_le_of_nonneg
        (s := Finset.univ.biUnion (p413_BadA K))
        (t := Finset.univ.biUnion (p413_BadB K))
        (f := w) (fun _ _ => sq_nonneg _)
      linarith
    have hA := (sum_biUnion_le_of_nonneg (s := (Finset.univ : Finset (Fin K))) (t := p413_BadA K)
      (f := w) (fun _ _ _ _ => sq_nonneg _)).trans (p413_badA_sum_le hK)
    have hB := (sum_biUnion_le_of_nonneg (s := (Finset.univ : Finset (Fin K))) (t := p413_BadB K)
      (f := w) (fun _ _ _ _ => sq_nonneg _)).trans (p413_badB_sum_le hK)
    have hC := (sum_biUnion_le_of_nonneg (s := Finset.Ioc K (p413_Kmax K)) (t := p413_BadC K)
      (f := w) (fun _ _ _ _ => sq_nonneg _)).trans (p413_badC_sum_le hK)
    linarith [p413_S₀_pos hK]
  have hgood_nonempty : (I \ BadAll).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hEq : I = BadAll := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hBadAll_sub
    have : ∑ n ∈ BadAll, w n = S₀ := by change ∑ n ∈ BadAll, w n = ∑ n ∈ I, w n; rw [hEq]
    linarith
  obtain ⟨n, hn⟩ := hgood_nonempty
  rw [Finset.mem_sdiff] at hn
  have hn_I : n ∈ I := hn.1
  have hn_notBad : n ∉ BadAll := hn.2
  have hn_ioc : n ∈ Finset.Ioc X (2 * X) := (Finset.mem_filter.mp hn_I).1
  have hWn : W ∣ n := (Finset.mem_filter.mp hn_I).2
  have hhi : n ≤ 2 * X := (Finset.mem_Ioc.mp hn_ioc).2
  refine ⟨n, hn_ioc, ?_⟩
  intro m hm
  set k := n - m
  have hk1 : 1 ≤ k := by omega
  have hm_eq : m = n - k := by omega
  have homega_eq : ω m = m.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  suffices hcard : m.primeFactors.card ≤ 10000 * k by
    have hcardR : (ω m : ℝ) ≤ 10000 * (k : ℝ) := by
      rw [homega_eq]; exact_mod_cast hcard
    have hkR : (k : ℝ) = (n : ℝ) - (m : ℝ) := by
      dsimp [k]; rw [Nat.cast_sub hm.le]
    linarith
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hm_le_2X : m ≤ 2 ^ (2 ^ K + 1) := by
    calc m ≤ 2 * X := le_trans hm.le hhi
      _ = 2 ^ (2 ^ K + 1) := by dsimp [X]; rw [pow_succ']
  -- Case 1: k > Kmax (deterministic)
  by_cases hkmax : p413_Kmax K < k
  · have h1 := card_primeFactors_le_of_le_pow_two hm1 hm_le_2X
    have h2 : 2 ^ K + 1 < 20 * k := by unfold p413_Kmax at hkmax; omega
    omega
  push Not at hkmax
  -- For 1 ≤ k ≤ Kmax: decompose m.primeFactors into ≤ W₀, (W₀, Z k], and > Z k
  have hsmall_le : (m.primeFactors.filter (· ≤ W₀)).card ≤ k := by
    have hsub : m.primeFactors.filter (· ≤ W₀) ⊆ Finset.Icc 1 k := by
      intro p hp
      simp only [mem_filter, Nat.mem_primeFactors, mem_Icc] at hp ⊢
      have hpW : p ∣ W := hp.1.1.dvd_primorial_iff.mpr hp.2
      have hpn : p ∣ n := dvd_trans hpW hWn
      have hpk : p ∣ k := by
        have hsub_eq : n - m = k := rfl
        exact hsub_eq ▸ Nat.dvd_sub hpn hp.1.2.1
      exact ⟨hp.1.1.one_le, Nat.le_of_dvd (by omega) hpk⟩
    simpa using Finset.card_le_card hsub
  have hlarge_le : (m.primeFactors.filter (p413_Z K k < ·)).card ≤ 40 * k := by
    have h1 := omega_gt_pow_two_le (f := p413_f K k) hm1 hm_le_2X
    have hfk1 : 1 ≤ p413_f K k := by
      unfold p413_f; exact Nat.div_pos (by unfold p413_Kmax at hkmax; omega) (by positivity)
    have hfk_ge : 2 ^ K + 1 < 20 * k * (p413_f K k + 1) := by
      unfold p413_f
      have hmod := Nat.div_add_mod (2 ^ K + 1) (20 * k)
      have hlt := Nat.mod_lt (2 ^ K + 1) (show 0 < 20 * k by positivity)
      nlinarith
    have h2 : 2 ^ K + 1 < 40 * k * p413_f K k := by nlinarith
    have h3 : (m.primeFactors.filter (p413_Z K k < ·)).card * p413_f K k < (40 * k) * p413_f K k := by
      calc (m.primeFactors.filter (p413_Z K k < ·)).card * p413_f K k ≤ 2 ^ K + 1 := h1
        _ < 40 * k * p413_f K k := h2
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)
  by_cases hkK : k ≤ K
  · -- Subcase A: 1 ≤ k ≤ K
    let j : Fin K := ⟨k - 1, by omega⟩
    have hj_eq : j.1 + 1 = k := by dsimp [j]; omega
    have hnotA : n ∉ p413_BadA K j := fun h =>
      hn_notBad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)))
    have hnotB : n ∉ p413_BadB K j := fun h =>
      hn_notBad (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)))
    have hA_card : (m.primeFactors.filter (· ∈ (Finset.Ioc W₀ (p413_R K j)).filter Nat.Prime)).card <
        5000 * k := by
      by_contra hge; push Not at hge
      apply hnotA
      unfold p413_BadA
      rw [Finset.mem_filter, hj_eq, ← hm_eq]
      exact ⟨hn_I, hge⟩
    have hB_card : (m.primeFactors.filter (· ∈ (Finset.Ioc (p413_R K j) (p413_Z K k)).filter Nat.Prime)).card <
        1000 * k := by
      by_contra hge; push Not at hge
      apply hnotB
      unfold p413_BadB
      rw [Finset.mem_filter, hj_eq, ← hm_eq]
      exact ⟨hn_I, hge⟩
    have hcover : m.primeFactors ⊆
        (m.primeFactors.filter (· ≤ W₀)) ∪
        (m.primeFactors.filter (· ∈ (Finset.Ioc W₀ (p413_R K j)).filter Nat.Prime)) ∪
        (m.primeFactors.filter (· ∈ (Finset.Ioc (p413_R K j) (p413_Z K k)).filter Nat.Prime)) ∪
        (m.primeFactors.filter (p413_Z K k < ·)) := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      simp only [mem_union, mem_filter, mem_Ioc]
      by_cases h1 : p ≤ W₀
      · left; left; left; exact ⟨hp, h1⟩
      · by_cases h2 : p ≤ p413_R K j
        · left; left; right; exact ⟨hp, ⟨by omega, h2⟩, hpr⟩
        · by_cases h3 : p ≤ p413_Z K k
          · left; right; exact ⟨hp, ⟨by omega, h3⟩, hpr⟩
          · right; exact ⟨hp, by omega⟩
    have hcard_le := Finset.card_le_card hcover
    have hu1 := Finset.card_union_le
      ((m.primeFactors.filter (· ≤ W₀)) ∪
       (m.primeFactors.filter (· ∈ (Finset.Ioc W₀ (p413_R K j)).filter Nat.Prime)) ∪
       (m.primeFactors.filter (· ∈ (Finset.Ioc (p413_R K j) (p413_Z K k)).filter Nat.Prime)))
      (m.primeFactors.filter (p413_Z K k < ·))
    have hu2 := Finset.card_union_le
      ((m.primeFactors.filter (· ≤ W₀)) ∪
       (m.primeFactors.filter (· ∈ (Finset.Ioc W₀ (p413_R K j)).filter Nat.Prime)))
      (m.primeFactors.filter (· ∈ (Finset.Ioc (p413_R K j) (p413_Z K k)).filter Nat.Prime))
    have hu3 := Finset.card_union_le
      (m.primeFactors.filter (· ≤ W₀))
      (m.primeFactors.filter (· ∈ (Finset.Ioc W₀ (p413_R K j)).filter Nat.Prime))
    omega
  · -- Subcase B: K < k ≤ Kmax
    push Not at hkK
    have hnotC : n ∉ p413_BadC K k := fun h =>
      hn_notBad (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ioc.mpr ⟨hkK, hkmax⟩, h⟩))
    set G_k := ((Finset.Ioc W₀ (p413_Z K k)).filter Nat.Prime).filter
      (fun p => ∀ j : Fin K, ¬ p ∣ k - (j.1 + 1))
    set B_k := ((Finset.Ioc W₀ (p413_Z K k)).filter Nat.Prime).filter
      (fun p => ∃ j : Fin K, p ∣ k - (j.1 + 1))
    have hC_card : (m.primeFactors.filter (· ∈ G_k)).card < 1000 * k := by
      by_contra hge; push Not at hge
      apply hnotC
      unfold p413_BadC
      rw [Finset.mem_filter, ← hm_eq]
      exact ⟨hn_I, hge⟩
    have hBk_card : (m.primeFactors.filter (· ∈ B_k)).card ≤ k := by
      have h1 : (m.primeFactors.filter (· ∈ B_k)).card ≤ B_k.card :=
        Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2
      exact le_trans h1 (p413_bad_primes_card_le hK hkK)
    have hcover : m.primeFactors ⊆
        (m.primeFactors.filter (· ≤ W₀)) ∪
        (m.primeFactors.filter (· ∈ B_k)) ∪
        (m.primeFactors.filter (· ∈ G_k)) ∪
        (m.primeFactors.filter (p413_Z K k < ·)) := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      simp only [mem_union, mem_filter]
      by_cases h1 : p ≤ W₀
      · left; left; left; exact ⟨hp, h1⟩
      · by_cases h2 : p ≤ p413_Z K k
        · have hp_ioc : p ∈ (Finset.Ioc W₀ (p413_Z K k)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hpr⟩
          by_cases h3 : ∃ j : Fin K, p ∣ k - (j.1 + 1)
          · left; left; right; exact ⟨hp, Finset.mem_filter.mpr ⟨hp_ioc, h3⟩⟩
          · push Not at h3
            left; right; exact ⟨hp, Finset.mem_filter.mpr ⟨hp_ioc, h3⟩⟩
        · right; exact ⟨hp, by omega⟩
    have hcard_le := Finset.card_le_card hcover
    have hu1 := Finset.card_union_le
      ((m.primeFactors.filter (· ≤ W₀)) ∪ (m.primeFactors.filter (· ∈ B_k)) ∪
       (m.primeFactors.filter (· ∈ G_k)))
      (m.primeFactors.filter (p413_Z K k < ·))
    have hu2 := Finset.card_union_le
      ((m.primeFactors.filter (· ≤ W₀)) ∪ (m.primeFactors.filter (· ∈ B_k)))
      (m.primeFactors.filter (· ∈ G_k))
    have hu3 := Finset.card_union_le
      (m.primeFactors.filter (· ≤ W₀))
      (m.primeFactors.filter (· ∈ B_k))
    omega

theorem erdos_413.parts.ii :
    (∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite) := by
  refine ⟨1 / 10000, by norm_num, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  let K := max 100 N
  obtain ⟨n, hn_ioc, hbar⟩ := p413_exists_barrier (K := K) (le_max_left 100 N)
  refine ⟨n, hbar, ?_⟩
  have h1 : N ≤ K := le_max_right 100 N
  have h2 : K < 2 ^ K := Nat.lt_two_pow_self
  have h3 : 2 ^ K < 2 ^ (2 ^ K) := Nat.lt_two_pow_self
  have h4 : 2 ^ (2 ^ K) < n := (Finset.mem_Ioc.mp hn_ioc).1
  omega

end OpenProofs.Erdos413
