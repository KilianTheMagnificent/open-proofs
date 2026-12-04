import FormalConjectures.ErdosProblems.«453»

/-!
# `Erdos453.erdos_453`

Upstream: `Erdos453.erdos_453` (category research solved), `FormalConjectures/ErdosProblems/453.lean` line 60.
Proof idea: Following Pomerance (1979), suppose for contradiction that for all `n ≥ N` there exists
`i < n` with `p_n ^ 2 < p_{n+i} * p_{n-i}`, where `p_k = Nat.nth Nat.Prime k`. First establish
`log p_k / k → 0` via the elementary central binomial bound
`4 ^ m ≤ 2 * m * centralBinom m ≤ (2 * m) ^ (π(2 * m) + 1)` at `m = p_k / 2`, which gives
`log p_k / k ≤ (log p_k) ^ 2 / ((log 4 / 4) * (p_k - 1)) → 0`. Then choose a small positive slope
`c = (log p_{N+1} - log p_N) / (2 * (N + 1))` and consider `g k = log p_k - c * k`. Because
`g k ≤ log p_N < g (N + 1)` for `k ≤ N` and `g k < 0 < g (N + 1)` for sufficiently large `k`,
`g` attains a global maximum at some `n > N`. For any `i < n`, maximality gives
`g (n + i) + g (n - i) ≤ 2 * g n`, whence `log p_{n+i} + log p_{n-i} ≤ 2 * log p_n`,
contradicting `p_n ^ 2 < p_{n+i} * p_{n-i}`.
-/

open Erdos453

namespace OpenProofs.Erdos453

private lemma centralBinom_le_pow_primeCounting (m : ℕ) (hm : 0 < m) :
    Nat.centralBinom m ≤ (2 * m) ^ Nat.primeCounting (2 * m) := by
  have hprod :
      ∏ q ∈ Nat.primesLE (2 * m), q ^ (Nat.centralBinom m).factorization q =
        Nat.centralBinom m := by
    conv_rhs => rw [← Nat.prod_pow_factorization_centralBinom m]
    rw [Nat.primesLE_eq_filter_range]
    apply Finset.prod_subset (Finset.filter_subset Nat.Prime (Finset.range (2 * m + 1)))
    intro q hq hnot
    have hnotprime : ¬ q.Prime := fun hp => hnot (Finset.mem_filter.mpr ⟨hq, hp⟩)
    simp [Nat.factorization_eq_zero_of_not_prime _ hnotprime]
  calc
    Nat.centralBinom m
        = ∏ q ∈ Nat.primesLE (2 * m), q ^ (Nat.centralBinom m).factorization q := hprod.symm
    _ ≤ ∏ _q ∈ Nat.primesLE (2 * m), (2 * m) := by
          refine Finset.prod_le_prod' ?_
          intro q _
          exact Nat.pow_factorization_choose_le (n := 2 * m) (k := m) (by omega)
    _ = (2 * m) ^ (Nat.primesLE (2 * m)).card := Finset.prod_const _
    _ = (2 * m) ^ Nat.primeCounting (2 * m) := by rw [Nat.primesLE_card_eq_primeCounting]

private lemma four_pow_half_nth_prime_le (k : ℕ) (hk : 1 ≤ k) :
    4 ^ (Nat.nth Nat.Prime k / 2) ≤ (Nat.nth Nat.Prime k) ^ (k + 1) := by
  set p := Nat.nth Nat.Prime k
  set m := p / 2
  have hp_prime : p.Prime := Nat.prime_nth_prime k
  have hp_ge : k + 2 ≤ p := Nat.add_two_le_nth_prime k
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hp_eq : 2 * m + 1 = p := by omega
  have hm_pos : 0 < m := by omega
  have hpi : Nat.primeCounting (2 * m) = k := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, hp_eq]
    exact Nat.primeCounting'_nth_eq k
  calc
    4 ^ m ≤ 2 * m * Nat.centralBinom m := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm_pos
    _ ≤ 2 * m * (2 * m) ^ Nat.primeCounting (2 * m) :=
          Nat.mul_le_mul_left _ (centralBinom_le_pow_primeCounting m hm_pos)
    _ = (2 * m) ^ (k + 1) := by rw [hpi, pow_succ']
    _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left (by omega) _

private lemma tendsto_log_nth_prime_div_atTop :
    Filter.Tendsto (fun k : ℕ => Real.log (Nat.nth Nat.Prime k : ℝ) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  set a : ℝ := Real.log 4 / 4
  set b : ℝ := -(Real.log 4 / 4)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha_pos : 0 < a := by positivity
  have hupper_tendsto :
      Filter.Tendsto
        (fun k : ℕ => Real.log (Nat.nth Nat.Prime k : ℝ) ^ 2 / (a * (Nat.nth Nat.Prime k : ℝ) + b))
        Filter.atTop (nhds 0) := by
    have hp_top : Filter.Tendsto (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (show k ≤ Nat.nth Nat.Prime k by
        have := Nat.add_two_le_nth_prime k; omega)
    exact (Real.tendsto_pow_log_div_mul_add_atTop a b 2 ha_pos.ne').comp hp_top
  refine squeeze_zero' ?_ ?_ hupper_tendsto
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have hp_ge : (1 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.nth Nat.Prime k by
        have := Nat.add_two_le_nth_prime k; omega)
    exact div_nonneg (Real.log_nonneg hp_ge) (Nat.cast_nonneg k)
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    set p : ℕ := Nat.nth Nat.Prime k
    set m : ℕ := p / 2
    have hp_prime : p.Prime := Nat.prime_nth_prime k
    have hp_ge : k + 2 ≤ p := Nat.add_two_le_nth_prime k
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hp_eq : 2 * m + 1 = p := by omega
    have hm_real : (m : ℝ) = ((p : ℝ) - 1) / 2 := by
      have hcast : (2 : ℝ) * (m : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp_eq
      linarith
    have hpow_nat : 4 ^ m ≤ p ^ (k + 1) := four_pow_half_nth_prime_le k hk
    have hpow_real : (4 : ℝ) ^ m ≤ (p : ℝ) ^ (k + 1) := by exact_mod_cast hpow_nat
    have hlog_ineq : (m : ℝ) * Real.log 4 ≤ ((k : ℝ) + 1) * Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_real
      rw [Real.log_pow, Real.log_pow] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hden_pos : 0 < a * (p : ℝ) + b := by
      have : a * (p : ℝ) + b = (Real.log 4 / 4) * ((p : ℝ) - 1) := by
        simp only [a, b]; ring
      rw [this]
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have hkey : a * (p : ℝ) + b ≤ (k : ℝ) * Real.log (p : ℝ) := by
      have h1 : ((p : ℝ) - 1) / 2 * Real.log 4 ≤ (2 * (k : ℝ)) * Real.log (p : ℝ) := by
        calc
          ((p : ℝ) - 1) / 2 * Real.log 4 = (m : ℝ) * Real.log 4 := by rw [hm_real]
          _ ≤ ((k : ℝ) + 1) * Real.log (p : ℝ) := hlog_ineq
          _ ≤ (2 * (k : ℝ)) * Real.log (p : ℝ) := by gcongr
      have h2 : a * (p : ℝ) + b = ((p : ℝ) - 1) / 2 * Real.log 4 / 2 := by
        simp only [a, b]; ring
      linarith
    rw [div_le_div_iff₀ hk_pos hden_pos]
    calc
      Real.log (p : ℝ) * (a * (p : ℝ) + b)
          ≤ Real.log (p : ℝ) * ((k : ℝ) * Real.log (p : ℝ)) := by gcongr
      _ = Real.log (p : ℝ) ^ 2 * (k : ℝ) := by ring

theorem erdos_453 : ¬ EventuallyHasPrimeWitness := by
  intro h
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ i : ℕ, i < n ∧
        (Nat.nth Nat.Prime n) ^ (2 : ℕ) <
          Nat.nth Nat.Prime (n + i) * Nat.nth Nat.Prime (n - i) at h
  obtain ⟨N, hN⟩ := h
  set f : ℕ → ℝ := fun k => Real.log (Nat.nth Nat.Prime k : ℝ)
  have hf_strictMono : StrictMono f := by
    intro a b hab
    have hlt_nat : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime hab
    have hpos : (0 : ℝ) < (Nat.nth Nat.Prime a : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime a).pos
    exact Real.log_lt_log hpos (by exact_mod_cast hlt_nat)
  have hf0_pos : 0 < f 0 := by
    change 0 < Real.log (Nat.nth Nat.Prime 0 : ℝ)
    rw [Nat.nth_prime_zero_eq_two]
    exact Real.log_pos (by norm_num)
  have hfN_lt : f N < f (N + 1) := hf_strictMono (Nat.lt_succ_self N)
  set c : ℝ := (f (N + 1) - f N) / (2 * ((N : ℝ) + 1))
  have hc_pos : 0 < c := by
    have hnum : 0 < f (N + 1) - f N := sub_pos.mpr hfN_lt
    have hden : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
    exact div_pos hnum hden
  set g : ℕ → ℝ := fun k => f k - c * (k : ℝ)
  have hgN1_gt : f N < g (N + 1) := by
    have hden_ne : (2 * ((N : ℝ) + 1)) ≠ 0 := by positivity
    have hval : c * ((N + 1 : ℕ) : ℝ) = (f (N + 1) - f N) / 2 := by
      simp only [c, Nat.cast_add, Nat.cast_one]
      field_simp
    have : g (N + 1) = f (N + 1) - c * ((N + 1 : ℕ) : ℝ) := rfl
    linarith
  have hgN1_pos : 0 < g (N + 1) := by
    have hf0_le : f 0 ≤ f N := hf_strictMono.monotone (Nat.zero_le N)
    linarith
  have hg_le_N : ∀ k : ℕ, k ≤ N → g k < g (N + 1) := by
    intro k hk
    have hfk : f k ≤ f N := hf_strictMono.monotone hk
    have hck : 0 ≤ c * (k : ℝ) := mul_nonneg hc_pos.le (Nat.cast_nonneg k)
    have : g k = f k - c * (k : ℝ) := rfl
    linarith
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (tendsto_log_nth_prime_div_atTop.eventually (gt_mem_nhds hc_pos))
  set K : ℕ := max K₀ (N + 2)
  have hN1_lt_K : N + 1 < K := by omega
  have hg_ge_K : ∀ k : ℕ, K ≤ k → g k < g (N + 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiv : f k / (k : ℝ) < c := hK₀ k (by omega)
    have hfk_lt : f k < c * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hdiv
    have : g k = f k - c * (k : ℝ) := rfl
    linarith
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n, hn_mem, hn_max⟩ := Finset.exists_max_image (Finset.range K) g hne
  have hg_global : ∀ k : ℕ, g k ≤ g n := by
    intro k
    by_cases hk : k < K
    · exact hn_max k (Finset.mem_range.mpr hk)
    · have h1 : g k < g (N + 1) := hg_ge_K k (by omega)
      have h2 : g (N + 1) ≤ g n := hn_max (N + 1) (Finset.mem_range.mpr hN1_lt_K)
      linarith
  have hN_lt_n : N < n := by
    by_contra hle
    have h1 : g n < g (N + 1) := hg_le_N n (by omega)
    have h2 : g (N + 1) ≤ g n := hg_global (N + 1)
    linarith
  obtain ⟨i, hi_lt, hi_ineq⟩ := hN n (by omega)
  have hlog_strict : 2 * f n < f (n + i) + f (n - i) := by
    have hreal : ((Nat.nth Nat.Prime n : ℝ) ^ (2 : ℕ)) <
        (Nat.nth Nat.Prime (n + i) : ℝ) * (Nat.nth Nat.Prime (n - i) : ℝ) := by
      exact_mod_cast hi_ineq
    have hpos_n : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime n).pos
    have hpos_add : (0 : ℝ) < (Nat.nth Nat.Prime (n + i) : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime (n + i)).pos
    have hpos_sub : (0 : ℝ) < (Nat.nth Nat.Prime (n - i) : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime (n - i)).pos
    have hlog := Real.log_lt_log (pow_pos hpos_n 2) hreal
    rw [Real.log_pow, Real.log_mul hpos_add.ne' hpos_sub.ne'] at hlog
    simpa [f] using hlog
  have hmax_add : f (n + i) - c * ((n + i : ℕ) : ℝ) ≤ f n - c * (n : ℝ) := hg_global (n + i)
  have hmax_sub : f (n - i) - c * ((n - i : ℕ) : ℝ) ≤ f n - c * (n : ℝ) := hg_global (n - i)
  have hcast_add : ((n + i : ℕ) : ℝ) = (n : ℝ) + (i : ℝ) := Nat.cast_add n i
  have hcast_sub : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi_lt.le
  rw [hcast_add] at hmax_add
  rw [hcast_sub] at hmax_sub
  linarith

end OpenProofs.Erdos453
