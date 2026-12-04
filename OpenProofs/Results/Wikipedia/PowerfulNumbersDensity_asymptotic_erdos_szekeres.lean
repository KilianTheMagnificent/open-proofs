import FormalConjectures.Wikipedia.PowerfulNumbersDensity

/-!
# `PowerfulNumbersDensity.asymptotic_erdos_szekeres`

Upstream: `PowerfulNumbersDensity.asymptotic_erdos_szekeres` (category research solved), `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean` line 60.
Proof idea: Every positive powerful integer `n` has a unique representation `n = a ^ 2 * b ^ 3` with `0 < a` and `b` squarefree (taking `b` to be the product of primes appearing to an odd exponent in `n`). Thus for `x ≥ 1`, letting `M = ⌊x ^ (1/3)⌋₊`, we have `Q x = ∑_{b ≤ M, b squarefree} ⌊√(x / b^3)⌋₊`. Replacing each floor by `x^(1/2) / b^(3/2)` introduces an error at most `M ≤ x^(1/3)`. Meanwhile, unique decomposition `n = b * c^2` (`b` squarefree, `c > 0`) together with `tsum_mul_tsum_of_summable_norm` gives `(∑'_{b sqfree} b^(-3/2)) * ζ(3) = ζ(3/2)`, so `A = ∑'_{b sqfree} b^(-3/2)`. Finally, the elementary telescoping bound `1 / (n + 1)^(3/2) ≤ 2 / √n - 2 / √(n + 1)` bounds the tail `A - ∑_{b ≤ M, sqfree} b^(-3/2)` by `2 / √M ≤ 2√2 · x^(-1/6)`, so multiplying by `x^(1/2)` gives `|Q x - A * x^(1/2)| ≤ 4 * x^(1/3)` for all `x ≥ 1`.
-/

open Filter Asymptotics Real
open PowerfulNumbersDensity

namespace OpenProofs.PowerfulNumbersDensity

section Helpers

private lemma powerful_iff_exists_sq_mul_cube {n : ℕ} (hn : 0 < n) :
    n.Powerful ↔ ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = n := by
  constructor
  · intro hpow
    let b : ℕ := n.primeFactors.prod (fun p => p ^ (n.factorization p % 2))
    let a : ℕ := n.primeFactors.prod
      (fun p => p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2))
    have ha_pos : 0 < a :=
      Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
    have hb_pos : 0 < b :=
      Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
    have hb_sqf : Squarefree b := by
      rw [Nat.squarefree_iff_factorization_le_one hb_pos.ne']
      intro q
      have hne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p % 2) ≠ 0 :=
        fun p hp => pow_ne_zero _ (Nat.pos_of_mem_primeFactors hp).ne'
      have hfac : b.factorization =
          ∑ p ∈ n.primeFactors, (p ^ (n.factorization p % 2)).factorization :=
        Nat.factorization_prod hne
      rw [hfac, Finsupp.finsetSum_apply]
      have hterm : ∀ p ∈ n.primeFactors,
          (p ^ (n.factorization p % 2)).factorization q =
            if p = q then n.factorization p % 2 else 0 := by
        intro p hp
        rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> omega
    have hmul : a ^ 2 * b ^ 3 = n := by
      dsimp only [a, b]
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      have heq : ∀ p ∈ n.primeFactors,
          (p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2)) ^ 2 *
            (p ^ (n.factorization p % 2)) ^ 3 = p ^ (n.factorization p) := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ^ 2 ∣ n := hpow p hp
        have hge2 : 2 ≤ n.factorization p := by
          have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_prime.ne_zero) hn.ne').mpr hdvd p
          simpa [hp_prime.factorization_pow] using hle
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      rw [Finset.prod_congr rfl heq]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    exact ⟨a, b, ha_pos, hb_sqf, hmul⟩
  · rintro ⟨a, b, -, -, rfl⟩ p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hdvd with h1 | h2
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp_prime.dvd_of_dvd_pow h1) 2) _
    · exact dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow p (by norm_num : 2 ≤ 3))
          (pow_dvd_pow_of_dvd (hp_prime.dvd_of_dvd_pow h2) 3)) _

private lemma sq_mul_cube_injective {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : Squarefree b₁) (ha₂ : 0 < a₂) (hb₂ : Squarefree b₂)
    (h : a₁ ^ 2 * b₁ ^ 3 = a₂ ^ 2 * b₂ ^ 3) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb₁0 : b₁ ≠ 0 := hb₁.ne_zero
  have hb₂0 : b₂ ≠ 0 := hb₂.ne_zero
  have hfac : ∀ p : ℕ,
      2 * a₁.factorization p + 3 * b₁.factorization p =
        2 * a₂.factorization p + 3 * b₂.factorization p := by
    intro p
    have hp := congrArg (fun m => m.factorization p) h
    rw [Nat.factorization_mul (pow_ne_zero 2 ha₁.ne') (pow_ne_zero 3 hb₁0),
      Nat.factorization_mul (pow_ne_zero 2 ha₂.ne') (pow_ne_zero 3 hb₂0),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hp
    exact hp
  have hb_fac : ∀ p : ℕ, b₁.factorization p = b₂.factorization p := by
    intro p
    have h1 := (Nat.squarefree_iff_factorization_le_one hb₁0).mp hb₁ p
    have h2 := (Nat.squarefree_iff_factorization_le_one hb₂0).mp hb₂ p
    have h3 := hfac p
    omega
  have ha_fac : ∀ p : ℕ, a₁.factorization p = a₂.factorization p := by
    intro p
    have h3 := hfac p
    have hb := hb_fac p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha₁.ne' ha₂.ne' ha_fac,
    Nat.eq_of_factorization_eq hb₁0 hb₂0 hb_fac⟩

private lemma sqfree_mul_sq_injective {b₁ c₁ b₂ c₂ : ℕ}
    (hb₁ : Squarefree b₁) (hc₁ : 0 < c₁) (hb₂ : Squarefree b₂) (hc₂ : 0 < c₂)
    (h : b₁ * c₁ ^ 2 = b₂ * c₂ ^ 2) : b₁ = b₂ ∧ c₁ = c₂ := by
  have hb₁0 : b₁ ≠ 0 := hb₁.ne_zero
  have hb₂0 : b₂ ≠ 0 := hb₂.ne_zero
  have hfac : ∀ p : ℕ,
      b₁.factorization p + 2 * c₁.factorization p =
        b₂.factorization p + 2 * c₂.factorization p := by
    intro p
    have hp := congrArg (fun m => m.factorization p) h
    rw [Nat.factorization_mul hb₁0 (pow_ne_zero 2 hc₁.ne'),
      Nat.factorization_mul hb₂0 (pow_ne_zero 2 hc₂.ne'),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hp
    exact hp
  have hb_fac : ∀ p : ℕ, b₁.factorization p = b₂.factorization p := by
    intro p
    have h1 := (Nat.squarefree_iff_factorization_le_one hb₁0).mp hb₁ p
    have h2 := (Nat.squarefree_iff_factorization_le_one hb₂0).mp hb₂ p
    have h3 := hfac p
    omega
  have hc_fac : ∀ p : ℕ, c₁.factorization p = c₂.factorization p := by
    intro p
    have h3 := hfac p
    have hb := hb_fac p
    omega
  exact ⟨Nat.eq_of_factorization_eq hb₁0 hb₂0 hb_fac,
    Nat.eq_of_factorization_eq hc₁.ne' hc₂.ne' hc_fac⟩

private lemma riemannZeta_re_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hsC]
  have hterm : ∀ n : ℕ, 1 / (n : ℂ) ^ (s : ℂ) = ((1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    intro n
    rcases n with _ | n
    · have hs0 : s ≠ 0 := by linarith
      have hsC0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
      simp [Complex.zero_cpow hsC0, Real.zero_rpow hs0]
    · have hpos : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
      have hcpow : ((n + 1 : ℕ) : ℂ) ^ (s : ℂ) = ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow hpos s).symm
      rw [hcpow]
      push_cast
      rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

private noncomputable def sqfTerm (b : ℕ) : ℝ :=
  if Squarefree b then 1 / (b : ℝ) ^ ((3 : ℝ) / 2) else 0

private lemma sqfTerm_nonneg (b : ℕ) : 0 ≤ sqfTerm b := by
  unfold sqfTerm
  split_ifs
  · positivity
  · exact le_rfl

private lemma sqfTerm_le (b : ℕ) : sqfTerm b ≤ 1 / (b : ℝ) ^ ((3 : ℝ) / 2) := by
  unfold sqfTerm
  split_ifs
  · exact le_rfl
  · positivity

private lemma summable_sqfTerm : Summable sqfTerm :=
  Summable.of_nonneg_of_le sqfTerm_nonneg sqfTerm_le
    (Real.summable_one_div_nat_rpow.mpr (by norm_num))

private lemma A_eq_tsum_sqfTerm : A = ∑' b : ℕ, sqfTerm b := by
  have h32 : (riemannZeta (3 / 2)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have := riemannZeta_re_eq_tsum (s := (3 : ℝ) / 2) (by norm_num)
    simpa using this
  have h3 : (riemannZeta 3).re = ∑' n : ℕ, 1 / (n : ℝ) ^ (3 : ℝ) := by
    have := riemannZeta_re_eq_tsum (s := (3 : ℝ)) (by norm_num)
    simpa using this
  have hsumm32 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hsumm3 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h3_pos : 0 < (riemannZeta 3).re := by
    rw [h3]
    have h1 : (1 : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (3 : ℝ) := by
      have := hsumm3.le_tsum 1 (fun n _ => by positivity)
      simpa using this
    linarith
  have hnorm_f : Summable (fun b : ℕ => ‖sqfTerm b‖) := by
    simpa [Real.norm_of_nonneg (sqfTerm_nonneg _)] using summable_sqfTerm
  have hnorm_g : Summable (fun c : ℕ => ‖1 / (c : ℝ) ^ (3 : ℝ)‖) := by
    convert hsumm3 using 1
    ext c
    exact Real.norm_of_nonneg (by positivity)
  have hprod :
      (∑' b : ℕ, sqfTerm b) * (∑' c : ℕ, 1 / (c : ℝ) ^ (3 : ℝ)) =
        ∑' p : ℕ × ℕ, sqfTerm p.1 * (1 / (p.2 : ℝ) ^ (3 : ℝ)) :=
    tsum_mul_tsum_of_summable_norm hnorm_f hnorm_g
  have hreindex :
      (∑' p : ℕ × ℕ, sqfTerm p.1 * (1 / (p.2 : ℝ) ^ (3 : ℝ))) =
        ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => p.1.1 * p.1.2 ^ 2) ?_ ?_ ?_
    · rintro ⟨⟨b₁, c₁⟩, h₁⟩ ⟨⟨b₂, c₂⟩, h₂⟩ heq
      simp only [Function.mem_support, ne_eq] at h₁ h₂
      have hb₁ : Squarefree b₁ := by
        by_contra h
        exact h₁ (by simp [sqfTerm, h])
      have hb₂ : Squarefree b₂ := by
        by_contra h
        exact h₂ (by simp [sqfTerm, h])
      have hc₁ : 0 < c₁ := by
        by_contra h
        have hc0 : c₁ = 0 := by omega
        exact h₁ (by simp [hc0])
      have hc₂ : 0 < c₂ := by
        by_contra h
        have hc0 : c₂ = 0 := by omega
        exact h₂ (by simp [hc0])
      obtain ⟨rfl, rfl⟩ := sqfree_mul_sq_injective hb₁ hc₁ hb₂ hc₂ heq
      rfl
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hn (by simp)
      obtain ⟨b, c, hbc, hb⟩ := Nat.sq_mul_squarefree n
      have hc_pos : 0 < c := by
        by_contra h
        have hc0 : c = 0 := by omega
        rw [hc0] at hbc
        simp at hbc
        exact hn0 hbc.symm
      have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
      have hsupp : sqfTerm b * (1 / (c : ℝ) ^ (3 : ℝ)) ≠ 0 := by
        rw [sqfTerm, if_pos hb]
        positivity
      exact ⟨⟨(b, c), hsupp⟩, by dsimp; rw [mul_comm]; exact hbc⟩
    · rintro ⟨⟨b, c⟩, hbc⟩
      simp only [Function.mem_support, ne_eq] at hbc
      have hb : Squarefree b := by
        by_contra h
        exact hbc (by simp [sqfTerm, h])
      rw [sqfTerm, if_pos hb]
      have hpow : (((b * c ^ 2 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) =
          (b : ℝ) ^ ((3 : ℝ) / 2) * (c : ℝ) ^ (3 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (Nat.cast_nonneg b) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg c)]
        norm_num
      rw [hpow, one_div_mul_one_div]
  rw [A, h32, ← hreindex, ← hprod, ← h3, mul_div_cancel_right₀ _ h3_pos.ne']

private lemma Q_eq_sum_floor {x : ℝ} (hx : 1 ≤ x) :
    Q x = ∑ b ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊).filter Squarefree,
      ⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ := by
  let S : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n.Powerful)
  have hS_set : {n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x} = (S : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc]
    have hfl : (n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).symm
    constructor
    · rintro ⟨h0, hp, hle⟩
      exact ⟨⟨h0, hfl.mp hle⟩, hp⟩
    · rintro ⟨⟨h1, hle⟩, hp⟩
      exact ⟨h1, hp, hfl.mpr hle⟩
  rw [Q, hS_set, Set.ncard_coe_finset]
  let B : Finset ℕ := (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊).filter Squarefree
  let T : Finset (Σ _ : ℕ, ℕ) :=
    B.sigma (fun b => Finset.Icc 1 ⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊)
  have hT_card : T.card = ∑ b ∈ B, ⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  rw [← hT_card]
  symm
  refine Finset.card_bij (fun p _ => p.2 ^ 2 * p.1 ^ 3) ?_ ?_ ?_
  · rintro ⟨b, a⟩ hp
    simp only [T, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hb1, hbM⟩, hbsqf⟩, ⟨ha1, ha_fl⟩⟩ := hp
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hb3_pos : (0 : ℝ) < (b : ℝ) ^ 3 := pow_pos hb_pos 3
    have ha_le : (a : ℝ) ≤ Real.sqrt (x / (b : ℝ) ^ 3) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp ha_fl
    have hsq_le : (a : ℝ) ^ 2 ≤ x / (b : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
      rwa [Real.sq_sqrt (div_nonneg (by linarith) hb3_pos.le)] at h1
    have hmul_le : ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀ hb3_pos).mp hsq_le
    have hn_pos : 0 < a ^ 2 * b ^ 3 := by positivity
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hn_pos, (Nat.le_floor_iff (by linarith)).mpr hmul_le⟩, ?_⟩
    exact (powerful_iff_exists_sq_mul_cube hn_pos).mpr ⟨a, b, ha1, hbsqf, rfl⟩
  · rintro ⟨b₁, a₁⟩ h₁ ⟨b₂, a₂⟩ h₂ heq
    simp only [T, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := sq_mul_cube_injective h₁.2.1 h₁.1.2 h₂.2.1 h₂.1.2 heq
    rfl
  · intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn_fl⟩, hnpow⟩ := hn
    obtain ⟨a, b, ha_pos, hbsqf, rfl⟩ := (powerful_iff_exists_sq_mul_cube hn1).mp hnpow
    have hmul_le : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ x := by
      have := (Nat.le_floor_iff (by linarith)).mp hn_fl
      push_cast at this
      exact this
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hbsqf.ne_zero
    have ha1_real : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      nlinarith
    have hb3_le : (b : ℝ) ^ 3 ≤ x := by
      have : (0 : ℝ) ≤ (b : ℝ) ^ 3 := by positivity
      nlinarith
    have hb_le_rpow : (b : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
      have h1 : ((b : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hb3_le) (by norm_num)
      rwa [← Real.rpow_mul (Nat.cast_nonneg b), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at h1
    have hbM : b ≤ ⌊x ^ ((1 : ℝ) / 3)⌋₊ :=
      (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mpr hb_le_rpow
    have hb3_pos : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
    have ha_le_sqrt : (a : ℝ) ≤ Real.sqrt (x / (b : ℝ) ^ 3) := by
      rw [Real.le_sqrt (Nat.cast_nonneg a) (div_nonneg (by linarith) hb3_pos.le)]
      exact (le_div_iff₀ hb3_pos).mpr hmul_le
    have ha_fl : a ≤ ⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr ha_le_sqrt
    refine ⟨⟨b, a⟩, ?_, rfl⟩
    simp only [T, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hb1, hbM⟩, hbsqf⟩, ⟨ha_pos, ha_fl⟩⟩

private lemma one_div_rpow_three_halves_le_diff (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 / Real.sqrt n - 2 / Real.sqrt (n + 1 : ℕ) := by
  set u : ℝ := Real.sqrt n
  set v : ℝ := Real.sqrt (n + 1 : ℕ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hv_sq : v ^ 2 = (n : ℝ) + 1 := by
    have h := Real.sq_sqrt (Nat.cast_nonneg (n + 1))
    push_cast at h
    simpa [v] using h
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have hv3 : ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = v ^ 3 := by
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hnn,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hv3]
  have hdiff : 2 / u - 2 / v = 2 * (v - u) / (u * v) := by
    field_simp
  rw [hdiff, div_le_div_iff₀ (pow_pos hv_pos 3) (mul_pos hu_pos hv_pos)]
  have hv2_sub : (v - u) * (v + u) = 1 := by nlinarith [hu_sq, hv_sq]
  have hprod_le : u * v * (v + u) ≤ 2 * v ^ 3 := by nlinarith
  have hmul : 1 * (u * v) * (v + u) ≤ 2 * (v - u) * v ^ 3 * (v + u) := by
    calc 1 * (u * v) * (v + u)
        = u * v * (v + u) := by ring
      _ ≤ 2 * v ^ 3 := hprod_le
      _ = 2 * ((v - u) * (v + u)) * v ^ 3 := by rw [hv2_sub]; ring
      _ = 2 * (v - u) * v ^ 3 * (v + u) := by ring
  nlinarith

private lemma tail_rpow_three_halves_le (M : ℕ) (hM : 1 ≤ M) :
    ∑' k : ℕ, 1 / ((M + 1 + k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 / Real.sqrt M := by
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) (fun N => ?_)
  have hstep :
      ∑ k ∈ Finset.range N, 1 / ((M + 1 + k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
        ∑ k ∈ Finset.range N, (2 / Real.sqrt (M + k : ℕ) - 2 / Real.sqrt (M + k + 1 : ℕ)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h := one_div_rpow_three_halves_le_diff (M + k) (by omega)
    simpa [Nat.add_right_comm] using h
  have htele :
      ∑ k ∈ Finset.range N, (2 / Real.sqrt (M + k : ℕ) - 2 / Real.sqrt (M + k + 1 : ℕ)) =
        2 / Real.sqrt M - 2 / Real.sqrt (M + N : ℕ) := by
    have := Finset.sum_range_sub' (fun k => 2 / Real.sqrt (M + k : ℕ)) N
    simpa [Nat.add_assoc] using this
  have hnn : 0 ≤ 2 / Real.sqrt (M + N : ℕ) := by positivity
  linarith

end Helpers

theorem asymptotic_erdos_szekeres :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set M : ℕ := ⌊x ^ ((1 : ℝ) / 3)⌋₊
  have hx13_ge : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Real.one_le_rpow hx (by norm_num)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : x ^ ((1 : ℝ) / 3) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h0] at hlt
    norm_num at hlt
    linarith)
  have hM_le : (M : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hx13_lt : x ^ ((1 : ℝ) / 3) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_ge_half : x ^ ((1 : ℝ) / 3) / 2 ≤ (M : ℝ) := by
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hQ := Q_eq_sum_floor hx
  have hQ_cast :
      (Q x : ℝ) = ∑ b ∈ Finset.Icc 1 M,
        if Squarefree b then (⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) else 0 := by
    rw [hQ, Nat.cast_sum, Finset.sum_filter]
  have hsqrt_eq : ∀ b : ℕ, 1 ≤ b →
      Real.sqrt (x / (b : ℝ) ^ 3) = x ^ ((1 : ℝ) / 2) * (1 / (b : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro b hb
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    rw [Real.sqrt_div hx0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (b : ℝ) 3, ← Real.rpow_mul hb0]
    norm_num
    ring
  have hmain_sum :
      x ^ ((1 : ℝ) / 2) * ∑ b ∈ Finset.range (M + 1), sqfTerm b =
        ∑ b ∈ Finset.Icc 1 M,
          if Squarefree b then Real.sqrt (x / (b : ℝ) ^ 3) else 0 := by
    have hrange_eq : ∑ b ∈ Finset.range (M + 1), sqfTerm b = ∑ b ∈ Finset.Icc 1 M, sqfTerm b := by
      rw [Finset.sum_range_succ']
      have h0 : sqfTerm 0 = 0 := by simp [sqfTerm, not_squarefree_zero]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hrange_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    unfold sqfTerm
    split_ifs
    · exact (hsqrt_eq b hb1).symm
    · ring
  have hfloor_err :
      |(Q x : ℝ) - x ^ ((1 : ℝ) / 2) * ∑ b ∈ Finset.range (M + 1), sqfTerm b| ≤
        x ^ ((1 : ℝ) / 3) := by
    rw [hQ_cast, hmain_sum, ← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.Icc 1 M,
            ((if Squarefree b then (⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) else 0) -
              (if Squarefree b then Real.sqrt (x / (b : ℝ) ^ 3) else 0))|
        ≤ ∑ b ∈ Finset.Icc 1 M,
            |(if Squarefree b then (⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) else 0) -
              (if Squarefree b then Real.sqrt (x / (b : ℝ) ^ 3) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · have h1 : (⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) ≤ Real.sqrt (x / (b : ℝ) ^ 3) :=
              Nat.floor_le (Real.sqrt_nonneg _)
            have h2 : Real.sqrt (x / (b : ℝ) ^ 3) < (⌊Real.sqrt (x / (b : ℝ) ^ 3)⌋₊ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            rw [abs_le]
            constructor <;> linarith
          · simp
      _ = (M : ℝ) := by simp
      _ ≤ x ^ ((1 : ℝ) / 3) := hM_le
  have htail_split :
      A - ∑ b ∈ Finset.range (M + 1), sqfTerm b = ∑' k : ℕ, sqfTerm (k + (M + 1)) := by
    rw [A_eq_tsum_sqfTerm]
    have hsplit := summable_sqfTerm.sum_add_tsum_nat_add (M + 1)
    linarith
  have htail_nonneg : 0 ≤ A - ∑ b ∈ Finset.range (M + 1), sqfTerm b := by
    rw [htail_split]
    exact tsum_nonneg fun k => sqfTerm_nonneg _
  have htail_le :
      A - ∑ b ∈ Finset.range (M + 1), sqfTerm b ≤ 2 / Real.sqrt M := by
    rw [htail_split]
    have hsumm_shift1 : Summable (fun k : ℕ => sqfTerm (k + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr summable_sqfTerm
    have hsumm_shift2 : Summable (fun k : ℕ => 1 / ((M + 1 + k : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
      have h := (summable_nat_add_iff (M + 1)).mpr
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
      simpa [Nat.add_comm] using h
    calc ∑' k : ℕ, sqfTerm (k + (M + 1))
        ≤ ∑' k : ℕ, 1 / ((M + 1 + k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
          refine hsumm_shift1.tsum_le_tsum (fun k => ?_) hsumm_shift2
          simpa [Nat.add_comm] using sqfTerm_le (k + (M + 1))
      _ ≤ 2 / Real.sqrt M := tail_rpow_three_halves_le M hM1
  have htail_mul_le :
      x ^ ((1 : ℝ) / 2) * (A - ∑ b ∈ Finset.range (M + 1), sqfTerm b) ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    have hM_sqrt_ge : Real.sqrt (x ^ ((1 : ℝ) / 3) / 2) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt hM_ge_half
    have hsqrt_half_pos : 0 < Real.sqrt (x ^ ((1 : ℝ) / 3) / 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hdiv_le : 2 / Real.sqrt M ≤ 2 / Real.sqrt (x ^ ((1 : ℝ) / 3) / 2) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_half_pos hM_sqrt_ge
    have h2div_eq :
        x ^ ((1 : ℝ) / 2) * (2 / Real.sqrt (x ^ ((1 : ℝ) / 3) / 2)) =
          2 * Real.sqrt 2 * x ^ ((1 : ℝ) / 3) := by
      rw [Real.sqrt_div (by positivity), div_div_eq_mul_div,
        Real.sqrt_eq_rpow (x ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hx0]
      have h16 : (x ^ ((1 : ℝ) / 3 * (1 / 2))) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      have hmul : x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3 * (1 / 2)) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        norm_num
      rw [hmul]
      field_simp [h16]
    have h2sqrt2_le : 2 * Real.sqrt 2 ≤ 3 := by
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    calc x ^ ((1 : ℝ) / 2) * (A - ∑ b ∈ Finset.range (M + 1), sqfTerm b)
        ≤ x ^ ((1 : ℝ) / 2) * (2 / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left htail_le (Real.rpow_nonneg hx0 _)
      _ ≤ x ^ ((1 : ℝ) / 2) * (2 / Real.sqrt (x ^ ((1 : ℝ) / 3) / 2)) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hx0 _)
      _ = 2 * Real.sqrt 2 * x ^ ((1 : ℝ) / 3) := h2div_eq
      _ ≤ 3 * x ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right h2sqrt2_le (Real.rpow_nonneg hx0 _)
  have htail_abs :
      |x ^ ((1 : ℝ) / 2) * (A - ∑ b ∈ Finset.range (M + 1), sqfTerm b)| ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) htail_nonneg)]
    exact htail_mul_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  have hdecomp :
      (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) =
        ((Q x : ℝ) - x ^ ((1 : ℝ) / 2) * ∑ b ∈ Finset.range (M + 1), sqfTerm b) -
          x ^ ((1 : ℝ) / 2) * (A - ∑ b ∈ Finset.range (M + 1), sqfTerm b) := by
    ring
  rw [hdecomp]
  calc |((Q x : ℝ) - x ^ ((1 : ℝ) / 2) * ∑ b ∈ Finset.range (M + 1), sqfTerm b) -
          x ^ ((1 : ℝ) / 2) * (A - ∑ b ∈ Finset.range (M + 1), sqfTerm b)|
      ≤ |(Q x : ℝ) - x ^ ((1 : ℝ) / 2) * ∑ b ∈ Finset.range (M + 1), sqfTerm b| +
          |x ^ ((1 : ℝ) / 2) * (A - ∑ b ∈ Finset.range (M + 1), sqfTerm b)| := abs_sub _ _
    _ ≤ x ^ ((1 : ℝ) / 3) + 3 * x ^ ((1 : ℝ) / 3) := add_le_add hfloor_err htail_abs
    _ = 4 * x ^ ((1 : ℝ) / 3) := by ring

end OpenProofs.PowerfulNumbersDensity
