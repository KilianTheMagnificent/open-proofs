import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_5
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# `Bugeaud05.problem_10_5_moreover`

Upstream: `Bugeaud05.problem_10_5_moreover` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_5.lean` line 81.
Proof idea: Choose `Q ≥ 4` with `4 / Q < ε` and set `J := 10 * Q!`, defining the positive integer
sequence `t_{Jk + r} = (J + r) 2^k` (`0 ≤ r < J`), which lies in `K` since `ℚ ⊆ K` and is lacunary
with ratio at least `1 + 1 / (4 J)`. For any `ξ ∉ K`, `a ∈ [0, 1 - ε]`, and `N : ℕ`, set
`k₀ := N / J + 1` and apply Dirichlet's approximation theorem to `x := ξ * 2^{k₀}` with bound `4 Q`
to obtain a reduced fraction `p / q` (`1 ≤ q ≤ 4 Q`). If `q > Q`, a linear congruence mod `q` chooses
`r < q < J` placing `{(J + r) x}` inside `[a, a + ε]`. If `q ≤ Q`, then `q ∣ J`, and doubling the
nonzero error `e := x - p / q` to the minimal `2^m |e| ≥ 1 / (4 Q!)` yields a progression of step
`δ := q 2^m e` with `0 < |δ| ≤ ε / 2` spanning more than `1` across multiples `r = s q < J`, hitting
`[a, a + ε]` modulo `1`. Compactness of `[a, a + ε]` then produces the desired cluster point.
-/

open Filter
open Bugeaud05

namespace OpenProofs.Bugeaud05

private def tNat (J n : ℕ) : ℕ :=
  (J + n % J) * 2 ^ (n / J)

private lemma tNat_pos {J : ℕ} (hJ : 0 < J) (n : ℕ) : 0 < tNat J n := by
  unfold tNat
  exact Nat.mul_pos (by omega) (by positivity)

private lemma tNat_succ {J : ℕ} (hJ : 0 < J) (n : ℕ) :
    tNat J (n + 1) = (J + n % J + 1) * 2 ^ (n / J) := by
  unfold tNat
  have hmod : n % J < J := Nat.mod_lt n hJ
  have hdecomp : n = J * (n / J) + n % J := (Nat.div_add_mod n J).symm
  by_cases h : n % J + 1 < J
  · have hn1 : n + 1 = (n % J + 1) + J * (n / J) := by omega
    have hdiv : (n + 1) / J = n / J := by
      rw [hn1, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt h, zero_add]
    have hrem : (n + 1) % J = n % J + 1 := by
      rw [hn1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [hdiv, hrem, add_assoc]
  · have hEq : n % J + 1 = J := by omega
    have hn1 : n + 1 = J * (n / J + 1) := by
      calc
        n + 1 = J * (n / J) + (n % J + 1) := by omega
        _ = J * (n / J) + J := by rw [hEq]
        _ = J * (n / J + 1) := by ring
    have hdiv : (n + 1) / J = n / J + 1 := by
      rw [hn1, Nat.mul_div_right _ hJ]
    have hrem : (n + 1) % J = 0 := by
      rw [hn1, Nat.mul_mod_right]
    rw [hdiv, hrem, add_zero, pow_succ]
    have hsum : J + n % J + 1 = 2 * J := by omega
    rw [hsum]
    ring

private lemma tNat_lacunary {J : ℕ} (hJ : 0 < J) (n : ℕ) :
    (1 + 1 / (4 * (J : ℝ))) * (tNat J n : ℝ) < (tNat J (n + 1) : ℝ) := by
  rw [tNat_succ hJ n]
  unfold tNat
  push_cast
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (n / J) := by positivity
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hmod : ((n % J : ℕ) : ℝ) < (J : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hJ)
  have hstep : (1 + 1 / (4 * (J : ℝ))) * ((J : ℝ) + ((n % J : ℕ) : ℝ)) <
      (J : ℝ) + ((n % J : ℕ) : ℝ) + 1 := by
    have hdiv : ((J : ℝ) + ((n % J : ℕ) : ℝ)) / (4 * (J : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hmul : 1 / (4 * (J : ℝ)) * ((J : ℝ) + ((n % J : ℕ) : ℝ)) =
        ((J : ℝ) + ((n % J : ℕ) : ℝ)) / (4 * (J : ℝ)) := by ring
    linarith
  nlinarith

private lemma tNat_mul_add {J k r : ℕ} (hr : r < J) :
    tNat J (J * k + r) = (J + r) * 2 ^ k := by
  have hJ : 0 < J := by omega
  unfold tNat
  have hdiv : (J * k + r) / J = k := by
    rw [add_comm, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hr, zero_add]
  have hrem : (J * k + r) % J = r := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hdiv, hrem]

private lemma sq_le_factorial {Q : ℕ} (hQ : 4 ≤ Q) : Q * Q ≤ Q.factorial := by
  induction Q, hQ using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have hle : n + 1 ≤ n.factorial := by nlinarith
    exact Nat.mul_le_mul_left (n + 1) hle

private lemma coprime_linear_cong {p : ℤ} {q J : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) (m : ℤ) :
    ∃ r : ℕ, r < q ∧ ∃ z : ℤ, ((J + r : ℕ) : ℤ) * p = m + (q : ℤ) * z := by
  have hiscop : IsCoprime p (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcop
  obtain ⟨u, v, huv⟩ := hiscop
  set r0 : ℤ := (u * (m - (J : ℤ) * p)) % (q : ℤ)
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hr0_nonneg : 0 ≤ r0 := Int.emod_nonneg _ hqZ.ne'
  have hr0_lt : r0 < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  set r : ℕ := r0.toNat
  have hr_eq : (r : ℤ) = r0 := Int.toNat_of_nonneg hr0_nonneg
  have hr_lt : r < q := by omega
  set w : ℤ := (u * (m - (J : ℤ) * p)) / (q : ℤ)
  have hdiv : (q : ℤ) * w + r0 = u * (m - (J : ℤ) * p) := Int.mul_ediv_add_emod _ _
  refine ⟨r, hr_lt, -v * (m - (J : ℤ) * p) - w * p, ?_⟩
  push_cast
  rw [hr_eq]
  linear_combination (m - (J : ℤ) * p) * huv + p * hdiv

private lemma step_hits_interval {x₀ δ a ε : ℝ} {S : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a + ε ≤ 1) (hδ0 : 0 < |δ|) (hδ_hi : |δ| ≤ ε / 2)
    (hspan : 1 < ((S - 1 : ℕ) : ℝ) * |δ|) :
    ∃ s < S, Int.fract (x₀ + (s : ℝ) * δ) ∈ Set.Icc a (a + ε) := by
  have hS2 : 2 ≤ S := by
    by_contra hlt
    have hzero : S - 1 = 0 := by omega
    rw [hzero] at hspan
    simp at hspan
    linarith
  have hS_cast : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hS_bound : 1 + |δ| < (S : ℝ) * |δ| := by
    rw [hS_cast] at hspan
    linarith
  rcases lt_or_gt_of_ne (abs_pos.mp hδ0) with hδ_neg | hδ_pos
  · set δ' : ℝ := -δ
    have hδ'_pos : 0 < δ' := by linarith
    have habs : |δ| = δ' := abs_of_neg hδ_neg
    rw [habs] at hδ_hi hS_bound
    set z : ℤ := ⌊x₀ - (a + ε)⌋
    set d : ℝ := x₀ - ((z : ℝ) + a + ε)
    have hd0 : 0 ≤ d := by
      have hfl : (z : ℝ) ≤ x₀ - (a + ε) := Int.floor_le _
      dsimp [d]; linarith
    have hd1 : d < 1 := by
      have hfl : x₀ - (a + ε) < (z : ℝ) + 1 := Int.lt_floor_add_one _
      dsimp [d]; linarith
    set s : ℕ := ⌊d / δ'⌋₊ + 1
    have hs_cast : (s : ℝ) = (⌊d / δ'⌋₊ : ℝ) + 1 := by simp [s]
    have hs_lo : d < (s : ℝ) * δ' := by
      have hlt : d / δ' < (s : ℝ) := by
        rw [hs_cast]
        exact Nat.lt_floor_add_one (d / δ')
      exact (div_lt_iff₀ hδ'_pos).mp hlt
    have hs_hi : (s : ℝ) * δ' ≤ d + δ' := by
      have hle : (⌊d / δ'⌋₊ : ℝ) ≤ d / δ' := Nat.floor_le (div_nonneg hd0 hδ'_pos.le)
      have hmul : (⌊d / δ'⌋₊ : ℝ) * δ' ≤ d := (le_div_iff₀ hδ'_pos).mp hle
      rw [hs_cast]
      linarith
    have hs_lt : s < S := by
      have hreal : (s : ℝ) * δ' < (S : ℝ) * δ' := by linarith
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hreal hδ'_pos.le)
    set y : ℝ := a + ε - ((s : ℝ) * δ' - d)
    have hy_lo : a ≤ y := by dsimp [y]; linarith
    have hy_hi : y < a + ε := by dsimp [y]; linarith
    have heq : x₀ + (s : ℝ) * δ = (z : ℝ) + y := by dsimp [y, d, δ']; ring
    refine ⟨s, hs_lt, ?_⟩
    rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hy_lo, hy_hi.le⟩
  · have habs : |δ| = δ := abs_of_pos hδ_pos
    rw [habs] at hδ_hi hS_bound
    set z : ℤ := ⌈x₀ - a⌉
    set d : ℝ := (z : ℝ) + a - x₀
    have hd0 : 0 ≤ d := by
      have hcl : x₀ - a ≤ (z : ℝ) := Int.le_ceil _
      dsimp [d]; linarith
    have hd1 : d < 1 := by
      have hcl : (z : ℝ) < x₀ - a + 1 := Int.ceil_lt_add_one _
      dsimp [d]; linarith
    set s : ℕ := ⌊d / δ⌋₊ + 1
    have hs_cast : (s : ℝ) = (⌊d / δ⌋₊ : ℝ) + 1 := by simp [s]
    have hs_lo : d < (s : ℝ) * δ := by
      have hlt : d / δ < (s : ℝ) := by
        rw [hs_cast]
        exact Nat.lt_floor_add_one (d / δ)
      exact (div_lt_iff₀ hδ_pos).mp hlt
    have hs_hi : (s : ℝ) * δ ≤ d + δ := by
      have hle : (⌊d / δ⌋₊ : ℝ) ≤ d / δ := Nat.floor_le (div_nonneg hd0 hδ_pos.le)
      have hmul : (⌊d / δ⌋₊ : ℝ) * δ ≤ d := (le_div_iff₀ hδ_pos).mp hle
      rw [hs_cast]
      linarith
    have hs_lt : s < S := by
      have hreal : (s : ℝ) * δ < (S : ℝ) * δ := by linarith
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hreal hδ_pos.le)
    set y : ℝ := a + ((s : ℝ) * δ - d)
    have hy_lo : a ≤ y := by dsimp [y]; linarith
    have hy_hi : y < a + ε := by dsimp [y]; linarith
    have heq : x₀ + (s : ℝ) * δ = (z : ℝ) + y := by dsimp [y, d]; ring
    refine ⟨s, hs_lt, ?_⟩
    rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hy_lo, hy_hi.le⟩

private lemma exists_hit_ge {K : IntermediateField ℚ ℝ} {ε : ℝ} (hε : 0 < ε)
    {Q : ℕ} (hQ4 : 4 ≤ Q) (hQε : (4 : ℝ) / (Q : ℝ) < ε)
    {ξ : ℝ} (hξK : ξ ∉ K) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 - ε)) (N : ℕ) :
    ∃ n ≥ N, Int.fract (ξ * (tNat (10 * Q.factorial) n : ℝ)) ∈ Set.Icc a (a + ε) := by
  classical
  set J : ℕ := 10 * Q.factorial
  have hQsq : Q * Q ≤ Q.factorial := sq_le_factorial hQ4
  have hQ_le_fac : Q ≤ Q.factorial := by nlinarith
  have hQfac_pos : 0 < Q.factorial := Nat.factorial_pos Q
  have hJ_pos : 0 < J := by omega
  have h4Q_lt_J : 4 * Q < J := by omega
  set k₀ : ℕ := N / J + 1
  have hJk₀_ge : N ≤ J * k₀ := by
    have hmod : N % J < J := Nat.mod_lt N hJ_pos
    have hdiv : J * (N / J) + N % J = N := Nat.div_add_mod N J
    have : J * k₀ = J * (N / J) + J := by dsimp [k₀]; ring
    omega
  set x : ℝ := ξ * (2 : ℝ) ^ k₀
  obtain ⟨r_rat, happrox, hden_le⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le x (by omega : 0 < 4 * Q)
  set q : ℕ := r_rat.den
  set p : ℤ := r_rat.num
  set e : ℝ := x - (r_rat : ℝ)
  have hq_pos : 0 < q := r_rat.pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcop : Nat.Coprime p.natAbs q := r_rat.reduced
  have hrat_eq : (r_rat : ℝ) = (p : ℝ) / (q : ℝ) := Rat.cast_def r_rat
  have he_ne : e ≠ 0 := by
    intro he0
    have hx_eq : ξ * (2 : ℝ) ^ k₀ = (r_rat : ℝ) := sub_eq_zero.mp he0
    have hpow_ne : ((2 : ℝ) ^ k₀) ≠ 0 := by positivity
    have hξ_eq : ξ = algebraMap ℚ ℝ (r_rat / (2 : ℚ) ^ k₀) := by
      rw [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact (eq_div_iff hpow_ne).mpr hx_eq
    exact hξK (hξ_eq ▸ K.algebraMap_mem (r_rat / (2 : ℚ) ^ k₀))
  have hqe_le : (q : ℝ) * |e| ≤ 1 / (4 * (Q : ℝ)) := by
    have hden_pos : (0 : ℝ) < ((4 * Q : ℕ) : ℝ) + 1 := by positivity
    have h1 : (q : ℝ) * |e| ≤ 1 / (((4 * Q : ℕ) : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left happrox hq_posR.le
      calc
        (q : ℝ) * |e| ≤ (q : ℝ) * (1 / ((((4 * Q : ℕ) : ℝ) + 1) * (q : ℝ))) := hmul
        _ = 1 / (((4 * Q : ℕ) : ℝ) + 1) := by field_simp [hq_posR.ne']
    have h2 : 1 / (((4 * Q : ℕ) : ℝ) + 1) ≤ 1 / (4 * (Q : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    exact h1.trans h2
  have hinvQ : 1 / (Q : ℝ) < ε / 4 := by
    have : 4 * (1 / (Q : ℝ)) = (4 : ℝ) / (Q : ℝ) := by ring
    linarith
  by_cases hqQ : Q < q
  · set target : ℝ := a + ε / 2 - (J : ℝ) * e
    set m : ℤ := ⌊target * (q : ℝ)⌋
    obtain ⟨r, hr_lt_q, z, hz⟩ := coprime_linear_cong (J := J) hq_pos hcop m
    have hr_lt_J : r < J := by omega
    set n : ℕ := J * k₀ + r
    have hn_ge : N ≤ n := by omega
    have ht : tNat J n = (J + r) * 2 ^ k₀ := tNat_mul_add hr_lt_J
    set y : ℝ := (a + ε / 2) - (target - (m : ℝ) / (q : ℝ)) + (r : ℝ) * e
    have hzR : ((J : ℝ) + (r : ℝ)) * ((p : ℝ) / (q : ℝ)) = (m : ℝ) / (q : ℝ) + (z : ℝ) := by
      have hzR0 : ((J : ℝ) + (r : ℝ)) * (p : ℝ) = (m : ℝ) + (q : ℝ) * (z : ℝ) := by
        exact_mod_cast hz
      field_simp [hq_posR.ne']
      linarith
    have hval : ξ * (tNat J n : ℝ) = (z : ℝ) + y := by
      rw [ht]
      push_cast
      have h1 : ξ * (((J : ℝ) + (r : ℝ)) * (2 : ℝ) ^ k₀) = ((J : ℝ) + (r : ℝ)) * x := by
        dsimp [x]; ring
      rw [h1]
      have hx_split : x = (p : ℝ) / (q : ℝ) + e := by
        dsimp [e]; rw [hrat_eq]; ring
      rw [hx_split, mul_add, hzR]
      dsimp [y, target]
      ring
    have hm_lo : 0 ≤ target - (m : ℝ) / (q : ℝ) := by
      have hfl : (m : ℝ) ≤ target * (q : ℝ) := Int.floor_le _
      have hdiv : (m : ℝ) / (q : ℝ) ≤ target := (div_le_iff₀ hq_posR).mpr hfl
      linarith
    have hm_hi : target - (m : ℝ) / (q : ℝ) < 1 / (q : ℝ) := by
      have hfl : target * (q : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiv : target < ((m : ℝ) + 1) / (q : ℝ) := (lt_div_iff₀ hq_posR).mpr hfl
      have hsplit : ((m : ℝ) + 1) / (q : ℝ) = (m : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by ring
      linarith
    have hinvq : 1 / (q : ℝ) < 1 / (Q : ℝ) :=
      one_div_lt_one_div_of_lt hQ_posR (Nat.cast_lt.mpr hqQ)
    have hre_abs : |(r : ℝ) * e| ≤ 1 / (4 * (Q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
      have hr_le : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr_lt_q.le
      exact (mul_le_mul_of_nonneg_right hr_le (abs_nonneg e)).trans hqe_le
    have hre_bounds := abs_le.mp hre_abs
    have h14Q : 1 / (4 * (Q : ℝ)) < ε / 16 := by
      have : 1 / (4 * (Q : ℝ)) = (1 / (Q : ℝ)) / 4 := by ring
      linarith
    have hy_lo : a ≤ y := by dsimp [y]; linarith [hre_bounds.1]
    have hy_hi : y < a + ε := by dsimp [y]; linarith [hre_bounds.2]
    have hy0 : 0 ≤ y := by linarith [ha.1]
    have hy1 : y < 1 := by linarith [ha.2]
    refine ⟨n, hn_ge, ?_⟩
    rw [hval, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
    exact ⟨hy_lo, hy_hi.le⟩
  · have hq_le_Q : q ≤ Q := by omega
    have hq_dvd_fac : q ∣ Q.factorial := Nat.dvd_factorial hq_pos hq_le_Q
    have hq_dvd_J : q ∣ J := dvd_mul_of_dvd_right hq_dvd_fac 10
    have he_pos : 0 < |e| := abs_pos.mpr he_ne
    have hQfac_posR : (0 : ℝ) < (Q.factorial : ℝ) := Nat.cast_pos.mpr hQfac_pos
    have hm_ex : ∃ m : ℕ, 1 / (4 * (Q.factorial : ℝ)) ≤ (2 : ℝ) ^ m * |e| := by
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * (Q.factorial : ℝ) * |e|))
      refine ⟨m, ?_⟩
      have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      have hlt : 1 / (4 * (Q.factorial : ℝ) * |e|) < (2 : ℝ) ^ m := hm.trans hpow
      have hmul : 1 / (4 * (Q.factorial : ℝ)) < (2 : ℝ) ^ m * |e| := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (Q.factorial : ℝ) * |e|)).mp hlt
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (Q.factorial : ℝ))]
        linarith
      exact hmul.le
    set m : ℕ := Nat.find hm_ex
    have hm_spec : 1 / (4 * (Q.factorial : ℝ)) ≤ (2 : ℝ) ^ m * |e| := Nat.find_spec hm_ex
    set e' : ℝ := (2 : ℝ) ^ m * e
    set δ : ℝ := (q : ℝ) * e'
    have hδ_abs : |δ| = (q : ℝ) * ((2 : ℝ) ^ m * |e|) := by
      dsimp [δ, e']
      rw [abs_mul, abs_mul, abs_of_pos hq_posR, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hδ_pos : 0 < |δ| := by
      rw [hδ_abs]
      positivity
    have hδ_hi : |δ| ≤ ε / 2 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hδ_abs, hm0, pow_zero, one_mul]
        have h14Q : 1 / (4 * (Q : ℝ)) < ε / 16 := by
          have : 1 / (4 * (Q : ℝ)) = (1 / (Q : ℝ)) / 4 := by ring
          linarith
        linarith
      · have hmin : ¬ (1 / (4 * (Q.factorial : ℝ)) ≤ (2 : ℝ) ^ (m - 1) * |e|) :=
          Nat.find_min hm_ex (by omega : m - 1 < m)
        push Not at hmin
        have hpow_eq : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          conv_lhs => rw [show m = m - 1 + 1 by omega]
          rw [pow_succ, mul_comm]
        have h2me : (2 : ℝ) ^ m * |e| < 1 / (2 * (Q.factorial : ℝ)) := by
          rw [hpow_eq]
          have : 2 * (1 / (4 * (Q.factorial : ℝ))) = 1 / (2 * (Q.factorial : ℝ)) := by ring
          nlinarith
        have hq_le_QR : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hq_le_Q
        have hQsqR : (Q : ℝ) * (Q : ℝ) ≤ (Q.factorial : ℝ) := by exact_mod_cast hQsq
        have hQ_div : (Q : ℝ) * (1 / (2 * (Q.factorial : ℝ))) ≤ 1 / (2 * (Q : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hstep1 : |δ| ≤ (Q : ℝ) * (1 / (2 * (Q.factorial : ℝ))) := by
          rw [hδ_abs]
          exact (mul_le_mul_of_nonneg_left h2me.le hq_posR.le).trans
            (mul_le_mul_of_nonneg_right hq_le_QR (by positivity))
        have h12Q : 1 / (2 * (Q : ℝ)) < ε / 8 := by
          have : 1 / (2 * (Q : ℝ)) = (1 / (Q : ℝ)) / 2 := by ring
          linarith
        linarith
    set S : ℕ := J / q
    have hSq : S * q = J := Nat.div_mul_cancel hq_dvd_J
    have hS_pos : 1 ≤ S := Nat.div_pos (by omega) hq_pos
    have hspan : 1 < ((S - 1 : ℕ) : ℝ) * |δ| := by
      have hSqR : (S : ℝ) * (q : ℝ) = (J : ℝ) := by exact_mod_cast hSq
      have hS_sub : ((S - 1 : ℕ) : ℝ) * (q : ℝ) = (J : ℝ) - (q : ℝ) := by
        rw [Nat.cast_sub hS_pos]
        simp
        linarith
      have hJq : 9 * (Q.factorial : ℝ) ≤ (J : ℝ) - (q : ℝ) := by
        have hJ_cast : (J : ℝ) = 10 * (Q.factorial : ℝ) := by simp [J]
        have hq_le_facR : (q : ℝ) ≤ (Q.factorial : ℝ) := Nat.cast_le.mpr (hq_le_Q.trans hQ_le_fac)
        linarith
      have h1 : ((S - 1 : ℕ) : ℝ) * |δ| = ((J : ℝ) - (q : ℝ)) * ((2 : ℝ) ^ m * |e|) := by
        rw [hδ_abs, ← mul_assoc, hS_sub]
      rw [h1]
      have h2 : 9 * (Q.factorial : ℝ) * (1 / (4 * (Q.factorial : ℝ))) ≤
          ((J : ℝ) - (q : ℝ)) * ((2 : ℝ) ^ m * |e|) := by
        exact mul_le_mul hJq hm_spec (by positivity) (by linarith)
      have h3 : 9 * (Q.factorial : ℝ) * (1 / (4 * (Q.factorial : ℝ))) = 9 / 4 := by
        field_simp [hQfac_posR.ne']
      linarith
    obtain ⟨s, hs_lt, hs_hit⟩ :=
      step_hits_interval (x₀ := (J : ℝ) * e') ha.1 (by linarith [ha.2]) hδ_pos hδ_hi hspan
    set r : ℕ := s * q
    set k : ℕ := k₀ + m
    set n : ℕ := J * k + r
    have hr_lt_J : r < J := by
      calc
        r = s * q := rfl
        _ < S * q := Nat.mul_lt_mul_of_pos_right hs_lt hq_pos
        _ = J := hSq
    have hn_ge : N ≤ n := by
      have : J * k₀ ≤ J * k := Nat.mul_le_mul_left J (Nat.le_add_right k₀ m)
      omega
    have ht : tNat J n = (J + r) * 2 ^ (k₀ + m) := tNat_mul_add hr_lt_J
    set z : ℤ := ((S + s : ℕ) : ℤ) * (2 : ℤ) ^ m * p
    have hval : ξ * (tNat J n : ℝ) = (z : ℝ) + ((J : ℝ) * e' + (s : ℝ) * δ) := by
      rw [ht]
      have hSqR : (J : ℝ) = (S : ℝ) * (q : ℝ) := by exact_mod_cast hSq.symm
      have hpow_split : (2 : ℝ) ^ (k₀ + m) = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ m := pow_add 2 k₀ m
      have hx_split : x = (p : ℝ) / (q : ℝ) + e := by
        dsimp [e]; rw [hrat_eq]; ring
      have h1 : ξ * ((tNat J n : ℕ) : ℝ) = ((J : ℝ) + (r : ℝ)) * ((2 : ℝ) ^ m * x) := by
        rw [ht]
        push_cast
        rw [hpow_split]
        dsimp [x]
        ring
      rw [← ht] at *
      rw [h1, hx_split]
      have hrat_term :
          ((J : ℝ) + (r : ℝ)) * ((2 : ℝ) ^ m * ((p : ℝ) / (q : ℝ))) = (z : ℝ) := by
        dsimp [z, r]
        push_cast
        rw [hSqR]
        field_simp [hq_posR.ne']
      have herr_term :
          ((J : ℝ) + (r : ℝ)) * ((2 : ℝ) ^ m * e) = (J : ℝ) * e' + (s : ℝ) * δ := by
        dsimp [e', δ, r]
        push_cast
        ring
      linarith [show ((J : ℝ) + (r : ℝ)) * ((2 : ℝ) ^ m * ((p : ℝ) / (q : ℝ) + e)) =
          ((J : ℝ) + (r : ℝ)) * ((2 : ℝ) ^ m * ((p : ℝ) / (q : ℝ))) +
          ((J : ℝ) + (r : ℝ)) * ((2 : ℝ) ^ m * e) by ring]
    refine ⟨n, hn_ge, ?_⟩
    rw [hval, Int.fract_intCast_add]
    exact hs_hit

theorem problem_10_5_moreover (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ → K, (∀ n, 0 < (t n : ℝ)) ∧
      IsLacunaryReal (fun k => (t k : ℝ)) ∧
      ∀ ξ : ℝ, ξ ∉ K → ∀ a, a ∈ Set.Icc (0 : ℝ) (1 - ε) →
        ∃ y ∈ Set.Icc a (a + ε),
          MapClusterPt y atTop (fun n => Int.fract (ξ * (t n : ℝ))) := by
  set Q : ℕ := max 4 (⌈4 / ε⌉₊ + 1)
  have hQ4 : 4 ≤ Q := le_max_left _ _
  have hQε : (4 : ℝ) / (Q : ℝ) < ε := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hceil : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil (4 / ε)
    have hle : (⌈4 / ε⌉₊ + 1 : ℕ) ≤ Q := le_max_right _ _
    have hleR : (⌈4 / ε⌉₊ : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hle
    have hlt : 4 / ε < (Q : ℝ) := by linarith
    have h4 : 4 < (Q : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    exact (div_lt_iff₀ hQ_pos).mpr (by linarith)
  set J : ℕ := 10 * Q.factorial
  have hJ_pos : 0 < J := Nat.mul_pos (by omega) (Nat.factorial_pos Q)
  refine ⟨fun n => (tNat J n : K), ?_, ?_, ?_⟩
  · intro n
    have hcast : ((tNat J n : K) : ℝ) = (tNat J n : ℝ) := by simp
    rw [hcast]
    exact Nat.cast_pos.mpr (tNat_pos hJ_pos n)
  · change ∃ c > (1 : ℝ), ∀ᶠ k in atTop,
      c * ((tNat J k : K) : ℝ) < ((tNat J (k + 1) : K) : ℝ)
    refine ⟨1 + 1 / (4 * (J : ℝ)),
      lt_add_of_pos_right 1 (by positivity),
      Filter.Eventually.of_forall fun k => ?_⟩
    have hcast1 : ((tNat J k : K) : ℝ) = (tNat J k : ℝ) := by simp
    have hcast2 : ((tNat J (k + 1) : K) : ℝ) = (tNat J (k + 1) : ℝ) := by simp
    rw [hcast1, hcast2]
    exact tNat_lacunary hJ_pos k
  · intro ξ hξK a ha
    have hfreq : ∃ᶠ n in atTop,
        Int.fract (ξ * ((tNat J n : K) : ℝ)) ∈ Set.Icc a (a + ε) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hmem⟩ := exists_hit_ge hε hQ4 hQε hξK ha N
      refine ⟨n, hn, ?_⟩
      have hcast : ((tNat J n : K) : ℝ) = (tNat J n : ℝ) := by simp
      rw [hcast]
      exact hmem
    exact isCompact_Icc.exists_clusterPt_of_frequently (Filter.frequently_map.mpr hfreq)

end OpenProofs.Bugeaud05
