import OpenProofs.Lib.PiExponentImported.Bundle00

/-!
Port of the PiExponent library from openai/math, Apache-2.0.
Source commit: 4eaee87548250b2682affda7d05d947c05554bae.
Modified for the pinned Mathlib API, namespace isolation, and source consolidation.
Each original source retains its section; private names are made distinct.
License: docs/licenses/openai-math-Apache-2.0.txt.
-/

set_option autoImplicit false
namespace OpenProofs.Lib.PiExponentImported

-- Source: OAI.NumberTheory.PiExponent.Approximation.WeightSeparationConstant
section Source010_000


namespace OAI

namespace PiExponentApprox

theorem multiplicity_constant_le_coarse (m k : ℕ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkm : k ≤ m) :
    2 * (k.factorial : ℝ) * (((m : ℝ) + 2) / sigma) ^ k ≤
      2 * (m.factorial : ℝ) * (1 + ((m : ℝ) + 2) / sigma) ^ m := by
  have hbase : 0 ≤ ((m : ℝ) + 2) / sigma := by positivity
  have hfac : (k.factorial : ℝ) ≤ (m.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hkm)
  have hpow : (((m : ℝ) + 2) / sigma) ^ k ≤
      (1 + ((m : ℝ) + 2) / sigma) ^ m := by
    calc
      _ ≤ (1 + ((m : ℝ) + 2) / sigma) ^ k :=
        pow_le_pow_left₀ hbase (le_add_of_nonneg_left zero_le_one) k
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hbase) hkm
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hfac (by norm_num)) hpow
    (pow_nonneg hbase _) (by positivity)

theorem dimension_power_le_enlarged (m k : ℕ) (hkm : k ≤ m) :
    (k : ℝ) ^ k ≤ ((m : ℝ) + 2) ^ (m + 2) := by
  have hkle : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
  calc
    (k : ℝ) ^ k ≤ ((m : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) k
    _ ≤ _ := pow_le_pow_right₀ (by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
      (hkm.trans (Nat.le_add_right m 2))

theorem rectangular_multiplicity_constant_le_enlarged (m k : ℕ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkm : k ≤ m) :
    (k : ℝ) ^ k * (((m : ℝ) + 2) / sigma) ^ k ≤
      2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
  have hbase : 0 ≤ ((m : ℝ) + 2) / sigma := by positivity
  have hfactor : (k : ℝ) ^ k ≤ 2 * ((m : ℝ) + 2) ^ (m + 2) :=
    (dimension_power_le_enlarged m k hkm).trans (by
      have h : 0 ≤ ((m : ℝ) + 2) ^ (m + 2) := by positivity
      linarith)
  have hpow : (((m : ℝ) + 2) / sigma) ^ k ≤
      (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
    calc
      _ ≤ (1 + ((m : ℝ) + 2) / sigma) ^ k :=
        pow_le_pow_left₀ hbase (le_add_of_nonneg_left zero_le_one) k
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hbase)
        (hkm.trans (Nat.le_add_right m 2))
  exact mul_le_mul hfactor hpow (pow_nonneg hbase _) (by positivity)

theorem multiplicity_constant_le_enlarged (m k : ℕ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkm : k ≤ m) :
    2 * (k.factorial : ℝ) * (((m : ℝ) + 2) / sigma) ^ k ≤
      2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
  have hbase : 0 ≤ ((m : ℝ) + 2) / sigma := by positivity
  have hfac : (k.factorial : ℝ) ≤ ((m : ℝ) + 2) ^ (m + 2) :=
    (by exact_mod_cast Nat.factorial_le_pow k : (k.factorial : ℝ) ≤ (k : ℝ) ^ k).trans
      (dimension_power_le_enlarged m k hkm)
  have hpow : (((m : ℝ) + 2) / sigma) ^ k ≤
      (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
    calc
      _ ≤ (1 + ((m : ℝ) + 2) / sigma) ^ k :=
        pow_le_pow_left₀ hbase (le_add_of_nonneg_left zero_le_one) k
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hbase)
        (hkm.trans (Nat.le_add_right m 2))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num)) hpow
    (pow_nonneg hbase _) (by positivity)

end PiExponentApprox

end OAI

end Source010_000

-- Source: OAI.NumberTheory.PiExponent.Analysis.DimensionLimits
section Source010_001


namespace OAI

open Filter Topology

namespace PiExponent

 theorem tendsto_nat_add_one_div_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  simpa -congrConsts only [pow_one, pow_zero, ← add_div, zero_add] using h₁.add h₀

 theorem tendsto_pow_div_nat_add_one {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => r ^ n / ((n : ℝ) + 1)) atTop atTop := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) + 1) / r ^ n :=
    Filter.Eventually.of_forall fun n =>
      div_pos (by positivity) (pow_pos (zero_lt_one.trans hr) n)
  have hwithin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n)
      atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nat_add_one_div_pow hr, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n : ℕ => (((n : ℝ) + 1) / r ^ n)⁻¹) atTop atTop at hinv
  simpa -congrConsts only [inv_div] using hinv

end PiExponent

end OAI

end Source010_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.Dimension
section Source010_002


namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace PiExponent

def dimensionK (C : ℝ) (m : ℕ) : ℕ := ⌊C ^ m⌋₊

def dimensionW (B : ℝ) (m : ℕ) : ℝ := (B ^ m)⁻¹

def dimensionV (theta B C : ℝ) (m : ℕ) : ℝ :=
  2 * (dimensionK C m : ℝ) * theta ^ m * dimensionW B m

theorem dimensionK_le (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    (dimensionK C m : ℝ) ≤ C ^ m :=
  Nat.floor_le (pow_nonneg hC m)

theorem dimensionK_one_le (C : ℝ) (hC : 1 ≤ C) (m : ℕ) :
    1 ≤ dimensionK C m := by
  exact (Nat.one_le_floor_iff _).2 (one_le_pow₀ hC)

theorem dimensionW_pos (B : ℝ) (hB : 0 < B) (m : ℕ) :
    0 < dimensionW B m := by
  exact inv_pos.mpr (pow_pos hB m)

theorem dimensionV_pos (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    0 < dimensionV theta B C m := by
  have hK : 0 < (dimensionK C m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m))
  exact mul_pos (mul_pos (mul_pos (by norm_num) hK) (pow_pos htheta m))
    (dimensionW_pos B hB m)

theorem dimension_volume (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    (dimensionK C m : ℝ) * (dimensionW B m / dimensionV theta B C m) *
      theta ^ m = 1 / 2 := by
  have hK : (dimensionK C m : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hw : dimensionW B m ≠ 0 := ne_of_gt (dimensionW_pos B hB m)
  unfold dimensionV
  field_simp

theorem dimensionK_div_W_le (B C : ℝ) (hB : 0 < B) (hC : 0 ≤ C) (m : ℕ) :
    (dimensionK C m : ℝ) / dimensionW B m ≤ (C * B) ^ m := by
  rw [dimensionW, div_inv_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos hB m).le

theorem dimensionV_geometric_lower (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (C * theta / B) ^ m ≤ dimensionV theta B C m := by
  have hfloor : C ^ m < (dimensionK C m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : C ^ m ≤ 2 * (dimensionK C m : ℝ) := by linarith
  rw [div_pow, mul_pow, div_eq_mul_inv]
  unfold dimensionV dimensionW
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (pow_pos htheta m).le)
    (inv_pos.mpr (pow_pos hB m)).le

theorem dimension_volume_lt_one (theta C : ℝ) (htheta : 0 < theta)
    (hC : 0 ≤ C) (hsmall : C * theta < 1) (m : ℕ) (hm : 1 ≤ m) :
    (dimensionK C m : ℝ) * theta ^ m < 1 := by
  calc
    (dimensionK C m : ℝ) * theta ^ m ≤ C ^ m * theta ^ m :=
      mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos htheta m).le
    _ = (C * theta) ^ m := (mul_pow _ _ _).symm
    _ < 1 := pow_lt_one₀ (mul_nonneg hC htheta.le) hsmall (by omega)

theorem dimension_error_le (theta B C a b : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (a * (m : ℝ) + b) / dimensionV theta B C m +
        100 * (dimensionK C m : ℝ) / dimensionW B m ≤
      (a * (m : ℝ) + b) / (C * theta / B) ^ m + 100 * (C * B) ^ m := by
  have hr : 0 < (C * theta / B) ^ m := by
    have hCp : 0 < C := by
      by_contra hn
      have hz : C = 0 := le_antisymm (le_of_not_gt hn) hC
      subst C
      rcases m with _ | m <;> norm_num at hlarge
    positivity
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) hr
      (dimensionV_geometric_lower theta B C htheta hB m hlarge)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dimensionK_div_W_le B C hB hC m) (by norm_num)

theorem dimension_collision_identity (theta A B C eta : ℝ)
    (htheta : 0 < theta) (hA : 0 < A) (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    eta ^ 2 * (dimensionK C m : ℝ) * theta ^ m /
        (((m : ℝ) + 1) * dimensionV theta B C m * A ^ m) =
      eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have hK : (dimensionK C m : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hA' : A ^ m ≠ 0 := ne_of_gt (pow_pos hA m)
  have hB' : B ^ m ≠ 0 := ne_of_gt (pow_pos hB m)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold dimensionV dimensionW
  rw [div_pow]
  field_simp

theorem tendsto_dimension_error_majorant (theta B C a b : ℝ)
    (hB : 0 < B) (hC : 0 < C) (hsmall : C * B < 1)
    (hlarge : 1 < C * theta / B) :
    Tendsto (fun m : ℕ => (a * (m : ℝ) + b) / (C * theta / B) ^ m +
      100 * (C * B) ^ m) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hlarge
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hlarge
  have hlin : Tendsto (fun m : ℕ => (a * (m : ℝ) + b) /
      (C * theta / B) ^ m) atTop (𝓝 0) := by
    convert (h₁.const_mul a).add (h₀.const_mul b) using 1
    · ext m
      simp -congrConsts only [pow_one, pow_zero]
      ring
    · simp -congrConsts
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos hC hB).le hsmall
  simpa -congrConsts only [mul_zero, add_zero] using hlin.add (hgeom.const_mul 100)

theorem tendsto_dimension_collision (A B eta : ℝ)
    (hratio : 1 < B / A) (heta : 0 < eta) :
    Tendsto (fun m : ℕ => eta ^ 2 * (B / A) ^ m /
      (2 * ((m : ℝ) + 1))) atTop atTop := by
  have h := (tendsto_pow_div_nat_add_one hratio).const_mul_atTop
    (show 0 < eta ^ 2 / 2 by positivity)
  convert h using 1
  ext m
  rw [mul_div_mul_comm]

theorem exists_dimension_margin (theta A B C eta a b epsilon target : ℝ)
    (htheta : 0 < theta) (hB : 0 < B) (hC : 1 < C)
    (hsmall : C * B < 1) (hlarge : 1 < C * theta / B)
    (hratio : 1 < B / A) (heta : 0 < eta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, 1 ≤ m ∧
      (a * (m : ℝ) + b) / dimensionV theta B C m +
        100 * (dimensionK C m : ℝ) / dimensionW B m < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have herrors := (tendsto_dimension_error_majorant theta B C a b hB
    (zero_lt_one.trans hC) hsmall hlarge).eventually (gt_mem_nhds hepsilon)
  have hcollision := (tendsto_dimension_collision A B eta hratio heta).eventually
    (eventually_gt_atTop target)
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hgood : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      (a * (m : ℝ) + b) / dimensionV theta B C m +
        100 * (dimensionK C m : ℝ) / dimensionW B m < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
    filter_upwards [herrors, hcollision, hfloor, eventually_ge_atTop 1]
      with m herror hcollision hfloor hm
    exact ⟨hm, (dimension_error_le theta B C a b htheta hB
      (zero_lt_one.trans hC).le ha hb m hfloor).trans_lt herror, hcollision⟩
  exact hgood.exists

end PiExponent

end

end OAI

end Source010_002

-- Source: OAI.NumberTheory.PiExponent.Approximation.AdmissibleParameters
section Source010_003


namespace OAI

namespace PiExponent

noncomputable def interpolationSeparationConstant (m : ℕ) (sigma : ℚ) : ℝ :=
  2 * ((m : ℝ) + 2) ^ (m + 2) *
    (1 + ((m : ℝ) + 2) / (sigma : ℝ)) ^ (m + 2)

theorem interpolationSeparationConstant_pos (m : ℕ) (sigma : ℚ)
    (hsigma : 0 < (sigma : ℝ)) : 0 < interpolationSeparationConstant m sigma := by
  unfold interpolationSeparationConstant
  positivity

noncomputable def weightErrorCoefficient (nu theta : ℝ) (K : ℕ) : ℝ :=
  theta + Real.log 4 + Real.log (2 * (K : ℝ)) + nu + Real.log (200 * (K : ℝ))

theorem weightErrorCoefficient_nonneg (nu theta : ℝ) (K : ℕ)
    (hnu : 0 < nu) (htheta : 0 < theta) (hK : 1 ≤ K) :
    0 ≤ weightErrorCoefficient nu theta K := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2K : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith)
  have h200K : 0 ≤ Real.log (200 * (K : ℝ)) := Real.log_nonneg (by linarith)
  unfold weightErrorCoefficient
  linarith

theorem exists_initial_scale (nu theta epsilon : ℝ) (_htheta : 0 < theta)
    (hepsilon : 0 < epsilon) :
    ∃ F0 : ℝ, 0 < F0 ∧ 2 / theta < F0 ∧ nu / F0 < epsilon / 3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (2 / theta) (3 * nu / epsilon)))
  have hF : 1 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hthetaF : 2 / theta < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hnuF : 3 * nu / epsilon < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  refine ⟨N, by linarith, hthetaF, ?_⟩
  apply (div_lt_iff₀ (show (0 : ℝ) < N by linarith)).2
  have := (div_lt_iff₀ hepsilon).mp hnuF
  nlinarith

structure AdmissibleParameters (nu Lambda c : ℝ) where
  base : Parameters nu
  epsilon : ℝ
  F0 : ℝ
  m : ℕ
  K : ℕ
  w0 : ℚ
  v0 : ℚ
  sigma : ℚ
  p : ℕ → ℤ
  q : ℕ → ℕ
  x : ℕ → ℝ
  wstar : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_lt_gap : epsilon <
    nu * ((base.A : ℝ) * (1 - base.eta) - base.theta) - (1 - base.theta)
  epsilon_le_half : epsilon ≤ 1 / 2
  F0_pos : 0 < F0
  F0_large : 2 / (base.theta : ℝ) < F0
  initial_margin : nu / F0 < epsilon / 3
  m_pos : 1 ≤ m
  K_eq : K = dimensionK (base.C : ℝ) m
  K_pos : 1 ≤ K
  w0_eq : (w0 : ℝ) = dimensionW (base.B : ℝ) m
  v0_eq : (v0 : ℝ) = dimensionV (base.theta : ℝ) base.B base.C m
  w0_pos : 0 < (w0 : ℝ)
  v0_pos : 0 < (v0 : ℝ)
  volume_eq : (K : ℝ) * ((w0 : ℝ) / v0) * (base.theta : ℝ) ^ m = 1 / 2
  volume_lt_one : (K : ℝ) * (base.theta : ℝ) ^ m < 1
  dimension_margin :
    (Lambda * F0 * (m : ℝ) + 2 * Real.log 2) / (v0 : ℝ) +
      100 * (K : ℝ) / (w0 : ℝ) < epsilon / 3
  collision_margin : 2 < c *
    (base.eta ^ 2 * (K : ℝ) * (base.theta : ℝ) ^ m /
      (((m : ℝ) + 1) * (v0 : ℝ) * (base.A : ℝ) ^ m))
  sigma_pos : 0 < (sigma : ℝ)
  sigma_volume : (1 + 3 * (sigma : ℝ)) ^ (m + 1) *
    ((K : ℝ) * ((w0 : ℝ) / v0) * (base.theta : ℝ) ^ m) < 1
  sigma_centers : (1 + 3 * (sigma : ℝ)) ^ m *
    ((K : ℝ) * (base.theta : ℝ) ^ m) < 1
  sigma_theta : (1 + (sigma : ℝ)) * (base.theta : ℝ) < 1
  x_zero : x 0 = 1
  x_log : ∀ n, x (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ)
  approximations : ∀ n, 2 ≤ q n ∧ p n ≠ 0 ∧
    |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-nu)
  x_one_le : ∀ i, 1 ≤ x i
  weight_growth : PiExponentApprox.SeparatedWeightGrowth m
    (PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m sigma)
      w0 v0 base.theta) x
  wstar_pos : 0 < wstar
  wstar_lower : ∀ i : Fin m, wstar ≤ x (i.val + 1)
  wstar_attained : ∃ i : Fin m, wstar = x (i.val + 1)
  weight_margin : Lambda * (∑ i : Fin m, 1 / x (i.val + 1)) +
    weightErrorCoefficient nu base.theta K / wstar < epsilon / 3

theorem exists_admissible_parameters
    (nu Lambda c : ℝ) (hnu : 2 < nu) (hLambda : 0 < Lambda) (hc : 0 < c)
    (hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu)) :
    Nonempty (AdmissibleParameters nu Lambda c) := by
  classical
  obtain ⟨P⟩ := exists_parameters nu hnu
  let g : ℝ := nu * ((P.A : ℝ) * (1 - P.eta) - P.theta) - (1 - P.theta)
  have hg : 0 < g := P.gap_pos
  let epsilon : ℝ := min (g / 2) (1 / 2)
  have hepsilon : 0 < epsilon := lt_min (by positivity) (by norm_num)
  have hepsg : epsilon < g := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hepshalf : epsilon ≤ 1 / 2 := min_le_right _ _
  have heps3 : 0 < epsilon / 3 := by positivity
  obtain ⟨F0, hF0, hFtheta, hFmargin⟩ :=
    exists_initial_scale nu P.theta epsilon P.theta_pos hepsilon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm, hdim, hcollision⟩ := exists_dimension_margin
    P.theta P.A P.B P.C P.eta (Lambda * F0) (2 * Real.log 2)
    (epsilon / 3) (2 / c) P.theta_pos P.B_pos P.one_lt_C
    P.CB_lt_one P.one_lt_C_theta_div_B P.one_lt_B_div_A P.eta_pos
    (mul_pos hLambda hF0).le (by positivity) heps3
  let K : ℕ := dimensionK P.C m
  let w0 : ℚ := (P.B ^ m)⁻¹
  let v0 : ℚ := 2 * (K : ℚ) * P.theta ^ m * w0
  have hK : 1 ≤ K := dimensionK_one_le P.C P.one_lt_C.le m
  have hw0eq : (w0 : ℝ) = dimensionW P.B m := by simp -congrConsts [w0, dimensionW]
  have hv0eq : (v0 : ℝ) = dimensionV P.theta P.B P.C m := by
    simp -congrConsts [v0, dimensionV, K, hw0eq]
  have hw0 : 0 < (w0 : ℝ) := by
    rw [hw0eq]
    exact dimensionW_pos P.B P.B_pos m
  have hv0 : 0 < (v0 : ℝ) := by
    rw [hv0eq]
    exact dimensionV_pos P.theta P.B P.C P.theta_pos P.B_pos P.one_lt_C.le m
  have hvolume : (K : ℝ) * ((w0 : ℝ) / v0) * (P.theta : ℝ) ^ m = 1 / 2 := by
    rw [hw0eq, hv0eq]
    exact dimension_volume P.theta P.B P.C P.theta_pos P.B_pos P.one_lt_C.le m
  have hvolume1 : (K : ℝ) * (P.theta : ℝ) ^ m < 1 :=
    dimension_volume_lt_one P.theta P.C P.theta_pos P.C_pos.le P.C_theta_lt_one m hm
  have hcollision' : 2 < c *
      (P.eta ^ 2 * (K : ℝ) * (P.theta : ℝ) ^ m /
        (((m : ℝ) + 1) * (v0 : ℝ) * (P.A : ℝ) ^ m)) := by
    rw [hv0eq]
    change 2 < c * (P.eta ^ 2 * (dimensionK (P.C : ℝ) m : ℝ) *
      (P.theta : ℝ) ^ m / (((m : ℝ) + 1) *
        dimensionV (P.theta : ℝ) P.B P.C m * (P.A : ℝ) ^ m))
    rw [dimension_collision_identity P.theta P.A P.B P.C P.eta
      P.theta_pos P.A_pos P.B_pos P.one_lt_C.le]
    have hh := (div_lt_iff₀ hc).mp hcollision
    nlinarith
  obtain ⟨sigma, hsigma, hsigmaVol, hsigmaK, hsigmaTheta⟩ :=
    exists_small_rational_sigma m (1 / 2)
      ((K : ℝ) * (P.theta : ℝ) ^ m) P.theta (by norm_num) hvolume1 P.theta_lt_one
  have hnupos : 0 < nu := by linarith
  have hS : 0 ≤ weightErrorCoefficient nu P.theta K :=
    weightErrorCoefficient_nonneg nu P.theta K hnupos P.theta_pos hK
  obtain ⟨X, hX, hXmargin⟩ := exists_uniform_weight_error_margin m Lambda
    (weightErrorCoefficient nu P.theta K) (epsilon / 3) hLambda hS heps3
  obtain ⟨p, q, x, hx0, hxlog, happ, hx1, hgrowth⟩ :=
    exists_normalized_successive_approximations nu X
      (PiExponentApprox.weightSeparationFactor m
        (interpolationSeparationConstant m sigma) w0 v0 P.theta) hnupos hbad
  obtain ⟨wstar, hwstarX, hwstarLower, hwstarAttained⟩ :=
    exists_minimum_weight m hm (fun i : Fin m => x (i.val + 1)) X
      (fun i => (happ i.val).2.2.2.2)
  have hwstar : 0 < wstar := lt_of_lt_of_le zero_lt_one (le_trans hX hwstarX.le)
  refine ⟨{
    base := P
    epsilon := epsilon
    F0 := F0
    m := m
    K := K
    w0 := w0
    v0 := v0
    sigma := sigma
    p := p
    q := q
    x := x
    wstar := wstar
    epsilon_pos := hepsilon
    epsilon_lt_gap := hepsg
    epsilon_le_half := hepshalf
    F0_pos := hF0
    F0_large := hFtheta
    initial_margin := hFmargin
    m_pos := hm
    K_eq := rfl
    K_pos := hK
    w0_eq := hw0eq
    v0_eq := hv0eq
    w0_pos := hw0
    v0_pos := hv0
    volume_eq := hvolume
    volume_lt_one := hvolume1
    dimension_margin := ?_
    collision_margin := hcollision'
    sigma_pos := hsigma
    sigma_volume := ?_
    sigma_centers := hsigmaK
    sigma_theta := hsigmaTheta
    x_zero := hx0
    x_log := hxlog
    approximations := fun n => ⟨(happ n).1, (happ n).2.1, (happ n).2.2.1⟩
    x_one_le := hx1
    weight_growth := fun i hi _ => hgrowth i hi
    wstar_pos := hwstar
    wstar_lower := hwstarLower
    wstar_attained := hwstarAttained
    weight_margin := hXmargin wstar (fun i : Fin m => x (i.val + 1))
      hwstarX hwstarLower
  }⟩
  · rw [hv0eq, hw0eq]
    exact hdim
  · rw [hvolume]
    exact hsigmaVol

namespace AdmissibleParameters

variable {nu Lambda c : ℝ} (d : AdmissibleParameters nu Lambda c)

noncomputable def rationalWeight : ℕ → ℚ
  | 0 => 1
  | n + 1 => (Nat.ceil (Real.log (d.q n)) : ℚ)

theorem cast_rationalWeight (i : ℕ) : (d.rationalWeight i : ℝ) = d.x i := by
  cases i with
  | zero => simpa -congrConsts [rationalWeight] using d.x_zero.symm
  | succ n => simpa -congrConsts [rationalWeight] using (d.x_log n).symm

theorem rationalWeight_pos (i : ℕ) : 0 < d.rationalWeight i := by
  have h : (0 : ℝ) < (d.rationalWeight i : ℝ) := by
    rw [d.cast_rationalWeight]
    exact zero_lt_one.trans_le (d.x_one_le i)
  exact_mod_cast h

theorem multiplicity_constant_bound (k : ℕ) (hk : k ≤ d.m) :
    2 * (k.factorial : ℝ) * (((d.m : ℝ) + 2) / (d.sigma : ℝ)) ^ k ≤
      interpolationSeparationConstant d.m d.sigma := by
  exact PiExponentApprox.multiplicity_constant_le_enlarged d.m k d.sigma d.sigma_pos hk

theorem rectangular_multiplicity_constant_bound (k : ℕ) (hk : k ≤ d.m) :
    (k : ℝ) ^ k * (((d.m : ℝ) + 2) / (d.sigma : ℝ)) ^ k ≤
      interpolationSeparationConstant d.m d.sigma := by
  exact PiExponentApprox.rectangular_multiplicity_constant_le_enlarged
    d.m k d.sigma d.sigma_pos hk

theorem separated_weight_products
    (A B : Finset ℕ) (hcard : A.card = B.card)
    (hA : A ⊆ Finset.range (d.m + 1)) (hB : B ⊆ Finset.range (d.m + 1))
    (i : ℕ) (hi : 0 < i) (hiA : i ∈ A) (hiB : i ∉ B)
    (hbelow : ∀ j ∈ B \ A, j < i) :
    interpolationSeparationConstant d.m d.sigma *
      (∏ j ∈ B, PiExponentApprox.geometricJetWeight d.v0 d.base.theta d.x j) <
      ∏ j ∈ A, PiExponentApprox.geometricDegreeWeight d.w0 d.x j := by
  exact PiExponentApprox.geometric_weight_products_separated d.m
    (interpolationSeparationConstant d.m d.sigma) d.w0 d.v0 d.base.theta d.x
    (interpolationSeparationConstant_pos d.m d.sigma d.sigma_pos)
    d.w0_pos d.v0_pos d.base.theta_pos d.x_zero d.x_one_le d.weight_growth
    A B hcard hA hB i hi hiA hiB hbelow

theorem total_error_lt_gap :
    nu / d.F0 +
      ((Lambda * d.F0 * (d.m : ℝ) + 2 * Real.log 2) / (d.v0 : ℝ) +
        100 * (d.K : ℝ) / (d.w0 : ℝ)) +
      (Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) +
        weightErrorCoefficient nu d.base.theta d.K / d.wstar) <
      nu * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
        (1 - d.base.theta) := by
  have h1 := d.initial_margin
  have h2 := d.dimension_margin
  have h3 := d.weight_margin
  have h4 := d.epsilon_lt_gap
  linarith

theorem collision_exceeds_one_add_error :
    1 + (nu / d.F0 +
      ((Lambda * d.F0 * (d.m : ℝ) + 2 * Real.log 2) / (d.v0 : ℝ) +
        100 * (d.K : ℝ) / (d.w0 : ℝ)) +
      (Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) +
        weightErrorCoefficient nu d.base.theta d.K / d.wstar)) <
      c * (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
        (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m)) := by
  have h1 := d.initial_margin
  have h2 := d.dimension_margin
  have h3 := d.weight_margin
  have h4 := d.epsilon_le_half
  have h5 := d.collision_margin
  linarith

noncomputable def arithmeticError : ℝ :=
  Lambda * d.F0 * (d.m : ℝ) / (d.v0 : ℝ) +
    Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) + (d.base.theta : ℝ) / d.wstar

noncomputable def translationError : ℝ :=
  nu / d.F0 + Real.log 2 / (d.v0 : ℝ) +
    (Real.log 4 + Real.log (2 * (d.K : ℝ)) + nu) / d.wstar

noncomputable def holomorphicError : ℝ :=
  100 * (d.K : ℝ) / (d.w0 : ℝ) + Real.log 2 / (d.v0 : ℝ) +
    Real.log (200 * (d.K : ℝ)) / d.wstar

noncomputable def analyticError : ℝ := d.translationError + d.holomorphicError

theorem error_sum_eq : d.arithmeticError + d.analyticError =
    nu / d.F0 +
      ((Lambda * d.F0 * (d.m : ℝ) + 2 * Real.log 2) / (d.v0 : ℝ) +
        100 * (d.K : ℝ) / (d.w0 : ℝ)) +
      (Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) +
        weightErrorCoefficient nu d.base.theta d.K / d.wstar) := by
  unfold arithmeticError analyticError translationError holomorphicError weightErrorCoefficient
  ring

theorem error_sum_lt_gap : d.arithmeticError + d.analyticError <
    nu * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
      (1 - d.base.theta) := by
  rw [d.error_sum_eq]
  exact d.total_error_lt_gap

theorem collision_exceeds_error_sum : 1 + d.arithmeticError + d.analyticError <
    c * (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m)) := by
  rw [add_assoc, d.error_sum_eq]
  exact d.collision_exceeds_one_add_error

end AdmissibleParameters

end PiExponent

end OAI

end Source010_003

-- Source: OAI.NumberTheory.PiExponent.Approximation.WeightedSliceDegree
section Source010_004


namespace OAI

namespace PiExponent.WeightedSliceDegree

open scoped BigOperators Pointwise

variable {C E ι σ : Type*} [Field C] [Field E] [Algebra C E]

def SupportBound (ρ : σ → ℝ) (N : ℝ) (p : MvPolynomial σ E) : Prop :=
  ∀ d ∈ p.support, Finsupp.weight ρ d ≤ N

theorem SupportBound.mono {ρ : σ → ℝ} {M N : ℝ} {p : MvPolynomial σ E}
    (hp : SupportBound ρ M p) (hMN : M ≤ N) : SupportBound ρ N p :=
  fun d hd => (hp d hd).trans hMN

theorem supportBound_zero (ρ : σ → ℝ) (N : ℝ) :
    SupportBound ρ N (0 : MvPolynomial σ E) := by
  intro d hd
  simp -congrConsts at hd

theorem supportBound_C (ρ : σ → ℝ) (c : E) :
    SupportBound ρ 0 (MvPolynomial.C c) := by
  intro d hd
  have he : d = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst d
  simp -congrConsts

theorem supportBound_X (ρ : σ → ℝ) (i : σ) :
    SupportBound ρ (ρ i) (MvPolynomial.X i : MvPolynomial σ E) := by
  classical
  intro d hd
  have he : d = Finsupp.single i 1 := by simpa -congrConsts only [MvPolynomial.support_X, Finset.mem_singleton] using hd
  subst d
  simp -congrConsts [Finsupp.weight_single]

theorem SupportBound.add {ρ : σ → ℝ} {N : ℝ} {p q : MvPolynomial σ E}
    (hp : SupportBound ρ N p) (hq : SupportBound ρ N q) : SupportBound ρ N (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hp d h
  · exact hq d h

theorem SupportBound.mul {ρ : σ → ℝ} {M N : ℝ} {p q : MvPolynomial σ E}
    (hp : SupportBound ρ M p) (hq : SupportBound ρ N q) : SupportBound ρ (M + N) (p * q) := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
  simpa -congrConsts only [map_add] using add_le_add (hp a ha) (hq b hb)

theorem SupportBound.pow {ρ : σ → ℝ} {N : ℝ} {p : MvPolynomial σ E}
    (hp : SupportBound ρ N p) (m : ℕ) : SupportBound ρ ((m : ℝ) * N) (p ^ m) := by
  induction m with
  | zero => simpa -congrConsts only [pow_zero, Nat.cast_zero, zero_mul, MvPolynomial.C_1] using supportBound_C ρ (1 : E)
  | succ m ih =>
    simpa -congrConsts only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ih.mul hp

theorem supportBound_prod {α : Type*} (s : Finset α) (ρ : σ → ℝ)
    (p : α → MvPolynomial σ E) (N : α → ℝ)
    (hp : ∀ i ∈ s, SupportBound ρ (N i) (p i)) :
    SupportBound ρ (∑ i ∈ s, N i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa -congrConsts only [Finset.sum_empty, Finset.prod_empty, MvPolynomial.C_1] using supportBound_C ρ (1 : E)
  | @insert i s hi ih =>
    simp -congrConsts only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hp i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

theorem supportBound_sum {α : Type*} (s : Finset α) (ρ : σ → ℝ)
    (p : α → MvPolynomial σ E) (N : ℝ)
    (hp : ∀ i ∈ s, SupportBound ρ N (p i)) :
    SupportBound ρ N (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa -congrConsts only [Finset.sum_empty] using supportBound_zero ρ N
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

theorem supportBound_aeval_monomial (ρ : ι → ℝ) (κ : σ → ℝ)
    (g : ι → MvPolynomial σ E) (hg : ∀ i, SupportBound κ (ρ i) (g i))
    (d : ι →₀ ℕ) (c : C) :
    SupportBound κ (Finsupp.weight ρ d) (MvPolynomial.aeval g (MvPolynomial.monomial d c)) := by
  classical
  rw [MvPolynomial.aeval_monomial]
  have hC : SupportBound κ 0 (algebraMap C (MvPolynomial σ E) c) :=
    supportBound_C κ (algebraMap C E c)
  have hprod := supportBound_prod d.support κ (fun i => g i ^ d i)
    (fun i => (d i : ℝ) * ρ i) (fun i _ => (hg i).pow (d i))
  have h := hC.mul hprod
  simpa -congrConsts only [zero_add, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finsupp.prod] using h

theorem supportBound_aeval (ρ : ι → ℝ) (κ : σ → ℝ)
    (g : ι → MvPolynomial σ E) (hg : ∀ i, SupportBound κ (ρ i) (g i))
    (N : ℝ) (p : MvPolynomial ι C)
    (hp : ∀ d ∈ p.support, Finsupp.weight ρ d ≤ N) :
    SupportBound κ N (MvPolynomial.aeval g p) := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  exact supportBound_sum p.support κ _ N
    (fun d hd => (supportBound_aeval_monomial ρ κ g hg d (p.coeff d)).mono (hp d hd))

noncomputable def sliceMap (A : Finset ι) (b : ι → E) :
    MvPolynomial ι C →ₐ[C] MvPolynomial A E := by
  classical
  exact MvPolynomial.aeval (fun i => if h : i ∈ A then MvPolynomial.X ⟨i, h⟩ else MvPolynomial.C (b i))

@[simp] theorem sliceMap_X_mem (A : Finset ι) (b : ι → E) (i : ι) (hi : i ∈ A) :
    sliceMap (C := C) A b (MvPolynomial.X i) = MvPolynomial.X ⟨i, hi⟩ := by
  classical
  simp -congrConsts [sliceMap, hi]

@[simp] theorem sliceMap_X_notMem (A : Finset ι) (b : ι → E) (i : ι) (hi : i ∉ A) :
    sliceMap (C := C) A b (MvPolynomial.X i) = MvPolynomial.C (b i) := by
  classical
  simp -congrConsts [sliceMap, hi]

@[simp] theorem sliceMap_C (A : Finset ι) (b : ι → E) (c : C) :
    sliceMap A b (MvPolynomial.C c) = MvPolynomial.C (algebraMap C E c) := by
  classical
  simp -congrConsts [sliceMap]

theorem sliceMap_eval (A : Finset ι) (b : ι → E) :
    ((MvPolynomial.aeval (fun i : A => b i)).restrictScalars C).comp (sliceMap A b) =
      MvPolynomial.aeval b := by
  classical
  ext i
  simp -congrConsts only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X]
  by_cases hi : i ∈ A
  · simp -congrConsts [sliceMap_X_mem A b i hi]
  · simp -congrConsts [sliceMap_X_notMem A b i hi]

theorem supportBound_sliceMap (A : Finset ι) (b : ι → E)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (N : ℝ) (p : MvPolynomial ι C)
    (hp : ∀ d ∈ p.support, Finsupp.weight ρ d ≤ N) :
    SupportBound (fun i : A => ρ i) N (sliceMap A b p) := by
  classical
  let g : ι → MvPolynomial A E := fun i =>
    if h : i ∈ A then MvPolynomial.X ⟨i, h⟩ else MvPolynomial.C (b i)
  change SupportBound (fun i : A => ρ i) N (MvPolynomial.aeval g p)
  have hg : ∀ i, SupportBound (fun j : A => ρ j) (ρ i) (g i) := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · exact supportBound_X (E := E) (fun j : A => ρ j) ⟨i, hi⟩
    · exact (supportBound_C (fun j : A => ρ j) (b i)).mono (hρ i)
  exact supportBound_aeval ρ (fun i : A => ρ i) g hg N p hp

theorem supportBound_sliceMap_sum (A : Finset ι) (b : ι → E)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (N : ℝ) (p : MvPolynomial ι C)
    (hp : ∀ d ∈ p.support, (∑ i ∈ d.support, (d i : ℝ) * ρ i) ≤ N) :
    ∀ d ∈ (sliceMap A b p).support,
      (∑ i ∈ d.support, (d i : ℝ) * ρ i) ≤ N := by
  have h := supportBound_sliceMap A b ρ hρ N p (by
    simpa -congrConsts only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using hp)
  simpa -congrConsts only [SupportBound, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using h

theorem supportBound_renameEquiv (e : ι ≃ σ) (ρ : ι → ℝ) (N : ℝ)
    (p : MvPolynomial ι E) (hp : SupportBound ρ N p) :
    SupportBound (fun j => ρ (e.symm j)) N (MvPolynomial.rename e p) := by
  rw [MvPolynomial.rename_eq_aeval]
  apply supportBound_aeval (C := E) ρ (fun j => ρ (e.symm j)) (MvPolynomial.X ∘ e) _ N p hp
  intro i
  simpa -congrConsts only [Function.comp_apply, e.symm_apply_apply] using
    supportBound_X (E := E) (fun j => ρ (e.symm j)) (e i)

noncomputable def enumeratedSliceMap (A : Finset ι) (b : ι → E) :
    MvPolynomial ι C →ₐ[C] MvPolynomial (Fin A.card) E :=
  ((MvPolynomial.rename (R := E) A.equivFin).restrictScalars C).comp (sliceMap A b)

theorem supportBound_enumeratedSliceMap (A : Finset ι) (b : ι → E)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (N : ℝ) (p : MvPolynomial ι C)
    (hp : ∀ d ∈ p.support, Finsupp.weight ρ d ≤ N) :
    SupportBound (fun j : Fin A.card => ρ (A.equivFin.symm j)) N
      (enumeratedSliceMap A b p) :=
  supportBound_renameEquiv A.equivFin (fun i : A => ρ i) N (sliceMap A b p)
    (supportBound_sliceMap A b ρ hρ N p hp)

theorem supportBound_enumeratedSliceMap_sum (A : Finset ι) (b : ι → E)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (N : ℝ) (p : MvPolynomial ι C)
    (hp : ∀ d ∈ p.support, (∑ i ∈ d.support, (d i : ℝ) * ρ i) ≤ N) :
    ∀ d ∈ (enumeratedSliceMap A b p).support,
      (∑ j ∈ d.support, (d j : ℝ) * ρ (A.equivFin.symm j)) ≤ N := by
  have h := supportBound_enumeratedSliceMap A b ρ hρ N p (by
    simpa -congrConsts only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using hp)
  simpa -congrConsts only [SupportBound, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using h

theorem enumeratedSliceMap_eval (A : Finset ι) (b : ι → E) :
    ((MvPolynomial.aeval (fun j : Fin A.card => b (A.equivFin.symm j))).restrictScalars C).comp
      (enumeratedSliceMap A b) = MvPolynomial.aeval b := by
  apply AlgHom.ext
  intro p
  change MvPolynomial.aeval (fun j : Fin A.card => b (A.equivFin.symm j))
    (MvPolynomial.rename A.equivFin (sliceMap A b p)) = MvPolynomial.aeval b p
  rw [MvPolynomial.aeval_rename]
  have he : (fun j : Fin A.card => b (A.equivFin.symm j)) ∘ A.equivFin =
      (fun i : A => b i) := by
    funext i
    simp -congrConsts
  rw [he]
  exact AlgHom.congr_fun (sliceMap_eval (C := C) A b) p

end PiExponent.WeightedSliceDegree

end OAI

end Source010_004

-- Source: OAI.NumberTheory.PiExponent.Approximation.PersistentComponents
section Source010_005


namespace OAI

namespace PiExponent.PersistentComponents

variable {R : Type*} [CommRing R]

theorem prime_height_step {P Q : Ideal R} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hPQ : P < Q) : P.height + 1 ≤ Q.height := by
  let := hP
  let := hQ
  exact Ideal.height_add_one_le_of_lt_of_isPrime hPQ

theorem exists_adjacent_eq_of_height_bound (P : ℕ → Ideal R) (m : ℕ)
    (hPrime : ∀ i ≤ m + 1, (P i).IsPrime)
    (hstep : ∀ i ≤ m, P i ≤ P (i + 1))
    (hheight : (P (m + 1)).height ≤ m) :
    ∃ i ≤ m, P i = P (i + 1) := by
  by_contra h
  have hneq : ∀ i ≤ m, P i ≠ P (i + 1) := by simpa -congrConsts only [not_exists, not_and] using h
  have hgrowth : ∀ i ≤ m + 1, (i : ℕ∞) ≤ (P i).height := by
    intro i hi
    induction i with
    | zero => exact bot_le
    | succ i ih =>
      have him : i ≤ m := by omega
      have hip : i ≤ m + 1 := by omega
      have hs := prime_height_step (hPrime i hip) (hPrime (i + 1) hi)
        (lt_of_le_of_ne (hstep i him) (hneq i him))
      have hadd : (i : ℕ∞) + 1 ≤ (P i).height + 1 := by
        gcongr
        exact ih hip
      simpa -congrConsts only [Nat.cast_add, Nat.cast_one] using hadd.trans hs
  have hf := (hgrowth (m + 1) le_rfl).trans hheight
  exact (by exact_mod_cast (Nat.not_succ_le_self m) : ¬ ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞)) hf

theorem exists_nested_minimalPrimes (I : ℕ → Ideal R) (hI : Monotone I)
    (n : ℕ) (P : Ideal R) (hP : P.IsPrime) (hIP : I n ≤ P) :
    ∃ Q : ℕ → Ideal R,
      (∀ i ≤ n, Q i ∈ (I i).minimalPrimes) ∧
      (∀ i < n, Q i ≤ Q (i + 1)) ∧ Q n ≤ P := by
  induction n generalizing P with
  | zero =>
    let := hP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
    refine ⟨fun _ => Q, ?_, ?_, hQP⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      simpa -congrConsts only [hi0] using hQ
    · intro i hi
      omega
  | succ n ih =>
    let := hP
    obtain ⟨Qlast, hQlast, hQlastP⟩ := Ideal.exists_minimalPrimes_le hIP
    obtain ⟨Q, hQ, hstep, hQlastle⟩ :=
      ih Qlast hQlast.isPrime ((hI (Nat.le_succ n)).trans hQlast.le)
    refine ⟨fun i => if i = n + 1 then Qlast else Q i, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hei : i = n + 1
      · simpa -congrConsts [hei] using hQlast
      · simpa -congrConsts [hei] using hQ i (by omega)
    · intro i hi
      have hin : i ≠ n + 1 := by omega
      by_cases hei : i = n
      · simpa -congrConsts [hei] using hQlastle
      · have hip : i + 1 ≠ n + 1 := by omega
        simpa -congrConsts [hin, hip, hei] using hstep i (by omega)
    · simpa -congrConsts [Nat.succ_eq_add_one] using hQlastP

theorem exists_persistent_minimalPrime (I : ℕ → Ideal R) (hI : Monotone I)
    (m : ℕ) (P : Ideal R) (hP : P.IsPrime)
    (hIP : I (m + 2) ≤ P) (hheight : P.height ≤ m) :
    ∃ r < m + 2, ∃ Q : Ideal R,
      Q ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ Q ∧ Q ≤ P := by
  obtain ⟨Q, hQ, hstep, hQP⟩ := exists_nested_minimalPrimes I hI (m + 2) P hP hIP
  have hmono : ∀ i j, i ≤ j → j ≤ m + 2 → Q i ≤ Q j := by
    intro i j hij hj
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      simp -congrConsts only [hi, le_refl]
    | succ j ih =>
      by_cases heq : i = j + 1
      · simp -congrConsts [heq]
      · exact (ih (by omega) (by omega)).trans (hstep j (by omega))
  have hbound : (Q (m + 1)).height ≤ m :=
    (Ideal.height_mono ((hmono (m + 1) (m + 2) (by omega) le_rfl).trans hQP)).trans hheight
  obtain ⟨r, hr, heq⟩ := exists_adjacent_eq_of_height_bound Q m
    (fun i hi => (hQ i (by omega)).isPrime) (fun i hi => hstep i (by omega)) hbound
  refine ⟨r, by omega, Q r, hQ r (by omega), ?_, ?_⟩
  · rw [heq]
    exact (hQ (r + 1) (by omega)).le
  · exact (hmono r (m + 2) (by omega) le_rfl).trans hQP

theorem minimalPrime_persists {I J Q : Ideal R} (hIJ : I ≤ J)
    (hQ : Q ∈ I.minimalPrimes) (hJQ : J ≤ Q) : Q ∈ J.minimalPrimes := by
  refine ⟨⟨hQ.isPrime, hJQ⟩, ?_⟩
  intro P hP hPQ
  exact hQ.2 ⟨hP.1, hIJ.trans hP.2⟩ hPQ

theorem exists_persistent_minimalPrime_pair (I : ℕ → Ideal R) (hI : Monotone I)
    (m : ℕ) (P : Ideal R) (hP : P.IsPrime)
    (hIP : I (m + 2) ≤ P) (hheight : P.height ≤ m) :
    ∃ r < m + 2, ∃ Q : Ideal R,
      Q ∈ (I r).minimalPrimes ∧ Q ∈ (I (r + 1)).minimalPrimes ∧ Q ≤ P := by
  obtain ⟨r, hr, Q, hQ, hnext, hQP⟩ :=
    exists_persistent_minimalPrime I hI m P hP hIP hheight
  exact ⟨r, hr, Q, hQ, minimalPrime_persists (hI (Nat.le_succ r)) hQ hnext, hQP⟩

theorem minimalPrime_gives_irreducibleComponent (I Q : Ideal R) (hQ : Q ∈ I.minimalPrimes) :
    ∃ Z : Set (PrimeSpectrum.zeroLocus (I : Set R)),
      Z ∈ irreducibleComponents (PrimeSpectrum.zeroLocus (I : Set R)) := by
  exact ⟨((Ideal.minimalPrimes.equivIrreducibleComponents I) ⟨Q, hQ⟩).val,
    ((Ideal.minimalPrimes.equivIrreducibleComponents I) ⟨Q, hQ⟩).property⟩

theorem exists_persistent_operation_component (I : ℕ → Ideal R) (hI : Monotone I)
    (m : ℕ) (P : Ideal R) (hP : P.IsPrime)
    (hIP : I (m + 2) ≤ P) (hheight : P.height ≤ m)
    {D : Type*} (op : D → R → R) (Allowed : ℕ → D → Prop)
    (hshift : ∀ r d, Allowed r d → ∀ f ∈ I r, op d f ∈ I (r + 1)) :
    ∃ r < m + 2, ∃ Q : Ideal R,
      Q ∈ (I r).minimalPrimes ∧ Q ∈ (I (r + 1)).minimalPrimes ∧ Q ≤ P ∧
      ∀ d, Allowed r d → ∀ f ∈ I r, op d f ∈ Q := by
  obtain ⟨r, hr, Q, hQr, hQnext, hQP⟩ :=
    exists_persistent_minimalPrime_pair I hI m P hP hIP hheight
  exact ⟨r, hr, Q, hQr, hQnext, hQP, fun d hd f hf => hQnext.le (hshift r d hd f hf)⟩

theorem minimalPrime_height_pos_of_nonzero_mem [IsDomain R] {I Q : Ideal R}
    (hQ : Q ∈ I.minimalPrimes) {F : R} (hF : F ≠ 0) (hFI : F ∈ I) :
    1 ≤ Q.height := by
  have hQbot : Q ≠ ⊥ := by
    intro h
    have hFQ := hQ.le hFI
    simp -congrConsts only [h, Ideal.mem_bot] at hFQ
    exact hF hFQ
  exact Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hQbot)

theorem exists_persistent_component_positive_height [IsDomain R]
    (I : ℕ → Ideal R) (hI : Monotone I) (m : ℕ) (P : Ideal R) (hP : P.IsPrime)
    (hIP : I (m + 2) ≤ P) (hheight : P.height ≤ m)
    {F : R} (hF : F ≠ 0) (hFI : F ∈ I 0) :
    ∃ r < m + 2, ∃ Q : Ideal R,
      Q ∈ (I r).minimalPrimes ∧ Q ∈ (I (r + 1)).minimalPrimes ∧ Q ≤ P ∧
      1 ≤ Q.height ∧ Q.height ≤ m := by
  obtain ⟨r, hr, Q, hQr, hQnext, hQP⟩ :=
    exists_persistent_minimalPrime_pair I hI m P hP hIP hheight
  exact ⟨r, hr, Q, hQr, hQnext, hQP,
    minimalPrime_height_pos_of_nonzero_mem hQr hF ((hI (Nat.zero_le r)) hFI),
    (Ideal.height_mono hQP).trans hheight⟩

end PiExponent.PersistentComponents

end OAI

end Source010_005

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialFrameDegree
section Source010_006


namespace OAI

namespace PiExponentApprox

noncomputable section

open MvPolynomial

def monomialWeight {m : ℕ} (w : Fin (m + 1) → ℝ)
    (d : Fin (m + 1) →₀ ℕ) : ℝ :=
  ∑ i, (d i : ℝ) * w i

def HasWeightedDegreeLE {m : ℕ} (w : Fin (m + 1) → ℝ) (N : ℝ)
    (p : MvPolynomial (Fin (m + 1)) ℂ) : Prop :=
  ∀ d ∈ p.support, monomialWeight w d ≤ N

theorem monomialWeight_add {m : ℕ} (w : Fin (m + 1) → ℝ)
    (d e : Fin (m + 1) →₀ ℕ) :
    monomialWeight w (d + e) = monomialWeight w d + monomialWeight w e := by
  simp -congrConsts [monomialWeight, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem monomialWeight_single {m : ℕ} (w : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) : monomialWeight w (Finsupp.single i 1) = w i := by
  classical
  simp -congrConsts [monomialWeight, Finsupp.single_apply]

theorem HasWeightedDegreeLE.zero {m : ℕ} (w : Fin (m + 1) → ℝ) (N : ℝ) :
    HasWeightedDegreeLE w N (0 : MvPolynomial (Fin (m + 1)) ℂ) := by
  simp -congrConsts [HasWeightedDegreeLE]

theorem HasWeightedDegreeLE.mono {m : ℕ} {w : Fin (m + 1) → ℝ} {N M : ℝ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : HasWeightedDegreeLE w N p)
    (hNM : N ≤ M) : HasWeightedDegreeLE w M p :=
  fun d hd => (hp d hd).trans hNM

theorem HasWeightedDegreeLE.add {m : ℕ} {w : Fin (m + 1) → ℝ} {N : ℝ}
    {p q : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : HasWeightedDegreeLE w N p) (hq : HasWeightedDegreeLE w N q) :
    HasWeightedDegreeLE w N (p + q) := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd | hd
  · exact hp d hd
  · exact hq d hd

theorem HasWeightedDegreeLE.sum {m : ℕ} {α : Type*} {w : Fin (m + 1) → ℝ}
    {N : ℝ} (s : Finset α) (p : α → MvPolynomial (Fin (m + 1)) ℂ)
    (hp : ∀ a ∈ s, HasWeightedDegreeLE w N (p a)) :
    HasWeightedDegreeLE w N (∑ a ∈ s, p a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa -congrConsts using HasWeightedDegreeLE.zero w N
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hp a (Finset.mem_insert_self a s)).add
        (ih (fun b hb => hp b (Finset.mem_insert_of_mem hb)))

theorem pderiv_support_shift {m : ℕ} (i : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) ℂ) (d : Fin (m + 1) →₀ ℕ)
    (hd : d ∈ (MvPolynomial.pderiv i p).support) : d + Finsupp.single i 1 ∈ p.support := by
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  have hcoeff := MvPolynomial.mem_support_iff.mp hd
  apply hcoeff
  rw [MvPolynomial.coeff_pderiv, hz, zero_mul]

theorem HasWeightedDegreeLE.pderiv {m : ℕ} {w : Fin (m + 1) → ℝ} {N : ℝ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : HasWeightedDegreeLE w N p)
    (i : Fin (m + 1)) : HasWeightedDegreeLE w (N - w i) (MvPolynomial.pderiv i p) := by
  intro d hd
  apply (le_sub_iff_add_le).mpr
  have h := hp (d + Finsupp.single i 1) (pderiv_support_shift i p d hd)
  simpa -congrConsts only [monomialWeight_add, monomialWeight_single] using h

theorem HasWeightedDegreeLE.X_mul {m : ℕ} {w : Fin (m + 1) → ℝ} {N : ℝ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : HasWeightedDegreeLE w N p)
    (i : Fin (m + 1)) : HasWeightedDegreeLE w (N + w i) (MvPolynomial.X i * p) := by
  intro d hd
  have hsupp := MvPolynomial.support_X_mul i p
  rw [hsupp] at hd
  obtain ⟨e, he, hed⟩ := Finset.mem_map.mp hd
  have heq : Finsupp.single i 1 + e = d := hed
  rw [← heq, monomialWeight_add, monomialWeight_single, add_comm (w i)]
  exact add_le_add (hp e he) (le_refl (w i))

theorem HasWeightedDegreeLE.X_mul_pderiv {m : ℕ} {w : Fin (m + 1) → ℝ} {N : ℝ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : HasWeightedDegreeLE w N p)
    (i : Fin (m + 1)) : HasWeightedDegreeLE w N (MvPolynomial.X i * MvPolynomial.pderiv i p) := by
  simpa -congrConsts only [sub_add_cancel] using (hp.pderiv i).X_mul i

theorem HasWeightedDegreeLE.pderiv_preserves {m : ℕ} {w : Fin (m + 1) → ℝ}
    {N : ℝ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : HasWeightedDegreeLE w N p) (i : Fin (m + 1)) (hi : 0 ≤ w i) :
    HasWeightedDegreeLE w N (MvPolynomial.pderiv i p) :=
  (hp.pderiv i).mono (sub_le_self N hi)

end

end PiExponentApprox

end OAI

end Source010_006

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialFrame
section Source010_007


namespace OAI

namespace PiExponentApprox

noncomputable section

abbrev FramePolynomial (m : ℕ) := MvPolynomial (Fin (m + 1)) ℂ

def logarithmicDerivation (m : ℕ) :
    Derivation ℂ (FramePolynomial m) (FramePolynomial m) :=
  (MvPolynomial.X (0 : Fin (m + 1)) : FramePolynomial m) •
    MvPolynomial.pderiv (R := ℂ) (0 : Fin (m + 1)) +
    ∑ i : Fin m, MvPolynomial.pderiv (R := ℂ) i.succ

def polynomialFrame (m : ℕ) (i : Fin (m + 1)) :
    Derivation ℂ (FramePolynomial m) (FramePolynomial m) :=
  if i = 0 then logarithmicDerivation m else MvPolynomial.pderiv i

theorem derivation_finset_sum_apply {α : Type*} (m : ℕ) (s : Finset α)
    (D : α → Derivation ℂ (FramePolynomial m) (FramePolynomial m))
    (p : FramePolynomial m) : (∑ a ∈ s, D a) p = ∑ a ∈ s, D a p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp -congrConsts only [Finset.sum_empty, Derivation.zero_apply]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

@[simp] theorem logarithmicDerivation_apply (m : ℕ) (p : FramePolynomial m) :
    logarithmicDerivation m p =
      MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.pderiv 0 p +
        ∑ i : Fin m, MvPolynomial.pderiv i.succ p := by
  simp -congrConsts only [logarithmicDerivation, Derivation.add_apply, Derivation.smul_apply,
    derivation_finset_sum_apply, smul_eq_mul]

@[simp] theorem polynomialFrame_zero (m : ℕ) :
    polynomialFrame m 0 = logarithmicDerivation m := by
  simp -congrConsts only [polynomialFrame, ite_true]

@[simp] theorem polynomialFrame_pos (m : ℕ) (i : Fin (m + 1)) (hi : i ≠ 0) :
    polynomialFrame m i = MvPolynomial.pderiv i := by
  simp -congrConsts only [polynomialFrame, if_neg hi]

theorem polynomial_pderiv_commute (m : ℕ) (i j : Fin (m + 1))
    (p : FramePolynomial m) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  by_cases hij : i = j
  · subst j
    rfl
  · apply MvPolynomial.ext
    intro d
    simp -congrConsts only [MvPolynomial.coeff_pderiv, Finsupp.add_apply,
      Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero]
    rw [show d + Finsupp.single i 1 + Finsupp.single j 1 =
      d + Finsupp.single j 1 + Finsupp.single i 1 by ac_rfl]
    ring

theorem pderiv_logarithmicDerivation_commute (m : ℕ) (i : Fin (m + 1))
    (hi : i ≠ 0) (p : FramePolynomial m) :
    MvPolynomial.pderiv i (logarithmicDerivation m p) =
      logarithmicDerivation m (MvPolynomial.pderiv i p) := by
  have hEuler :
      MvPolynomial.pderiv i
        (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.pderiv 0 p) =
      MvPolynomial.X (0 : Fin (m + 1)) *
        MvPolynomial.pderiv 0 (MvPolynomial.pderiv i p) := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm hi),
      zero_mul, zero_add, polynomial_pderiv_commute m i 0 p]
  have hSum : MvPolynomial.pderiv i (∑ j : Fin m, MvPolynomial.pderiv j.succ p) =
      ∑ j : Fin m, MvPolynomial.pderiv j.succ (MvPolynomial.pderiv i p) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact polynomial_pderiv_commute m i j.succ p
  rw [logarithmicDerivation_apply, map_add, hEuler, hSum]
  exact (logarithmicDerivation_apply m (MvPolynomial.pderiv i p)).symm

theorem polynomialFrame_commute (m : ℕ) (i j : Fin (m + 1))
    (p : FramePolynomial m) :
    polynomialFrame m i (polynomialFrame m j p) =
      polynomialFrame m j (polynomialFrame m i p) := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      rfl
    · rw [polynomialFrame_zero, polynomialFrame_pos m j hj]
      exact (pderiv_logarithmicDerivation_commute m j hj p).symm
  · by_cases hj : j = 0
    · subst j
      rw [polynomialFrame_zero, polynomialFrame_pos m i hi]
      exact pderiv_logarithmicDerivation_commute m i hi p
    · rw [polynomialFrame_pos m i hi, polynomialFrame_pos m j hj]
      exact polynomial_pderiv_commute m i j p

@[simp] theorem polynomialFrame_add (m : ℕ) (i : Fin (m + 1))
    (p q : FramePolynomial m) :
    polynomialFrame m i (p + q) = polynomialFrame m i p + polynomialFrame m i q :=
  map_add _ _ _

theorem polynomialFrame_mul (m : ℕ) (i : Fin (m + 1))
    (p q : FramePolynomial m) :
    polynomialFrame m i (p * q) =
      polynomialFrame m i p * q + p * polynomialFrame m i q := by
  rw [Derivation.leibniz]
  simp -congrConsts only [smul_eq_mul]
  ring

@[simp] theorem polynomialFrame_C (m : ℕ) (i : Fin (m + 1)) (a : ℂ) :
    polynomialFrame m i (MvPolynomial.C a) = 0 := by
  rw [MvPolynomial.C_eq_algebraMap]
  exact Derivation.map_algebraMap _ a

theorem HasWeightedDegreeLE.logarithmicDerivation {m : ℕ}
    {w : Fin (m + 1) → ℝ} {N : ℝ} {p : FramePolynomial m}
    (hp : HasWeightedDegreeLE w N p) (hw : ∀ i, 0 ≤ w i) :
    HasWeightedDegreeLE w N (PiExponentApprox.logarithmicDerivation m p) := by
  rw [logarithmicDerivation_apply]
  apply (hp.X_mul_pderiv 0).add
  exact HasWeightedDegreeLE.sum Finset.univ _
    (fun i _ => hp.pderiv_preserves i.succ (hw i.succ))

theorem HasWeightedDegreeLE.polynomialFrame {m : ℕ}
    {w : Fin (m + 1) → ℝ} {N : ℝ} {p : FramePolynomial m}
    (hp : HasWeightedDegreeLE w N p) (hw : ∀ i, 0 ≤ w i) (i : Fin (m + 1)) :
    HasWeightedDegreeLE w N (PiExponentApprox.polynomialFrame m i p) := by
  by_cases hi : i = 0
  · subst i
    rw [polynomialFrame_zero]
    exact hp.logarithmicDerivation hw
  · rw [polynomialFrame_pos m i hi]
    exact hp.pderiv_preserves i (hw i)

def polynomialFrameWord (m : ℕ) (word : List (Fin (m + 1)))
    (p : FramePolynomial m) : FramePolynomial m :=
  word.foldr (fun i q => polynomialFrame m i q) p

@[simp] theorem polynomialFrameWord_nil (m : ℕ) (p : FramePolynomial m) :
    polynomialFrameWord m [] p = p := rfl

@[simp] theorem polynomialFrameWord_cons (m : ℕ) (i : Fin (m + 1))
    (word : List (Fin (m + 1))) (p : FramePolynomial m) :
    polynomialFrameWord m (i :: word) p =
      polynomialFrame m i (polynomialFrameWord m word p) := rfl

theorem polynomialFrame_commute_word (m : ℕ) (i : Fin (m + 1))
    (word : List (Fin (m + 1))) (p : FramePolynomial m) :
    polynomialFrame m i (polynomialFrameWord m word p) =
      polynomialFrameWord m word (polynomialFrame m i p) := by
  induction word with
  | nil => rfl
  | cons j word ih =>
      rw [polynomialFrameWord_cons, polynomialFrameWord_cons,
        polynomialFrame_commute m i j, ih]

theorem HasWeightedDegreeLE.polynomialFrameWord {m : ℕ}
    {w : Fin (m + 1) → ℝ} {N : ℝ} {p : FramePolynomial m}
    (hp : HasWeightedDegreeLE w N p) (hw : ∀ i, 0 ≤ w i)
    (word : List (Fin (m + 1))) :
    HasWeightedDegreeLE w N (PiExponentApprox.polynomialFrameWord m word p) := by
  induction word with
  | nil => exact hp
  | cons i word ih => exact ih.polynomialFrame hw i

end
end PiExponentApprox

end OAI

end Source010_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.CurveContact
section Source010_008


namespace OAI

namespace PiExponentApprox

noncomputable section

def frameWordCost {m : ℕ} (cost : Fin (m + 1) → ℝ)
    (word : List (Fin (m + 1))) : ℝ := (word.map cost).sum

@[simp] theorem frameWordCost_nil {m : ℕ} (cost : Fin (m + 1) → ℝ) :
    frameWordCost cost [] = 0 := rfl

@[simp] theorem frameWordCost_cons {m : ℕ} (cost : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (word : List (Fin (m + 1))) :
    frameWordCost cost (i :: word) = cost i + frameWordCost cost word := rfl

theorem frameWordCost_nonneg {m : ℕ} (cost : Fin (m + 1) → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (word : List (Fin (m + 1))) :
    0 ≤ frameWordCost cost word := by
  induction word with
  | nil => exact le_refl 0
  | cons i word ih => exact add_nonneg (hcost i) ih

def frameDerivativeIdeal {m : ℕ} (cost : Fin (m + 1) → ℝ)
    (bound : ℝ) (F : FramePolynomial m) : Ideal (FramePolynomial m) :=
  Ideal.span {g | ∃ word, frameWordCost cost word ≤ bound ∧
    polynomialFrameWord m word F = g}

theorem frameWord_mem_derivativeIdeal {m : ℕ} (cost : Fin (m + 1) → ℝ)
    (bound : ℝ) (F : FramePolynomial m) (word : List (Fin (m + 1)))
    (hword : frameWordCost cost word ≤ bound) :
    polynomialFrameWord m word F ∈ frameDerivativeIdeal cost bound F :=
  Ideal.subset_span ⟨word, hword, rfl⟩

theorem frameDerivativeIdeal_mono {m : ℕ} (cost : Fin (m + 1) → ℝ)
    (F : FramePolynomial m) {a b : ℝ} (hab : a ≤ b) :
    frameDerivativeIdeal cost a F ≤ frameDerivativeIdeal cost b F := by
  apply Ideal.span_mono
  intro g hg
  obtain ⟨word, hword, rfl⟩ := hg
  exact ⟨word, hword.trans hab, rfl⟩

theorem polynomial_mem_frameDerivativeIdeal {m : ℕ}
    (cost : Fin (m + 1) → ℝ) (bound : ℝ) (F : FramePolynomial m)
    (hbound : 0 ≤ bound) : F ∈ frameDerivativeIdeal cost bound F :=
  frameWord_mem_derivativeIdeal cost bound F [] hbound

def polynomialDerivativeCore {m : ℕ}
    (D : Derivation ℂ (FramePolynomial m) (FramePolynomial m))
    (I : Ideal (FramePolynomial m)) : Ideal (FramePolynomial m) where
  carrier := {p | p ∈ I ∧ D p ∈ I}
  zero_mem' := by simp -congrConsts only [Set.mem_ofPred_eq, D.map_zero]; exact ⟨I.zero_mem, I.zero_mem⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨I.add_mem hp.1 hq.1, ?_⟩
    rw [map_add]
    exact I.add_mem hp.2 hq.2
  smul_mem' := by
    intro r p hp
    change r * p ∈ I ∧ D (r * p) ∈ I
    refine ⟨I.mul_mem_left r hp.1, ?_⟩
    rw [Derivation.leibniz]
    exact I.add_mem (I.mul_mem_left r hp.2) (by
      simpa -congrConsts only [smul_eq_mul, mul_comm] using I.mul_mem_left (D r) hp.1)

theorem polynomialFrame_mem_derivativeIdeal {m : ℕ}
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (bound : ℝ) (F p : FramePolynomial m) (i : Fin (m + 1))
    (hp : p ∈ frameDerivativeIdeal cost bound F) :
    polynomialFrame m i p ∈ frameDerivativeIdeal cost (bound + cost i) F := by
  let I := frameDerivativeIdeal cost (bound + cost i) F
  have hle : frameDerivativeIdeal cost bound F ≤
      polynomialDerivativeCore (polynomialFrame m i) I := by
    apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨word, hword, rfl⟩ := hg
    refine ⟨?_, ?_⟩
    · exact frameWord_mem_derivativeIdeal cost (bound + cost i) F word
        (hword.trans (le_add_of_nonneg_right (hcost i)))
    · exact frameWord_mem_derivativeIdeal cost (bound + cost i) F (i :: word)
        (by simpa -congrConsts only [frameWordCost_cons, add_comm] using add_le_add_left hword (cost i))
  exact (hle hp).2

theorem polynomialFrameWord_mem_derivativeIdeal {m : ℕ}
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (bound : ℝ) (F p : FramePolynomial m) (word : List (Fin (m + 1)))
    (hp : p ∈ frameDerivativeIdeal cost bound F) :
    polynomialFrameWord m word p ∈
      frameDerivativeIdeal cost (bound + frameWordCost cost word) F := by
  induction word with
  | nil => simpa -congrConsts only [polynomialFrameWord_nil, frameWordCost_nil, add_zero] using hp
  | cons i word ih =>
      have h := polynomialFrame_mem_derivativeIdeal cost hcost
        (bound + frameWordCost cost word) F (polynomialFrameWord m word p) i ih
      simpa -congrConsts only [polynomialFrameWord_cons, frameWordCost_cons, add_assoc,
        add_comm (frameWordCost cost word) (cost i)] using h

theorem derivative_vanishes_on_persistent_ideal {m : ℕ}
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (bound delta : ℝ) (F p : FramePolynomial m)
    (P : Ideal (FramePolynomial m))
    (hp : p ∈ frameDerivativeIdeal cost bound F)
    (hpersist : frameDerivativeIdeal cost (bound + delta) F ≤ P)
    (word : List (Fin (m + 1))) (hword : frameWordCost cost word ≤ delta) :
    polynomialFrameWord m word p ∈ P := by
  apply hpersist
  have hbound : bound + frameWordCost cost word ≤ bound + delta := by linarith
  exact frameDerivativeIdeal_mono cost F hbound
    (polynomialFrameWord_mem_derivativeIdeal cost hcost bound F p word hp)

theorem frameDerivativeIdeal_levels_monotone {m : ℕ}
    (cost : Fin (m + 1) → ℝ) (delta : ℝ) (hdelta : 0 ≤ delta)
    (F : FramePolynomial m) :
    Monotone (fun r : ℕ => frameDerivativeIdeal cost ((r : ℝ) * delta) F) := by
  intro a b hab
  apply frameDerivativeIdeal_mono
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hdelta

theorem exists_persistent_frame_component {m : ℕ}
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (delta : ℝ) (hdelta : 0 ≤ delta) (F : FramePolynomial m) (hF : F ≠ 0)
    (P : Ideal (FramePolynomial m)) (hP : P.IsPrime) (hheight : P.height ≤ m)
    (hvanish : ∀ word : List (Fin (m + 1)),
      frameWordCost cost word ≤ ((m : ℝ) + 2) * delta →
        polynomialFrameWord m word F ∈ P) :
    ∃ r < m + 2, ∃ Q : Ideal (FramePolynomial m),
      Q ∈ (frameDerivativeIdeal cost ((r : ℝ) * delta) F).minimalPrimes ∧
      Q ∈ (frameDerivativeIdeal cost (((r : ℝ) + 1) * delta) F).minimalPrimes ∧
      Q ≤ P ∧ 1 ≤ Q.height ∧ Q.height ≤ m ∧
      ∀ p ∈ frameDerivativeIdeal cost ((r : ℝ) * delta) F,
        ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ delta →
          polynomialFrameWord m word p ∈ Q := by
  let I : ℕ → Ideal (FramePolynomial m) :=
    fun r => frameDerivativeIdeal cost ((r : ℝ) * delta) F
  have hI : Monotone I := frameDerivativeIdeal_levels_monotone cost delta hdelta F
  have htop : I (m + 2) ≤ P := by
    apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨word, hword, rfl⟩ := hg
    apply hvanish word
    simpa -congrConsts only [Nat.cast_add, Nat.cast_ofNat] using hword
  have hinitial : F ∈ I 0 := by
    simpa -congrConsts only [I, Nat.cast_zero, zero_mul] using
      polynomial_mem_frameDerivativeIdeal cost 0 F (le_refl 0)
  obtain ⟨r, hr, Q, hQr, hQnext, hQP, hQlo, hQhi⟩ :=
    PiExponent.PersistentComponents.exists_persistent_component_positive_height
      I hI m P hP htop hheight hF hinitial
  refine ⟨r, hr, Q, hQr, ?_, hQP, hQlo, hQhi, ?_⟩
  · simpa -congrConsts only [I, Nat.cast_add, Nat.cast_one] using hQnext
  · intro p hp word hword
    apply derivative_vanishes_on_persistent_ideal cost hcost
      ((r : ℝ) * delta) delta F p Q hp
    · have hb : (r : ℝ) * delta + delta = ((r + 1 : ℕ) : ℝ) * delta := by
        push_cast
        ring
      rw [hb]
      exact hQnext.le
    · exact hword

end
end PiExponentApprox

end OAI

end Source010_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.FrameEquationFamily
section Source010_009


namespace OAI

namespace PiExponent.FrameEquationFamily

open scoped BigOperators
open PiExponentApprox

abbrev BoundedWords {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ) :=
  {word : List (Fin (m + 1)) // frameWordCost cost word ≤ bound}

noncomputable def equations {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ)
    (F : FramePolynomial m) : BoundedWords cost bound → FramePolynomial m :=
  fun word => polynomialFrameWord m word.1 F

theorem equations_mem {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ)
    (F : FramePolynomial m) (word : BoundedWords cost bound) :
    equations cost bound F word ∈ frameDerivativeIdeal cost bound F :=
  frameWord_mem_derivativeIdeal cost bound F word.1 word.2

theorem span_equations {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ)
    (F : FramePolynomial m) :
    Ideal.span (Set.range (equations cost bound F)) =
      frameDerivativeIdeal cost bound F := by
  unfold frameDerivativeIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨word, rfl⟩
    exact ⟨word.1, word.2, rfl⟩
  · rintro ⟨word, hword, rfl⟩
    exact ⟨⟨word, hword⟩, rfl⟩

theorem monomialWeight_eq_weight {m : ℕ} (W : Fin (m + 1) → ℝ)
    (d : Fin (m + 1) →₀ ℕ) :
    monomialWeight W d = Finsupp.weight W d := by
  simp -congrConsts only [monomialWeight, Finsupp.weight_eq_sum, nsmul_eq_mul]

theorem hasWeightedDegreeLE_iff_supportBound {m : ℕ} (W : Fin (m + 1) → ℝ)
    (N : ℝ) (F : FramePolynomial m) :
    HasWeightedDegreeLE W N F ↔ WeightedSliceDegree.SupportBound W N F := by
  simp -congrConsts only [HasWeightedDegreeLE, WeightedSliceDegree.SupportBound, monomialWeight_eq_weight]

theorem equation_hasWeightedDegreeLE {m : ℕ} (cost W : Fin (m + 1) → ℝ)
    (bound N : ℝ) (F : FramePolynomial m)
    (hF : HasWeightedDegreeLE W N F) (hW : ∀ i, 0 ≤ W i)
    (word : BoundedWords cost bound) :
    HasWeightedDegreeLE W N (equations cost bound F word) :=
  hF.polynomialFrameWord hW word.1

theorem equation_supportBound {m : ℕ} (cost W : Fin (m + 1) → ℝ)
    (bound N : ℝ) (F : FramePolynomial m)
    (hF : HasWeightedDegreeLE W N F) (hW : ∀ i, 0 ≤ W i)
    (word : BoundedWords cost bound) :
    WeightedSliceDegree.SupportBound W N (equations cost bound F word) :=
  (hasWeightedDegreeLE_iff_supportBound W N _).mp
    (equation_hasWeightedDegreeLE cost W bound N F hF hW word)

variable {E : Type*} [Field E] [Algebra ℂ E]

noncomputable def sliceEquations {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ)
    (F : FramePolynomial m) (A : Finset (Fin (m + 1))) (b : Fin (m + 1) → E) :
    BoundedWords cost bound → MvPolynomial (Fin A.card) E :=
  fun word => WeightedSliceDegree.enumeratedSliceMap A b (equations cost bound F word)

theorem span_sliceEquations {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ)
    (F : FramePolynomial m) (A : Finset (Fin (m + 1))) (b : Fin (m + 1) → E) :
    Ideal.span (Set.range (sliceEquations cost bound F A b)) =
      (frameDerivativeIdeal cost bound F).map
        (WeightedSliceDegree.enumeratedSliceMap A b).toRingHom := by
  rw [← span_equations cost bound F, Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨word, rfl⟩
    exact ⟨equations cost bound F word, ⟨word, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨word, rfl⟩, rfl⟩
    exact ⟨word, rfl⟩

theorem sliceEquation_supportBound {m : ℕ} (cost W : Fin (m + 1) → ℝ)
    (bound N : ℝ) (F : FramePolynomial m)
    (hF : HasWeightedDegreeLE W N F) (hW : ∀ i, 0 ≤ W i)
    (A : Finset (Fin (m + 1))) (b : Fin (m + 1) → E)
    (word : BoundedWords cost bound) :
    WeightedSliceDegree.SupportBound (fun j : Fin A.card => W (A.equivFin.symm j)) N
      (sliceEquations cost bound F A b word) :=
  WeightedSliceDegree.supportBound_enumeratedSliceMap A b W hW N
    (equations cost bound F word) (equation_supportBound cost W bound N F hF hW word)

theorem sliceEquation_weighted_sum_le {m : ℕ} (cost W : Fin (m + 1) → ℝ)
    (bound N : ℝ) (F : FramePolynomial m)
    (hF : HasWeightedDegreeLE W N F) (hW : ∀ i, 0 ≤ W i)
    (A : Finset (Fin (m + 1))) (b : Fin (m + 1) → E)
    (word : BoundedWords cost bound) :
    ∀ d ∈ (sliceEquations cost bound F A b word).support,
      (∑ j ∈ d.support, (d j : ℝ) * W (A.equivFin.symm j)) ≤ N := by
  have h := sliceEquation_supportBound cost W bound N F hF hW A b word
  simpa -congrConsts only [WeightedSliceDegree.SupportBound, Finsupp.weight_apply, Finsupp.sum,
    nsmul_eq_mul] using h

theorem sliceEquation_eval {m : ℕ} (cost : Fin (m + 1) → ℝ) (bound : ℝ)
    (F : FramePolynomial m) (A : Finset (Fin (m + 1))) (b : Fin (m + 1) → E)
    (word : BoundedWords cost bound) :
    MvPolynomial.aeval (fun j : Fin A.card => b (A.equivFin.symm j))
      (sliceEquations cost bound F A b word) =
      MvPolynomial.aeval b (equations cost bound F word) :=
  AlgHom.congr_fun (WeightedSliceDegree.enumeratedSliceMap_eval (C := ℂ) A b)
    (equations cost bound F word)

end PiExponent.FrameEquationFamily

end OAI

end Source010_009

-- Source: OAI.NumberTheory.PiExponent.Analysis.LogarithmicObstruction
section Source011_000


namespace OAI

noncomputable section

namespace PiExponent

open scoped LaurentSeries Matrix

theorem laurent_derivative_residue_eq_zero {K : Type*} [Field K]
    (f : K⸨X⸩) : (LaurentSeries.derivative K f).coeff (-1) = 0 := by
  simp -congrConsts [LaurentSeries.derivative]

theorem laurent_derivative_ne_simple_pole {K : Type*} [Field K]
    (f : K⸨X⸩) {c : K} (hc : c ≠ 0) :
    LaurentSeries.derivative K f ≠ HahnSeries.single (-1) c := by
  intro h
  have hr := congrArg (fun z : K⸨X⸩ => z.coeff (-1)) h
  exact hc (by simpa -congrConsts [laurent_derivative_residue_eq_zero] using hr.symm)

open Polynomial

theorem polynomial_logarithmic_equation_impossible {K : Type*} [Field K] [CharZero K]
    (P Q : K[X]) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) {c : K} (hc : c ≠ 0) :
    X * (derivative P * Q - P * derivative Q) ≠ C c * Q ^ 2 := by
  intro heq
  obtain ⟨U, hfactor, hU⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
  simp -congrConsts only [map_zero, sub_zero] at hfactor hU
  have hU0 : U.coeff 0 ≠ 0 := fun h => hU (X_dvd_iff.mpr h)
  cases hn : Q.rootMultiplicity 0 with
  | zero =>
      have hQ0 : Q.coeff 0 ≠ 0 := by
        rw [hfactor, hn]
        simpa -congrConsts using hU0
      have hconst := congrArg (fun f : K[X] => f.coeff 0) heq
      have hz : c * (Q.coeff 0) ^ 2 = 0 := by simpa -congrConsts [pow_two] using hconst.symm
      exact (mul_ne_zero hc (pow_ne_zero _ hQ0)) hz
  | succ n =>
      have hQfactor : Q = X ^ (n + 1) * U := by simpa -congrConsts [hn] using hfactor
      have hQ0 : Q.coeff 0 = 0 := by simp -congrConsts [hQfactor]
      have hP0 : P.coeff 0 ≠ 0 := by
        intro hp
        obtain ⟨A, B, hab⟩ := hcop
        have hconst := congrArg (fun f : K[X] => f.coeff 0) hab
        simp -congrConsts [hp, hQ0] at hconst
      have hcancel :
          X * derivative P * U - P * (C (n + 1 : K) * U + X * derivative U) =
            C c * X ^ (n + 1) * U ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero (n + 1) (X_ne_zero (R := K)))
        calc
          X ^ (n + 1) *
              (X * derivative P * U - P * (C (n + 1 : K) * U + X * derivative U)) =
              X * (derivative P * Q - P * derivative Q) := by
                rw [hQfactor, derivative_mul, derivative_X_pow_succ]
                ring
          _ = C c * Q ^ 2 := heq
          _ = X ^ (n + 1) * (C c * X ^ (n + 1) * U ^ 2) := by rw [hQfactor]; ring
      have hconst := congrArg (fun f : K[X] => f.coeff 0) hcancel
      have hz : P.coeff 0 * ((n + 1 : K) * U.coeff 0) = 0 := by
        simpa -congrConsts using hconst
      exact (mul_ne_zero hP0 (mul_ne_zero (Nat.cast_add_one_ne_zero n) hU0)) hz

theorem ratFunc_derivation_polynomial {K : Type*} [Field K]
    (D : Derivation K (RatFunc K) (RatFunc K))
    (hDX : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (derivative p) := by
  simpa -congrConsts [RatFunc.aeval_X_left_eq_algebraMap, hDX] using D.comp_aeval_eq RatFunc.X p

theorem ratFunc_derivation_ne_simple_pole {K : Type*} [Field K] [CharZero K]
    (D : Derivation K (RatFunc K) (RatFunc K))
    (hDX : D RatFunc.X = 1) (r : RatFunc K) {c : K} (hc : c ≠ 0) :
    D r ≠ RatFunc.C c / RatFunc.X := by
  intro heq
  have hquot := D.leibniz_div (algebraMap K[X] (RatFunc K) r.num)
    (algebraMap K[X] (RatFunc K) r.denom)
  rw [RatFunc.num_div_denom, ratFunc_derivation_polynomial D hDX,
    ratFunc_derivation_polynomial D hDX] at hquot
  have hder : D r =
      algebraMap K[X] (RatFunc K) (derivative r.num * r.denom - r.num * derivative r.denom) /
        (algebraMap K[X] (RatFunc K) r.denom) ^ 2 := by
    rw [hquot]
    simp -congrConsts only [smul_eq_mul, map_sub, map_mul, div_eq_mul_inv, inv_pow]
    ring
  have hden : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := by
    rw [← RatFunc.algebraMap_X]
    exact RatFunc.algebraMap_ne_zero X_ne_zero
  have hcross := (div_eq_div_iff (pow_ne_zero 2 hden) hx).mp (hder.symm.trans heq)
  apply polynomial_logarithmic_equation_impossible r.num r.denom r.denom_ne_zero
    r.isCoprime_num_denom hc
  apply RatFunc.algebraMap_injective K
  simpa -congrConsts only [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, mul_comm] using hcross

theorem derivation_intermediate_smul
    {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (d : Derivation k F F) (D : Derivation k E E)
    (hcompat : ∀ a : F, D (algebraMap F E a) = algebraMap F E (d a))
    (a : F) (z : E) : D (a • z) = d a • z + a • D z := by
  rw [Algebra.smul_def, D.leibniz, hcompat]
  simp -congrConsts only [smul_eq_mul, Algebra.smul_def]
  ring

theorem derivation_basis_coordinates
    {k F E ι : Type*} [Field k] [Field F] [Field E] [Fintype ι]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (d : Derivation k F F) (D : Derivation k E E)
    (hcompat : ∀ a : F, D (algebraMap F E a) = algebraMap F E (d a))
    (b : Module.Basis ι F E) (z : E) (i : ι) :
    b.repr (D z) i = d (b.repr z i) +
      ∑ j, b.repr z j * b.repr (D (b j)) i := by
  classical
  conv_lhs => rw [← b.sum_repr z]
  simp -congrConsts only [map_sum, derivation_intermediate_smul d D hcompat, map_add,
    map_smul, Finset.sum_add_distrib, Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp -congrConsts [Finsupp.single_apply, eq_comm]

theorem derivation_trace_of_basis
    {k F E ι : Type*} [Field k] [Field F] [Field E] [Fintype ι]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (d : Derivation k F F) (D : Derivation k E E)
    (hcompat : ∀ a : F, D (algebraMap F E a) = algebraMap F E (d a))
    (b : Module.Basis ι F E) (x : E) :
    d (Algebra.trace F E x) = Algebra.trace F E (D x) := by
  classical
  let M := Algebra.leftMulMatrix b x
  let N : Matrix ι ι F := fun i j => b.repr (D (b j)) i
  have hentry (i j : ι) :
      Algebra.leftMulMatrix b (D x) i j + (M * N) i j =
        d (M i j) + (N * M) i j := by
    have hMN : (M * N) i j = ∑ t, M i t * N t j := rfl
    have hNM : (N * M) i j = ∑ t, N i t * M t j := rfl
    have hz := derivation_basis_coordinates d D hcompat b (x * b j) i
    have hm := congrFun (Algebra.leftMulMatrix_mulVec_repr b x (D (b j))) i
    have hl : b.repr (D (x * b j)) i =
        Algebra.leftMulMatrix b (D x) i j + (M * N) i j := by
      rw [hMN, D.leibniz]
      simp -congrConsts only [smul_eq_mul, map_add, Finsupp.add_apply]
      rw [← hm]
      simp -congrConsts only [M, N, Algebra.leftMulMatrix_eq_repr_mul,
        Matrix.mulVec, dotProduct, mul_comm, add_comm]
    rw [hl] at hz
    simpa -congrConsts only [hNM, M, N, Algebra.leftMulMatrix_eq_repr_mul, mul_comm] using hz
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hentry i i)
  have ht : Matrix.trace (Algebra.leftMulMatrix b (D x)) + Matrix.trace (M * N) =
      d (Matrix.trace M) + Matrix.trace (N * M) := by
    simpa -congrConsts only [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib, map_sum] using hs
  rw [Matrix.trace_mul_comm M N] at ht
  have ht' := add_right_cancel ht
  simpa -congrConsts only [Algebra.trace_eq_matrix_trace b, M] using ht'.symm

theorem finite_extension_derivation_ne_simple_pole
    {K E : Type*} [Field K] [CharZero K] [Field E]
    [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E]
    (d : Derivation K (RatFunc K) (RatFunc K)) (D : Derivation K E E)
    (hdX : d RatFunc.X = 1)
    (hcompat : ∀ a : RatFunc K,
      D (algebraMap (RatFunc K) E a) = algebraMap (RatFunc K) E (d a))
    (x : E) {c : K} (hc : c ≠ 0) :
    D x ≠ algebraMap (RatFunc K) E (RatFunc.C c / RatFunc.X) := by
  intro hx
  have ht := derivation_trace_of_basis d D hcompat
    (Module.finBasis (RatFunc K) E) x
  rw [hx, Algebra.trace_algebraMap] at ht
  have hdegree : (Module.finrank (RatFunc K) E : K) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := RatFunc K) (M := E)))
  apply ratFunc_derivation_ne_simple_pole d hdX (Algebra.trace (RatFunc K) E x)
    (mul_ne_zero hdegree hc)
  calc
    d (Algebra.trace (RatFunc K) E x) =
        Module.finrank (RatFunc K) E • (RatFunc.C c / RatFunc.X) := ht
    _ = RatFunc.C ((Module.finrank (RatFunc K) E : K) * c) / RatFunc.X := by
      simp -congrConsts only [map_mul, map_natCast, nsmul_eq_mul, mul_div_assoc]

end PiExponent

end

end OAI

end Source011_000

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.TranscendenceBasisReduction
section Source011_001


namespace OAI

noncomputable section

namespace PiExponent

open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_intermediateField_finite_over_simple
    (C E : Type*) [Field C] [Field E] [Algebra C E]
    [Algebra.EssFiniteType C E] {Y : E} (hY : Transcendental C Y) :
    ∃ K : IntermediateField C E,
      Transcendental K Y ∧ FiniteDimensional (IntermediateField.adjoin K {Y}) E := by
  classical
  have hsingle : AlgebraicIndepOn C id ({Y} : Set E) := by
    change AlgebraicIndependent C (fun z : ({Y} : Set E) => (z : E))
    rw [algebraicIndependent_singleton_iff ⟨Y, rfl⟩]
    exact hY
  obtain ⟨t, hsub, ht⟩ := exists_isTranscendenceBasis_superset hsingle
  have hYt : Y ∈ t := hsub (Set.mem_singleton Y)
  let s : Set E := t \ {Y}
  let K : IntermediateField C E := IntermediateField.adjoin C s
  have hts : insert Y s = t := by
    ext x
    simp -congrConsts only [s, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact hYt
      · exact hx
    · intro hx
      by_cases heq : x = Y
      · exact Or.inl heq
      · exact Or.inr ⟨hx, heq⟩
  have hind : AlgebraicIndepOn C id (insert Y s) := by
    rw [hts]
    exact ht.1
  have htr : Transcendental (Algebra.adjoin C s) Y := by
    have hnot : Y ∉ s := by simp -congrConsts [s]
    have hh := (AlgebraicIndepOn.insert_iff hnot).mp hind
    have heq : id '' s = s := Set.image_id s
    rw [heq] at hh
    exact hh.2
  have htrK : Transcendental K Y := by
    intro h
    exact htr (h.restrictScalars (Algebra.adjoin C s))
  refine ⟨K, htrK, ?_⟩
  let L := IntermediateField.adjoin K ({Y} : Set E)
  have hL : L.restrictScalars C = IntermediateField.adjoin C t := by
    dsimp [L, K]
    rw [IntermediateField.adjoin_adjoin_left]
    congr 1
    rw [Set.union_comm, Set.singleton_union, hts]
  have halg : Algebra.IsAlgebraic L E := by
    change Algebra.IsAlgebraic (L.restrictScalars C) E
    rw [hL]
    have hh := ht.isAlgebraic_field
    have heq : Set.range ((↑) : t → E) = t := Subtype.range_coe
    rw [heq] at hh
    exact hh
  let : Algebra.IsAlgebraic L E := halg
  let : IsScalarTower C L E := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  let : Algebra.EssFiniteType L E := Algebra.EssFiniteType.of_comp C L E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end PiExponent

end

end OAI

end Source011_001

-- Source: OAI.NumberTheory.PiExponent.Analysis.AlgebraicLogarithmicObstruction
section Source011_002


namespace OAI

noncomputable section

namespace PiExponent

open KaehlerDifferential
open scoped TensorProduct Polynomial nonZeroDivisors IntermediateField

def extendDerivation
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T]
    (d : Derivation R S S) : Derivation R T T :=
  ((LinearMap.liftBaseChange T ((Algebra.linearMap S T).comp d.liftKaehlerDifferential)).comp
    (tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap).compDer (D R T)

theorem extendDerivation_algebraMap
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T]
    (d : Derivation R S S) (s : S) :
    extendDerivation (T := T) d (algebraMap S T s) = algebraMap S T (d s) := by
  simp -congrConsts [extendDerivation, LinearMap.compDer,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Derivation.liftKaehlerDifferential_comp_D]

def ratFuncDerivative {K : Type*} [Field K] : Derivation K (RatFunc K) (RatFunc K) := by
  letI : Algebra.FormallyEtale K[X] (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (K[X]⁰)
  exact extendDerivation Polynomial.derivative'

@[simp]
theorem ratFuncDerivative_X {K : Type*} [Field K] :
    ratFuncDerivative (RatFunc.X : RatFunc K) = 1 := by
  let : Algebra.FormallyEtale K[X] (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (K[X]⁰)
  change extendDerivation Polynomial.derivative' (RatFunc.X : RatFunc K) = 1
  rw [← RatFunc.algebraMap_X, extendDerivation_algebraMap]
  simp -congrConsts [Polynomial.derivative']

theorem finite_extension_no_logarithmic_differential
    {K E : Type*} [Field K] [CharZero K] [Field E]
    [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] (x : E) :
    D K E x ≠ (algebraMap (RatFunc K) E RatFunc.X)⁻¹ •
      D K E (algebraMap (RatFunc K) E RatFunc.X) := by
  let : Algebra.FormallyEtale (RatFunc K) E :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc K) E
  let delta : Derivation K E E := extendDerivation ratFuncDerivative
  have hcompat (a : RatFunc K) :
      delta (algebraMap (RatFunc K) E a) =
        algebraMap (RatFunc K) E (ratFuncDerivative a) :=
    extendDerivation_algebraMap ratFuncDerivative a
  intro heq
  have hd := congrArg delta.liftKaehlerDifferential heq
  simp -congrConsts only [Derivation.liftKaehlerDifferential_comp_D, map_smul, hcompat,
    ratFuncDerivative_X, map_one, smul_eq_mul, mul_one] at hd
  apply finite_extension_derivation_ne_simple_pole ratFuncDerivative delta
    ratFuncDerivative_X hcompat x (c := (1 : K)) one_ne_zero
  simpa -congrConsts only [map_div₀, map_one, one_div, map_inv₀] using hd

theorem adjoin_finite_no_logarithmic_differential
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    (y : E) (hy : Transcendental K y) [FiniteDimensional K⟮y⟯ E] (x : E) :
    D K E x ≠ y⁻¹ • D K E y := by
  let F := K⟮y⟯
  let e : RatFunc K ≃ₐ[K] F := RatFunc.algEquivOfTranscendental y hy
  let : Algebra (RatFunc K) F := e.toRingHom.toAlgebra
  let : Algebra (RatFunc K) E :=
    ((algebraMap F E).comp e.toRingHom).toAlgebra
  let : IsScalarTower (RatFunc K) F E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K E a = algebraMap F E (e (algebraMap K (RatFunc K) a))
    rw [e.commutes]
    exact IsScalarTower.algebraMap_apply K F E a
  have : Module.Finite (RatFunc K) F :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc K) F) e.surjective
  have : Module.Finite (RatFunc K) E := Module.Finite.trans F E
  have hX : algebraMap (RatFunc K) E RatFunc.X = y := by
    change ((RatFunc.algEquivOfTranscendental y hy) RatFunc.X : E) = y
    exact RatFunc.algEquivOfTranscendental_X y hy
  simpa -congrConsts only [hX] using finite_extension_no_logarithmic_differential (K := K) x

theorem logarithmic_differential_base_change
    {C K E : Type*} [Field C] [Field K] [Field E]
    [Algebra C K] [Algebra C E] [Algebra K E] [IsScalarTower C K E]
    {x y : E} (h : D C E x = y⁻¹ • D C E y) :
    D K E x = y⁻¹ • D K E y := by
  have hm := congrArg (KaehlerDifferential.map C K E E) h
  simpa -congrConsts only [map_D, map_smul, Algebra.algebraMap_self, RingHom.id_apply] using hm

theorem no_logarithmic_differential_over_intermediateField
    {C E : Type*} [Field C] [CharZero C] [Field E] [Algebra C E]
    (K : IntermediateField C E) (y : E) (hy : Transcendental K y)
    [FiniteDimensional K⟮y⟯ E] (x : E) :
    D C E x ≠ y⁻¹ • D C E y := by
  intro h
  exact adjoin_finite_no_logarithmic_differential y hy x
    (logarithmic_differential_base_change (K := K) h)

theorem isAlgebraic_of_logarithmic_differential
    {C E : Type*} [Field C] [CharZero C] [Field E] [Algebra C E]
    [Algebra.EssFiniteType C E] (x y : E)
    (h : D C E x = y⁻¹ • D C E y) : IsAlgebraic C y := by
  by_contra hy
  obtain ⟨K, hKy, hfinite⟩ := exists_intermediateField_finite_over_simple C E hy
  have : FiniteDimensional K⟮y⟯ E := hfinite
  exact no_logarithmic_differential_over_intermediateField K y hKy x h

theorem constant_of_logarithmic_differential
    {C E : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field E] [Algebra C E]
    [Algebra.EssFiniteType C E] (x y : E)
    (h : D C E x = y⁻¹ • D C E y) : ∃ c : C, algebraMap C E c = y := by
  have hy := isAlgebraic_of_logarithmic_differential x y h
  have hmem : y ∈ algebraicClosure C E := mem_algebraicClosure_iff.mpr hy
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C E)] at hmem
  exact IntermediateField.mem_bot.mp hmem

end PiExponent

end

end OAI

end Source011_002

-- Source: OAI.NumberTheory.PiExponent.Jets.DifferentialConstant
section Source011_003


namespace OAI

namespace PiExponent

open KaehlerDifferential

theorem isAlgebraic_of_differential_eq_zero
    {C E : Type*} [Field C] [CharZero C] [Field E] [Algebra C E]
    [Algebra.EssFiniteType C E] (x : E) (hx : D C E x = 0) : IsAlgebraic C x :=
  isAlgebraic_of_logarithmic_differential (0 : E) x (by simp -congrConsts [hx])

theorem constant_of_differential_eq_zero
    {C E : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field E] [Algebra C E]
    [Algebra.EssFiniteType C E] (x : E) (hx : D C E x = 0) :
    ∃ c : C, algebraMap C E c = x :=
  constant_of_logarithmic_differential (0 : E) x (by simp -congrConsts [hx])

end PiExponent

end OAI

end Source011_003

-- Source: OAI.NumberTheory.PiExponent.Jets.NormalBasisRigidity
section Source011_004


namespace OAI

noncomputable section

namespace PiExponent.NormalBasisRigidity

open Set Submodule Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def IsNormalBasis (v : ι → V) (A : Finset ι) : Prop :=
  LinearIndepOn K v (A : Set ι) ∧ span K (v '' (A : Set ι)) = ⊤

lemma exists_normalBasis_subset [Fintype ι] (v : ι → V) (S : Set ι)
    (hS : span K (v '' S) = ⊤) :
    ∃ A : Finset ι, (A : Set ι) ⊆ S ∧ IsNormalBasis (K := K) v A := by
  classical
  let h := linearIndepOn_empty K v
  let A := h.extend (Set.empty_subset S)
  refine ⟨A.toFinset, ?_, ?_, ?_⟩
  · simpa -congrConsts only [Set.coe_toFinset] using h.extend_subset (Set.empty_subset S)
  · simpa -congrConsts only [Set.coe_toFinset] using h.linearIndepOn_extend (Set.empty_subset S)
  · simpa -congrConsts only [Set.coe_toFinset, A] using
      (h.span_image_extend_eq_span_image (Set.empty_subset S)).trans hS

lemma exists_normalBasis_containing [Fintype ι] (v : ι → V)
    (hv : span K (Set.range v) = ⊤) (i : ι) (hi : v i ≠ 0) :
    ∃ A : Finset ι, i ∈ A ∧ IsNormalBasis (K := K) v A := by
  classical
  have h : LinearIndepOn K v ({i} : Set ι) := by
    exact LinearIndepOn.singleton hi
  let A := h.extend (Set.subset_univ _)
  refine ⟨A.toFinset, ?_, ?_, ?_⟩
  · exact Set.mem_toFinset.mpr (h.subset_extend (Set.subset_univ _) (Set.mem_singleton i))
  · simpa -congrConsts only [Set.coe_toFinset] using h.linearIndepOn_extend (Set.subset_univ _)
  · simpa -congrConsts only [Set.coe_toFinset, Set.image_univ, A] using
      (h.span_image_extend_eq_span_image (Set.subset_univ _)).trans (by simpa -congrConsts using hv)

lemma IsNormalBasis.ne_zero [DecidableEq ι] {v : ι → V} {A : Finset ι}
    (hA : IsNormalBasis (K := K) v A) {i : ι} (hi : i ∈ A) : v i ≠ 0 :=
  hA.1.ne_zero hi

lemma exists_normalBasis_omitting [Fintype ι] (v : ι → V) (i : ι)
    (h : span K (v '' {j | j ≠ i}) = ⊤) :
    ∃ A : Finset ι, i ∉ A ∧ IsNormalBasis (K := K) v A := by
  obtain ⟨A, hA, hB⟩ := exists_normalBasis_subset v {j | j ≠ i} h
  exact ⟨A, fun hi => hA hi rfl, hB⟩

lemma mandatory_not_mem_span [Fintype ι] (v : ι → V)
    (hv : span K (Set.range v) = ⊤) (i : ι)
    (hi : ∀ A, IsNormalBasis (K := K) v A → i ∈ A) :
    v i ∉ span K (v '' {j | j ≠ i}) := by
  intro hmem
  have hspan : span K (v '' {j | j ≠ i}) = ⊤ := by
    apply top_unique
    rw [← hv]
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      exact hmem
    · exact subset_span ⟨j, hj, rfl⟩
  obtain ⟨A, hAi, hA⟩ := exists_normalBasis_omitting v i hspan
  exact hAi (hi A hA)

lemma IsNormalBasis.card_eq {v : ι → V} {A : Finset ι}
    (hA : IsNormalBasis (K := K) v A) : A.card = Module.finrank K V := by
  classical
  have hli : LinearIndependent K (fun i : A => v i) := hA.1
  let b : Basis A K V := Basis.mk hli (by
    have hr : Set.range (fun i : A => v i) = v '' (A : Set ι) := by
      ext x
      simp -congrConsts
    rw [hr, hA.2])
  exact (Module.finrank_eq_card_finset_basis b).symm

variable {W : Type*} [AddCommGroup W] [Module K W]

lemma mandatory_coordinate_eq_zero [Fintype ι] (b : Basis ι K V) (q : V →ₗ[K] W)
    (hq : span K (Set.range (fun j => q (b j))) = ⊤) (i : ι)
    (hi : ∀ A, IsNormalBasis (K := K) (fun j => q (b j)) A → i ∈ A)
    (t : V) (ht : q t = 0) : b.repr t i = 0 := by
  classical
  by_contra hti
  let S : Submodule K W := span K ((fun j => q (b j)) '' {j | j ≠ i})
  have hsum : (∑ j ∈ Finset.univ.erase i, b.repr t j • q (b j)) ∈ S := by
    apply S.sum_mem
    intro j hj
    exact S.smul_mem _ (subset_span ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩)
  have hall : (∑ j, b.repr t j • q (b j)) = 0 := by
    calc
      _ = q (∑ j, b.repr t j • b j) := by simp -congrConsts only [map_sum, map_smul]
      _ = 0 := by rw [b.sum_repr, ht]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hall
  have hterm : b.repr t i • q (b i) ∈ S := by
    have heq : b.repr t i • q (b i) = -(∑ j ∈ Finset.univ.erase i,
        b.repr t j • q (b j)) := eq_neg_of_add_eq_zero_left (by simpa -congrConsts only [add_comm] using hall)
    rw [heq]
    exact S.neg_mem hsum
  exact mandatory_not_mem_span (fun j => q (b j)) hq i hi
    ((S.smul_mem_iff hti).mp hterm)

lemma largest_nontangent_mandatory {m : ℕ}
    (u v : Fin (m + 1) → V) (hu : span K (Set.range u) = ⊤)
    (hvu : ∀ i, i ≠ 0 → v i = u i)
    (hexclude : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := K) u A → IsNormalBasis (K := K) v B →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False)
    (i : Fin (m + 1)) (hi0 : i ≠ 0) (hi : u i ≠ 0)
    (hlarge : ∀ j, i < j → u j = 0)
    (B : Finset (Fin (m + 1))) (hB : IsNormalBasis (K := K) v B) : i ∈ B := by
  classical
  obtain ⟨A, hiA, hA⟩ := exists_normalBasis_containing u hu i hi
  by_contra hiB
  apply hexclude A B hA hB i hi0 hiA hiB
  intro j hj
  have hj0 : j ≠ 0 := by
    intro h
    subst j
    exact (not_lt_of_ge (Fin.zero_le _)) hj
  have hjA : j ∉ A := fun h => hA.ne_zero h (hlarge j hj)
  have hjB : j ∉ B := fun h => hB.ne_zero h ((hvu j hj0).trans (hlarge j hj))
  simp -congrConsts only [hjA, hjB]

lemma weighted_normalBasis_exclusion {m : ℕ}
    (u v : Fin (m + 1) → V) (w cost : Fin (m + 1) → ℝ) (C : ℝ)
    (hcomparison : ∀ A B, IsNormalBasis (K := K) u A →
      IsNormalBasis (K := K) v B → (∏ j ∈ A, w j) ≤ C * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      C * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j)
    (A B : Finset (Fin (m + 1)))
    (hA : IsNormalBasis (K := K) u A) (hB : IsNormalBasis (K := K) v B)
    (i : Fin (m + 1)) (hi0 : i ≠ 0) (hiA : i ∈ A) (hiB : i ∉ B)
    (hlarge : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) : False := by
  exact (not_lt_of_ge (hcomparison A B hA hB))
    (hseparated A B (hA.card_eq.trans hB.card_eq.symm) i hi0 hiA hiB hlarge)

lemma normalBasis_unique_of_discrepancy_excluded [LinearOrder ι]
    (v : ι → V)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := K) v A → IsNormalBasis (K := K) v B →
      ∀ i, i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False)
    (A B : Finset ι) (hA : IsNormalBasis (K := K) v A)
    (hB : IsNormalBasis (K := K) v B) : A = B := by
  classical
  by_contra hne
  let S := (A \ B) ∪ (B \ A)
  have hS : S.Nonempty := by
    by_contra he
    have he' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    apply hne
    apply Finset.ext
    intro i
    constructor
    · intro hi
      by_contra hn
      have : i ∈ S := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hn⟩)
      simp -congrConsts [he'] at this
    · intro hi
      by_contra hn
      have : i ∈ S := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hn⟩)
      simp -congrConsts [he'] at this
  let i := S.max' hS
  have hiS : i ∈ S := Finset.max'_mem _ _
  have hlarge : ∀ j, i < j → (j ∈ A ↔ j ∈ B) := by
    intro j hj
    have hjS : j ∉ S := fun h => (not_lt_of_ge (Finset.le_max' _ _ h)) hj
    constructor
    · intro hja
      by_contra hjb
      exact hjS (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hja, hjb⟩))
    · intro hjb
      by_contra hja
      exact hjS (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjb, hja⟩))
  rcases Finset.mem_union.mp hiS with hi | hi
  · exact hexclude A B hA hB i (Finset.mem_sdiff.mp hi).1
      (Finset.mem_sdiff.mp hi).2 hlarge
  · exact hexclude B A hB hA i (Finset.mem_sdiff.mp hi).1
      (Finset.mem_sdiff.mp hi).2 (fun j hj => (hlarge j hj).symm)

end PiExponent.NormalBasisRigidity

end

end OAI

end Source011_004

-- Source: OAI.NumberTheory.PiExponent.Jets.NormalFrameBasis
section Source011_005


namespace OAI

noncomputable section
namespace PiExponent.NormalBasisRigidity
open Module

variable {K : Type*} [Field K] (m : ℕ) (y : K) (hy : y ≠ 0)

def frameEquiv : (Fin (m + 1) → K) ≃ₗ[K] (Fin (m + 1) → K) where
  toFun c := Fin.cases (y * c 0) (fun i => c i.succ + c 0)
  invFun t := Fin.cases (t 0 / y) (fun i => t i.succ - t 0 / y)
  left_inv c := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp -congrConsts [hy]
    · simp -congrConsts [hy]
  right_inv t := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change y * (t 0 / y) = t 0
      field_simp
    · simp -congrConsts
  map_add' c d := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp -congrConsts [mul_add]
    · simp -congrConsts only [Pi.add_apply, Fin.cases_succ]
      ring
  map_smul' a c := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp -congrConsts only [Pi.smul_apply, Fin.cases_zero, smul_eq_mul, RingHom.id_apply]
      ring
    · simp -congrConsts [mul_add]

def frameBasis : Basis (Fin (m + 1)) K (Fin (m + 1) → K) :=
  (Pi.basisFun K _).map (frameEquiv m y hy)

@[simp] lemma frameBasis_repr_zero (t : Fin (m + 1) → K) :
    (frameBasis m y hy).repr t 0 = t 0 / y := by
  change (Pi.basisFun K _).repr ((frameEquiv m y hy).symm t) 0 = _
  rw [Pi.basisFun_repr]
  rfl

@[simp] lemma frameBasis_repr_succ (t : Fin (m + 1) → K) (i : Fin m) :
    (frameBasis m y hy).repr t i.succ = t i.succ - t 0 / y := by
  change (Pi.basisFun K _).repr ((frameEquiv m y hy).symm t) i.succ = _
  rw [Pi.basisFun_repr]
  rfl

@[simp] lemma frameBasis_succ (i : Fin m) :
    frameBasis m y hy i.succ = Pi.basisFun K _ i.succ := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp -congrConsts [frameBasis, frameEquiv, Pi.basisFun_apply]
  · simp -congrConsts [frameBasis, frameEquiv, Pi.basisFun_apply, Pi.single_apply]

@[simp] lemma frameBasis_zero_zero : frameBasis m y hy 0 0 = y := by
  simp -congrConsts [frameBasis, frameEquiv, Pi.basisFun_apply]

@[simp] lemma frameBasis_zero_succ (i : Fin m) : frameBasis m y hy 0 i.succ = 1 := by
  simp -congrConsts [frameBasis, frameEquiv, Pi.basisFun_apply]

variable {V : Type*} [AddCommGroup V] [Module K V]

lemma mandatory_logarithmic_differential (q : (Fin (m + 1) → K) →ₗ[K] V)
    (hq : Submodule.span K (Set.range (fun j => q (frameBasis m y hy j))) = ⊤)
    (i : Fin m)
    (hi : ∀ A, IsNormalBasis (K := K) (fun j => q (frameBasis m y hy j)) A → i.succ ∈ A)
    (t : Fin (m + 1) → K) (ht : q t = 0) : t i.succ = t 0 / y := by
  have h := mandatory_coordinate_eq_zero (frameBasis m y hy) q hq i.succ hi t ht
  rw [frameBasis_repr_succ] at h
  exact sub_eq_zero.mp h

lemma span_mapped_basis_eq_top {ι U : Type*} [Fintype ι]
    [AddCommGroup U] [Module K U] (b : Basis ι K U) (q : U →ₗ[K] V)
    (hq : Function.Surjective q) :
    Submodule.span K (Set.range (fun j => q (b j))) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := hq x
  rw [← b.sum_repr t, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem normal_basis_differential_dichotomy
    (q : (Fin (m + 1) → K) →ₗ[K] V) (hq : Function.Surjective q) (hq0 : q ≠ 0)
    (hexclude : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := K) (fun j => q (Pi.basisFun K _ j)) A →
      IsNormalBasis (K := K) (fun j => q (frameBasis m y hy j)) B →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    (∀ t, q t = 0 → t 0 = 0) ∨
      ∃ i : Fin m, ∀ t, q t = 0 → t i.succ = t 0 / y := by
  classical
  let b := Pi.basisFun K (Fin (m + 1))
  let S := Finset.univ.filter (fun i : Fin (m + 1) => i ≠ 0 ∧ q (b i) ≠ 0)
  by_cases hS : S.Nonempty
  · let i := S.max' hS
    have hiS : i ∈ S := Finset.max'_mem _ _
    have hi := (Finset.mem_filter.mp hiS).2
    have hlarge : ∀ j, i < j → q (b j) = 0 := by
      intro j hj
      by_contra hjq
      have hj0 : j ≠ 0 := by
        intro hz
        subst j
        exact (not_lt_of_ge (Fin.zero_le _)) hj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hjq⟩
      exact (not_lt_of_ge (Finset.le_max' _ _ hjS)) hj
    have hvu : ∀ j : Fin (m + 1), j ≠ 0 → q (frameBasis m y hy j) = q (b j) := by
      intro j
      refine Fin.cases ?_ (fun k _ => ?_) j
      · intro hz
        exact (hz rfl).elim
      · rw [frameBasis_succ]
    have hmand : ∀ B, IsNormalBasis (K := K) (fun j => q (frameBasis m y hy j)) B → i ∈ B :=
      largest_nontangent_mandatory (fun j => q (b j))
        (fun j => q (frameBasis m y hy j)) (span_mapped_basis_eq_top b q hq)
        hvu hexclude i hi.1 hi.2 hlarge
    rcases Fin.eq_zero_or_eq_succ i with hz | ⟨j, hj⟩
    · exact (hi.1 hz).elim
    · right
      refine ⟨j, ?_⟩
      intro t ht
      apply mandatory_logarithmic_differential m y hy q
        (span_mapped_basis_eq_top (frameBasis m y hy) q hq) j ?_ t ht
      intro B hB
      rw [← hj]
      exact hmand B hB
  · have hpos : ∀ j : Fin m, q (b j.succ) = 0 := by
      intro j
      by_contra hj
      exact hS ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero _, hj⟩⟩
    have he0 : q (b 0) ≠ 0 := by
      intro he
      apply hq0
      apply b.ext
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact he
      · exact hpos k
    have hqform (t : Fin (m + 1) → K) : q t = t 0 • q (b 0) := by
      calc
        q t = q (∑ j, b.repr t j • b j) := congrArg q (b.sum_repr t).symm
        _ = ∑ j, b.repr t j • q (b j) := by simp -congrConsts only [map_sum, map_smul]
        _ = t 0 • q (b 0) := by
          rw [Fin.sum_univ_succ]
          simp -congrConsts only [hpos, smul_zero, Finset.sum_const_zero, add_zero]
          simp -congrConsts only [b, Pi.basisFun_repr]
    left
    intro t ht
    rw [hqform] at ht
    exact (smul_eq_zero.mp ht).resolve_right he0

end PiExponent.NormalBasisRigidity

end

end OAI

end Source011_005

-- Source: OAI.NumberTheory.PiExponent.Jets.PolynomialTangentDifferential
section Source011_006


namespace OAI

noncomputable section

namespace PiExponent

open MvPolynomial KaehlerDifferential

section PolynomialMap
variable {C E ι : Type*} [Field C] [Field E] [Algebra C E] [Fintype ι]

theorem derivation_polynomial_map (φ : MvPolynomial ι C →ₐ[C] E)
    (d : Derivation C E E) (p : MvPolynomial ι C) :
    d (φ p) = ∑ i, φ (pderiv i p) * d (φ (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp -congrConsts
  | add p q hp hq => simp -congrConsts [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp -congrConsts only [map_mul, Derivation.leibniz, smul_eq_mul, hp,
      map_add, pderiv_X, Finset.sum_add_distrib, add_mul, mul_assoc]
    simp -congrConsts only [← Finset.mul_sum]
    simp -congrConsts [Pi.single_apply, mul_comm]

def polynomialJacobian (φ : MvPolynomial ι C →ₐ[C] E)
    (Q : Ideal (MvPolynomial ι C)) : (ι → E) →ₗ[E] (Q → E) where
  toFun t p := ∑ i, φ (pderiv i p.1) * t i
  map_add' t u := by ext p; simp -congrConsts [mul_add, Finset.sum_add_distrib]
  map_smul' a t := by ext p; simp -congrConsts [Finset.mul_sum, mul_left_comm]

def polynomialTangent (φ : MvPolynomial ι C →ₐ[C] E)
    (Q : Ideal (MvPolynomial ι C)) : Submodule E (ι → E) :=
  LinearMap.ker (polynomialJacobian φ Q)

abbrev PolynomialNormal (φ : MvPolynomial ι C →ₐ[C] E)
    (Q : Ideal (MvPolynomial ι C)) := (ι → E) ⧸ polynomialTangent φ Q

theorem derivation_mem_polynomialTangent (φ : MvPolynomial ι C →ₐ[C] E)
    (Q : Ideal (MvPolynomial ι C)) (hQ : ∀ p ∈ Q, φ p = 0)
    (d : Derivation C E E) :
    (fun i => d (φ (X i))) ∈ polynomialTangent φ Q := by
  change polynomialJacobian φ Q (fun i => d (φ (X i))) = 0
  ext p
  change (∑ i, φ (pderiv i p.1) * d (φ (X i))) = 0
  rw [← derivation_polynomial_map, hQ p.1 p.2, map_zero]

theorem differential_relation_of_polynomialTangent
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hQ : ∀ p ∈ Q, φ p = 0) (a : ι → E)
    (h : ∀ t ∈ polynomialTangent φ Q, ∑ i, a i * t i = 0) :
    (∑ i, a i • D C E (φ (X i))) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff E _).mp
  intro l
  let d : Derivation C E E := l.compDer (D C E)
  have hd := h (fun i => d (φ (X i))) (derivation_mem_polynomialTangent φ Q hQ d)
  change (∑ i, a i * l (D C E (φ (X i)))) = 0 at hd
  simpa -congrConsts only [map_sum, map_smul, smul_eq_mul] using hd

theorem logarithmic_differential_of_polynomialTangent
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hQ : ∀ p ∈ Q, φ p = 0) (i j : ι)
    (h : ∀ t ∈ polynomialTangent φ Q, t i = t j / φ (X j)) :
    D C E (φ (X i)) = (φ (X j))⁻¹ • D C E (φ (X j)) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff E _).mp
  intro l
  let d : Derivation C E E := l.compDer (D C E)
  have hd := h (fun i => d (φ (X i))) (derivation_mem_polynomialTangent φ Q hQ d)
  change l (D C E (φ (X i))) = l (D C E (φ (X j))) / φ (X j) at hd
  simpa -congrConsts only [map_sub, map_smul, smul_eq_mul, div_eq_mul_inv,
    sub_eq_zero, mul_comm] using hd

theorem differential_eq_zero_of_polynomialTangent
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hQ : ∀ p ∈ Q, φ p = 0) (i : ι)
    (h : ∀ t ∈ polynomialTangent φ Q, t i = 0) :
    D C E (φ (X i)) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff E _).mp
  intro l
  let d : Derivation C E E := l.compDer (D C E)
  exact h (fun i => d (φ (X i))) (derivation_mem_polynomialTangent φ Q hQ d)

theorem polynomialNormal_span
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (b : Module.Basis ι E (ι → E)) :
    Submodule.span E (Set.range (fun i => (polynomialTangent φ Q).mkQ (b i))) = ⊤ := by
  rw [Set.range_comp', ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)

end PolynomialMap

variable {C ι : Type*} [Field C] [Fintype ι]

abbrev PolynomialResidueField (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] :=
  FractionRing (MvPolynomial ι C ⧸ Q)

def polynomialResidueMap (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] :
    MvPolynomial ι C →ₐ[C] PolynomialResidueField Q :=
  (IsScalarTower.toAlgHom C (MvPolynomial ι C ⧸ Q) (PolynomialResidueField Q)).comp
    (Ideal.Quotient.mkₐ C Q)

omit [Fintype ι] in

theorem polynomialResidueMap_eq_zero (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (p : MvPolynomial ι C) (hp : p ∈ Q) : polynomialResidueMap Q p = 0 := by
  change algebraMap (MvPolynomial ι C ⧸ Q) (PolynomialResidueField Q)
    (Ideal.Quotient.mk Q p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

omit [Fintype ι] in

theorem polynomialResidueMap_eq_zero_iff (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (p : MvPolynomial ι C) : polynomialResidueMap Q p = 0 ↔ p ∈ Q := by
  constructor
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (MvPolynomial ι C ⧸ Q) (PolynomialResidueField Q)
    change algebraMap (MvPolynomial ι C ⧸ Q) (PolynomialResidueField Q)
      (Ideal.Quotient.mk Q p) = 0 at h
    simpa -congrConsts only [map_zero] using h
  · exact polynomialResidueMap_eq_zero Q p

omit [Fintype ι] in

theorem coordinate_sub_constant_mem_prime
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] (j : ι) (c : C)
    (h : algebraMap C (PolynomialResidueField Q) c = polynomialResidueMap Q (X j)) :
    X j - MvPolynomial.C c ∈ Q := by
  apply (polynomialResidueMap_eq_zero_iff Q _).mp
  simp -congrConsts only [map_sub, MvPolynomial.algHom_C, h, sub_self]

theorem polynomialResidueField_essFiniteType (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] :
    Algebra.EssFiniteType C (PolynomialResidueField Q) := by infer_instance

theorem constant_of_prime_polynomialTangent
    [CharZero C] [IsAlgClosed C] (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (i j : ι)
    (h : ∀ t ∈ polynomialTangent (polynomialResidueMap Q) Q,
      t i = t j / polynomialResidueMap Q (X j)) :
    ∃ c : C, algebraMap C (PolynomialResidueField Q) c = polynomialResidueMap Q (X j) := by
  have : Algebra.EssFiniteType C (PolynomialResidueField Q) :=
    polynomialResidueField_essFiniteType Q
  exact constant_of_logarithmic_differential _ _
    (logarithmic_differential_of_polynomialTangent (polynomialResidueMap Q) Q
      (polynomialResidueMap_eq_zero Q) i j h)

end PiExponent

end

end OAI

end Source011_006

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialNormalNonzero
section Source011_007


namespace OAI

namespace PiExponent

open MvPolynomial

theorem totalDegree_pderiv_lt_of_ne_zero
    {C ι : Type*} [CommSemiring C] (p : MvPolynomial ι C) (i : ι)
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hshift (d : ι →₀ ℕ) (hd : d ∈ (pderiv i p).support) :
      d + Finsupp.single i 1 ∈ p.support := by
    apply mem_support_iff.mpr
    intro hz
    have hh := mem_support_iff.mp hd
    apply hh
    rw [coeff_pderiv, hz, zero_mul]
  have hdegree (d : ι →₀ ℕ) (hd : d ∈ (pderiv i p).support) :
      d.sum (fun _ e => e) < p.totalDegree := by
    have hh := le_totalDegree (hshift d hd)
    have he : (d + Finsupp.single i 1).sum (fun _ e => e) =
        d.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index']
      · simp -congrConsts
      · intro; rfl
      · intros; rfl
    rw [he] at hh
    omega
  have hpos : 0 < p.totalDegree := by
    obtain ⟨d, hd⟩ := (MvPolynomial.support_nonempty.mpr hp)
    exact (Nat.zero_le _).trans_lt (hdegree d hd)
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
  exact hdegree

theorem eq_constant_of_pderiv_eq_zero
    {C ι : Type*} [Field C] [CharZero C] (p : MvPolynomial ι C)
    (hp : ∀ i, pderiv i p = 0) : p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp -congrConsts
  · have hex : ∃ i, d i ≠ 0 := by
      by_contra! hh
      exact hd (by ext i; exact hh i)
    obtain ⟨i, hi⟩ := hex
    have he : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
      Finsupp.sub_add_single_one_cancel hi
    have hh := congrArg (fun q : MvPolynomial ι C =>
      q.coeff (d - Finsupp.single i 1)) (hp i)
    rw [coeff_pderiv, he] at hh
    simp -congrConsts only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hh
    have hfactor : (((d i - 1 : ℕ) : C) + 1) ≠ 0 := by
      simpa -congrConsts only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d i - 1)) :
          (((d i - 1 + 1 : ℕ) : C)) ≠ 0)
    have hc : p.coeff d = 0 := (mul_eq_zero.mp hh).resolve_right hfactor
    simpa -congrConsts [coeff_C, Ne.symm hd] using hc

theorem ideal_eq_bot_of_pderiv_stable
    {C ι : Type*} [Field C] [CharZero C] (Q : Ideal (MvPolynomial ι C))
    (hproper : Q ≠ ⊤) (hstable : ∀ p ∈ Q, ∀ i, pderiv i p ∈ Q) : Q = ⊥ := by
  have hall : ∀ n : ℕ, ∀ p : MvPolynomial ι C,
      p.totalDegree = n → p ∈ Q → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hdegree hp
      have hderiv : ∀ i, pderiv i p = 0 := by
        intro i
        by_contra hn
        have hlt := totalDegree_pderiv_lt_of_ne_zero p i hn
        rw [hdegree] at hlt
        exact hn (ih _ hlt _ rfl (hstable p hp i))
      have hc := eq_constant_of_pderiv_eq_zero p hderiv
      have hcoeff : p.coeff 0 = 0 := by
        by_contra hne
        have hunit : IsUnit (MvPolynomial.C (p.coeff 0) : MvPolynomial ι C) :=
          (isUnit_iff_ne_zero.mpr hne).map (MvPolynomial.C : C →+* MvPolynomial ι C)
        have hmem : MvPolynomial.C (p.coeff 0) ∈ Q := by rw [← hc]; exact hp
        exact hproper (Q.eq_top_of_isUnit_mem hmem hunit)
      simpa -congrConsts [hcoeff] using hc
  apply le_antisymm
  · intro p hp
    exact Ideal.mem_bot.mpr (hall p.totalDegree p rfl hp)
  · exact bot_le

theorem polynomialPrimeNormal_mkQ_ne_zero
    {C ι : Type*} [Field C] [CharZero C] [Fintype ι]
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (polynomialTangent (polynomialResidueMap Q) Q).mkQ ≠ 0 := by
  classical
  intro hzero
  have htop : polynomialTangent (polynomialResidueMap Q) Q = ⊤ := by
    rw [← Submodule.ker_mkQ (polynomialTangent (polynomialResidueMap Q) Q),
      hzero, LinearMap.ker_zero]
  apply hQ
  apply ideal_eq_bot_of_pderiv_stable Q (Ideal.IsPrime.ne_top inferInstance)
  intro p hp i
  apply (polynomialResidueMap_eq_zero_iff Q _).mp
  have ht : (Pi.single i 1 : ι → PolynomialResidueField Q) ∈
      polynomialTangent (polynomialResidueMap Q) Q := by
    rw [htop]
    trivial
  change polynomialJacobian (polynomialResidueMap Q) Q (Pi.single i 1) = 0 at ht
  have hh := congrFun ht ⟨p, hp⟩
  simpa -congrConsts [polynomialJacobian, Pi.single_apply] using hh

end PiExponent

end OAI

end Source011_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeNormalRigidity
section Source011_008


namespace OAI

noncomputable section

namespace PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C : Type*} [Field C] [CharZero C] [IsAlgClosed C] {m : ℕ}

abbrev primeNormalProjection (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime] :=
  (polynomialTangent (polynomialResidueMap Q) Q).mkQ

noncomputable def primeCoordinateNormals
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime] :
    Fin (m + 1) → PolynomialNormal (polynomialResidueMap Q) Q :=
  fun i => primeNormalProjection Q (Pi.basisFun (PolynomialResidueField Q) _ i)

noncomputable def primeLogarithmicNormals
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hy : polynomialResidueMap Q (X (0 : Fin (m + 1))) ≠ 0) :
    Fin (m + 1) → PolynomialNormal (polynomialResidueMap Q) Q :=
  fun i => primeNormalProjection Q
    (frameBasis m (polynomialResidueMap Q (X 0)) hy i)

theorem zeroth_coordinate_constant_of_normal_separation
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hy : polynomialResidueMap Q (X (0 : Fin (m + 1))) ≠ 0)
    (hq : primeNormalProjection Q ≠ 0)
    (hexclude : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := PolynomialResidueField Q) (primeCoordinateNormals Q) A →
      IsNormalBasis (K := PolynomialResidueField Q) (primeLogarithmicNormals Q hy) B →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  let φ := polynomialResidueMap Q
  let q := primeNormalProjection Q
  have : Algebra.EssFiniteType C (PolynomialResidueField Q) :=
    polynomialResidueField_essFiniteType Q
  have hd := normal_basis_differential_dichotomy m (φ (X 0)) hy q
    (Submodule.mkQ_surjective _) hq hexclude
  rcases hd with hzero | ⟨i, hlog⟩
  · have hD : KaehlerDifferential.D C (PolynomialResidueField Q) (φ (X 0)) = 0 :=
      differential_eq_zero_of_polynomialTangent φ Q
        (polynomialResidueMap_eq_zero Q) 0 (fun t ht =>
          hzero t ((Submodule.Quotient.mk_eq_zero _).mpr ht))
    obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X 0)) hD
    exact ⟨c, coordinate_sub_constant_mem_prime Q 0 c hc⟩
  · obtain ⟨c, hc⟩ := constant_of_prime_polynomialTangent Q i.succ 0
      (fun t ht => hlog t ((Submodule.Quotient.mk_eq_zero _).mpr ht))
    exact ⟨c, coordinate_sub_constant_mem_prime Q 0 c hc⟩

theorem zeroth_coordinate_constant_of_normal_weight_comparison
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hy : polynomialResidueMap Q (X (0 : Fin (m + 1))) ≠ 0)
    (hq : primeNormalProjection Q ≠ 0)
    (w cost : Fin (m + 1) → ℝ) (M : ℝ)
    (hcomparison : ∀ A B,
      IsNormalBasis (K := PolynomialResidueField Q) (primeCoordinateNormals Q) A →
      IsNormalBasis (K := PolynomialResidueField Q) (primeLogarithmicNormals Q hy) B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  apply zeroth_coordinate_constant_of_normal_separation Q hy hq
  exact weighted_normalBasis_exclusion (primeCoordinateNormals Q)
    (primeLogarithmicNormals Q hy) w cost M hcomparison hseparated

theorem prime_component_constant_of_weight_comparison
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) [Q.IsPrime]
    (hQ : Q ≠ ⊥) (hy : X (0 : Fin (m + 1)) ∉ Q)
    (w cost : Fin (m + 1) → ℝ) (M : ℝ)
    (hcomparison : ∀ A B,
      IsNormalBasis (K := PolynomialResidueField Q) (primeCoordinateNormals Q) A →
      IsNormalBasis (K := PolynomialResidueField Q)
        (primeLogarithmicNormals Q (fun h => hy ((polynomialResidueMap_eq_zero_iff Q _).mp h))) B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset (Fin (m + 1)), A.card = B.card →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  exact zeroth_coordinate_constant_of_normal_weight_comparison Q
    (fun h => hy ((polynomialResidueMap_eq_zero_iff Q _).mp h))
    (polynomialPrimeNormal_mkQ_ne_zero Q hQ) w cost M hcomparison hseparated

omit [CharZero C] [IsAlgClosed C] in
theorem constant_coordinate_eq_one_of_center
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C)) (a : Fin (m + 1) → C)
    (ha : a 0 = 1) (hpoint : ∀ p ∈ Q, MvPolynomial.eval a p = 0)
    (hconstant : ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q) :
    X (0 : Fin (m + 1)) - 1 ∈ Q := by
  obtain ⟨c, hc⟩ := hconstant
  have he := hpoint _ hc
  simp -congrConsts only [eval_sub, eval_X, eval_C, ha, sub_eq_zero] at he
  simpa -congrConsts only [← he, map_one] using hc

end PiExponent

end

end OAI

end Source011_008

-- Source: OAI.NumberTheory.PiExponent.Approximation.FibreNormalRigidity
section Source011_009


namespace OAI

noncomputable section
namespace PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C ι : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
theorem coordinate_constant_of_unique_normal_basis
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (hq : (polynomialTangent (polynomialResidueMap Q) Q).mkQ ≠ 0)
    (hunique : ∀ A B : Finset ι,
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) A →
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) B → A = B) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  let φ := polynomialResidueMap Q
  let q := (polynomialTangent φ Q).mkQ
  let b := Pi.basisFun (PolynomialResidueField Q) ι
  have hex : ∃ i, q (b i) ≠ 0 := by
    by_contra! h
    apply hq
    exact b.ext h
  obtain ⟨i, hi⟩ := hex
  obtain ⟨A, hiA, hA⟩ := exists_normalBasis_containing (fun j => q (b j))
    (polynomialNormal_span φ Q b) i hi
  have hmand : ∀ B, IsNormalBasis (K := PolynomialResidueField Q) (fun j => q (b j)) B → i ∈ B := by
    intro B hB
    rw [← hunique A B hA hB]
    exact hiA
  have htangent : ∀ t ∈ polynomialTangent φ Q, t i = 0 := by
    intro t ht
    have hh := mandatory_coordinate_eq_zero b q (polynomialNormal_span φ Q b)
      i hmand t ((Submodule.Quotient.mk_eq_zero _).mpr ht)
    simpa -congrConsts only [b, Pi.basisFun_repr] using hh
  have hD := differential_eq_zero_of_polynomialTangent φ Q
    (polynomialResidueMap_eq_zero Q) i htangent
  have : Algebra.EssFiniteType C (PolynomialResidueField Q) :=
    polynomialResidueField_essFiniteType Q
  obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X i)) hD
  exact ⟨i, c, coordinate_sub_constant_mem_prime Q i c hc⟩

theorem coordinate_constant_of_normal_discrepancy_excluded
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]
    (hq : (polynomialTangent (polynomialResidueMap Q) Q).mkQ ≠ 0)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) A →
      IsNormalBasis (K := PolynomialResidueField Q)
        (fun j => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
          (Pi.basisFun (PolynomialResidueField Q) ι j)) B →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  apply coordinate_constant_of_unique_normal_basis Q hq
  exact normalBasis_unique_of_discrepancy_excluded _ hexclude

omit [CharZero C] [IsAlgClosed C] [Fintype ι] [LinearOrder ι] in

theorem coordinate_constant_at_most_one_center {J : Type*}
    (Q : Ideal (MvPolynomial ι C)) (centers : J → ι → C)
    (i : ι) (c : C) (hc : X i - MvPolynomial.C c ∈ Q)
    (hinj : Function.Injective (fun j => centers j i))
    (j k : J)
    (hj : ∀ p ∈ Q, MvPolynomial.eval (centers j) p = 0)
    (hk : ∀ p ∈ Q, MvPolynomial.eval (centers k) p = 0) : j = k := by
  have hjc := hj _ hc
  have hkc := hk _ hc
  simp -congrConsts only [eval_sub, eval_X, eval_C, sub_eq_zero] at hjc hkc
  exact hinj (hjc.trans hkc.symm)

end PiExponent

end

end OAI

end Source011_009

-- Source: OAI.NumberTheory.PiExponent.Approximation.GenericNormalRigidity
section Source011_010


namespace OAI

noncomputable section
namespace PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C E ι : Type*} [Field C] [CharZero C] [Field E] [Algebra C E] [Fintype ι]

theorem polynomialNormal_mkQ_ne_zero_of_kernel
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥) :
    (polynomialTangent φ Q).mkQ ≠ 0 := by
  classical
  intro hzero
  have htop : polynomialTangent φ Q = ⊤ := by
    rw [← Submodule.ker_mkQ (polynomialTangent φ Q), hzero, LinearMap.ker_zero]
  apply hQ
  apply ideal_eq_bot_of_pderiv_stable Q
  · intro h
    have hh := (hker 1).mpr (by rw [h]; trivial)
    exact (one_ne_zero : (1 : E) ≠ 0) (by simpa -congrConsts only [map_one] using hh)
  · intro p hp i
    apply (hker _).mp
    have ht : (Pi.single i 1 : ι → E) ∈ polynomialTangent φ Q := by rw [htop]; trivial
    change polynomialJacobian φ Q (Pi.single i 1) = 0 at ht
    have hh := congrFun ht ⟨p, hp⟩
    simpa -congrConsts [polynomialJacobian, Pi.single_apply] using hh

theorem constant_zeroth_coordinate_of_generic_normal_separation
    [IsAlgClosed C] [Algebra.EssFiniteType C E] {m : ℕ}
    (φ : MvPolynomial (Fin (m + 1)) C →ₐ[C] E)
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hy : φ (X (0 : Fin (m + 1))) ≠ 0)
    (hexclude : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := E)
        (fun j => (polynomialTangent φ Q).mkQ (Pi.basisFun E _ j)) A →
      IsNormalBasis (K := E)
        (fun j => (polynomialTangent φ Q).mkQ (frameBasis m (φ (X 0)) hy j)) B →
      ∀ i, i ≠ 0 → i ∈ A → i ∉ B →
      (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  let q := (polynomialTangent φ Q).mkQ
  have hvan : ∀ p ∈ Q, φ p = 0 := fun p hp => (hker p).mpr hp
  have hd := normal_basis_differential_dichotomy m (φ (X 0)) hy q
    (Submodule.mkQ_surjective _) (polynomialNormal_mkQ_ne_zero_of_kernel φ Q hker hQ) hexclude
  have hconst : ∃ c : C, algebraMap C E c = φ (X (0 : Fin (m + 1))) := by
    rcases hd with hzero | ⟨i, hlog⟩
    · exact constant_of_differential_eq_zero (φ (X 0))
        (differential_eq_zero_of_polynomialTangent φ Q hvan 0
          (fun t ht => hzero t ((Submodule.Quotient.mk_eq_zero _).mpr ht)))
    · exact constant_of_logarithmic_differential (φ (X i.succ)) (φ (X 0))
        (logarithmic_differential_of_polynomialTangent φ Q hvan i.succ 0
          (fun t ht => hlog t ((Submodule.Quotient.mk_eq_zero _).mpr ht)))
  obtain ⟨c, hc⟩ := hconst
  refine ⟨c, (hker _).mp ?_⟩
  simp -congrConsts only [map_sub, MvPolynomial.algHom_C, hc, sub_self]

end PiExponent

end

end OAI

end Source011_010

-- Source: OAI.NumberTheory.PiExponent.Approximation.GenericFibreRigidity
section Source011_011


namespace OAI

noncomputable section

namespace PiExponent

open Module MvPolynomial NormalBasisRigidity

variable {C E ι : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  [Field E] [Algebra C E] [Algebra.EssFiniteType C E]
  [Fintype ι] [LinearOrder ι]

abbrev genericCoordinateNormals (φ : MvPolynomial ι C →ₐ[C] E)
    (Q : Ideal (MvPolynomial ι C)) : ι → PolynomialNormal φ Q :=
  fun i => (polynomialTangent φ Q).mkQ (Pi.basisFun E ι i)

omit [LinearOrder ι] in
theorem coordinate_constant_of_generic_unique_normal_basis
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hunique : ∀ A B : Finset ι,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B → A = B) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  let q := (polynomialTangent φ Q).mkQ
  let b := Pi.basisFun E ι
  have hq : q ≠ 0 := polynomialNormal_mkQ_ne_zero_of_kernel φ Q hker hQ
  have hex : ∃ i, q (b i) ≠ 0 := by
    by_contra! h
    apply hq
    exact b.ext h
  obtain ⟨i, hi⟩ := hex
  obtain ⟨A, hiA, hA⟩ := exists_normalBasis_containing (fun j => q (b j))
    (polynomialNormal_span φ Q b) i hi
  have hmand : ∀ B, IsNormalBasis (K := E) (fun j => q (b j)) B → i ∈ B := by
    intro B hB
    rw [← hunique A B hA hB]
    exact hiA
  have htangent : ∀ t ∈ polynomialTangent φ Q, t i = 0 := by
    intro t ht
    have hh := mandatory_coordinate_eq_zero b q (polynomialNormal_span φ Q b)
      i hmand t ((Submodule.Quotient.mk_eq_zero _).mpr ht)
    simpa -congrConsts only [b, Pi.basisFun_repr] using hh
  have hD := differential_eq_zero_of_polynomialTangent φ Q
    (fun p hp => (hker p).mpr hp) i htangent
  obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X i)) hD
  refine ⟨i, c, (hker _).mp ?_⟩
  simp -congrConsts only [map_sub, MvPolynomial.algHom_C, hc, sub_self]

theorem coordinate_constant_of_generic_normal_separation
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  apply coordinate_constant_of_generic_unique_normal_basis φ Q hker hQ
  exact normalBasis_unique_of_discrepancy_excluded _ hexclude

theorem coordinate_constant_of_generic_normal_weight_comparison
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (w cost : ι → ℝ) (M : ℝ)
    (hcomparison : ∀ A B,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (hseparated : ∀ A B : Finset ι, A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ i : ι, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  apply coordinate_constant_of_generic_normal_separation φ Q hker hQ
  intro A B hA hB i hiA hiB hlarge
  exact (not_lt_of_ge (hcomparison A B hA hB))
    (hseparated A B (hA.card_eq.trans hB.card_eq.symm) i hiA hiB hlarge)

theorem generic_normal_separation_at_most_one_center {J : Type*}
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hexclude : ∀ A B : Finset ι,
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) → False)
    (centers : J → ι → C) (hinj : ∀ i, Function.Injective (fun j => centers j i))
    (j k : J)
    (hj : ∀ p ∈ Q, MvPolynomial.eval (centers j) p = 0)
    (hk : ∀ p ∈ Q, MvPolynomial.eval (centers k) p = 0) : j = k := by
  obtain ⟨i, c, hc⟩ := coordinate_constant_of_generic_normal_separation φ Q hker hQ hexclude
  exact coordinate_constant_at_most_one_center Q centers i c hc (hinj i) j k hj hk

end PiExponent

end

end OAI

end Source011_011

-- Source: OAI.NumberTheory.PiExponent.Jets.DerivativeIdeals
section Source011_012


namespace OAI

noncomputable section
namespace PiExponent.DerivativeIdeals

variable {C R ι : Type*} [CommRing C] [CommRing R] [Algebra C R]

def wordDerivative (D : ι → Derivation C R R) (word : List ι) (f : R) : R :=
  word.foldr (fun i g => D i g) f

@[simp] theorem wordDerivative_nil (D : ι → Derivation C R R) (f : R) :
    wordDerivative D [] f = f := rfl

@[simp] theorem wordDerivative_cons (D : ι → Derivation C R R) (i : ι)
    (word : List ι) (f : R) : wordDerivative D (i :: word) f = D i (wordDerivative D word f) := rfl

def wordCost (cost : ι → ℝ) (word : List ι) : ℝ := (word.map cost).sum

@[simp] theorem wordCost_nil (cost : ι → ℝ) : wordCost cost [] = 0 := rfl
@[simp] theorem wordCost_cons (cost : ι → ℝ) (i : ι) (word : List ι) :
    wordCost cost (i :: word) = cost i + wordCost cost word := rfl

theorem wordCost_nonneg (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i) (word : List ι) :
    0 ≤ wordCost cost word := by
  induction word with
  | nil => exact le_refl 0
  | cons i word ih => exact add_nonneg (hcost i) ih

def derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ) (bound : ℝ) (f : R) :
    Ideal R := Ideal.span {g | ∃ word, wordCost cost word ≤ bound ∧ wordDerivative D word f = g}

theorem word_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (bound : ℝ) (f : R) (word : List ι) (hw : wordCost cost word ≤ bound) :
    wordDerivative D word f ∈ derivativeIdeal D cost bound f :=
  Ideal.subset_span ⟨word, hw, rfl⟩

theorem derivativeIdeal_mono (D : ι → Derivation C R R) (cost : ι → ℝ)
    (f : R) {a b : ℝ} (hab : a ≤ b) :
    derivativeIdeal D cost a f ≤ derivativeIdeal D cost b f := by
  apply Ideal.span_mono
  rintro g ⟨word, hw, rfl⟩
  exact ⟨word, hw.trans hab, rfl⟩

theorem self_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (bound : ℝ) (f : R) (hb : 0 ≤ bound) : f ∈ derivativeIdeal D cost bound f :=
  word_mem_derivativeIdeal D cost bound f [] hb

def derivativeCore (D : Derivation C R R) (I : Ideal R) : Ideal R where
  carrier := {f | f ∈ I ∧ D f ∈ I}
  zero_mem' := by simp -congrConsts only [Set.mem_ofPred_eq, map_zero]; exact ⟨I.zero_mem, I.zero_mem⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨I.add_mem hf.1 hg.1, ?_⟩
    rw [map_add]
    exact I.add_mem hf.2 hg.2
  smul_mem' := by
    intro r f hf
    change r * f ∈ I ∧ D (r * f) ∈ I
    refine ⟨I.mul_mem_left r hf.1, ?_⟩
    rw [Derivation.leibniz]
    exact I.add_mem (I.mul_mem_left r hf.2) (by
      simpa -congrConsts only [smul_eq_mul, mul_comm] using I.mul_mem_left (D r) hf.1)

theorem derivation_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (bound : ℝ) (f g : R) (i : ι)
    (hg : g ∈ derivativeIdeal D cost bound f) :
    D i g ∈ derivativeIdeal D cost (bound + cost i) f := by
  let I := derivativeIdeal D cost (bound + cost i) f
  have hle : derivativeIdeal D cost bound f ≤ derivativeCore (D i) I := by
    apply Ideal.span_le.mpr
    rintro g ⟨word, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · exact word_mem_derivativeIdeal D cost (bound + cost i) f word
        (hw.trans (le_add_of_nonneg_right (hcost i)))
    · exact word_mem_derivativeIdeal D cost (bound + cost i) f (i :: word)
        (by simpa -congrConsts only [wordCost_cons, add_comm] using add_le_add_left hw (cost i))
  exact (hle hg).2

theorem wordDerivative_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (bound : ℝ) (f g : R) (word : List ι)
    (hg : g ∈ derivativeIdeal D cost bound f) :
    wordDerivative D word g ∈ derivativeIdeal D cost (bound + wordCost cost word) f := by
  induction word with
  | nil => simpa -congrConsts only [wordDerivative_nil, wordCost_nil, add_zero] using hg
  | cons i word ih =>
    have h := derivation_mem_derivativeIdeal D cost hcost
      (bound + wordCost cost word) f (wordDerivative D word g) i ih
    simpa -congrConsts only [wordDerivative_cons, wordCost_cons, add_assoc,
      add_comm (wordCost cost word) (cost i)] using h

theorem derivative_vanishes_on_persistent_ideal (D : ι → Derivation C R R)
    (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i) (bound delta : ℝ) (f g : R)
    (Q : Ideal R) (hg : g ∈ derivativeIdeal D cost bound f)
    (hpersist : derivativeIdeal D cost (bound + delta) f ≤ Q)
    (word : List ι) (hw : wordCost cost word ≤ delta) :
    wordDerivative D word g ∈ Q := by
  apply hpersist
  have hb : bound + wordCost cost word ≤ bound + delta := by linarith
  exact derivativeIdeal_mono D cost f hb
    (wordDerivative_mem_derivativeIdeal D cost hcost bound f g word hg)

theorem derivativeIdeal_levels_monotone (D : ι → Derivation C R R) (cost : ι → ℝ)
    (delta : ℝ) (hdelta : 0 ≤ delta) (f : R) :
    Monotone (fun r : ℕ => derivativeIdeal D cost ((r : ℝ) * delta) f) := by
  intro a b hab
  exact derivativeIdeal_mono D cost f
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hdelta)

theorem exists_persistent_derivative_component [IsDomain R]
    (D : ι → Derivation C R R) (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (delta : ℝ) (hdelta : 0 ≤ delta) (f : R) (hf : f ≠ 0)
    (d : ℕ) (P : Ideal R) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ word : List ι, wordCost cost word ≤ ((d : ℝ) + 2) * delta →
      wordDerivative D word f ∈ P) :
    ∃ r < d + 2, ∃ Q : Ideal R,
      Q ∈ (derivativeIdeal D cost ((r : ℝ) * delta) f).minimalPrimes ∧
      Q ∈ (derivativeIdeal D cost (((r : ℝ) + 1) * delta) f).minimalPrimes ∧
      Q ≤ P ∧ 1 ≤ Q.height ∧ Q.height ≤ d ∧
      ∀ g ∈ derivativeIdeal D cost ((r : ℝ) * delta) f,
        ∀ word : List ι, wordCost cost word ≤ delta → wordDerivative D word g ∈ Q := by
  let I : ℕ → Ideal R := fun r => derivativeIdeal D cost ((r : ℝ) * delta) f
  have hI : Monotone I := derivativeIdeal_levels_monotone D cost delta hdelta f
  have htop : I (d + 2) ≤ P := by
    apply Ideal.span_le.mpr
    rintro g ⟨word, hw, rfl⟩
    apply hvanish word
    simpa -congrConsts only [Nat.cast_add, Nat.cast_ofNat] using hw
  have hinitial : f ∈ I 0 := by
    simpa -congrConsts only [I, Nat.cast_zero, zero_mul] using self_mem_derivativeIdeal D cost 0 f (le_refl 0)
  obtain ⟨r, hr, Q, hQr, hQnext, hQP, hQlo, hQhi⟩ :=
    PiExponent.PersistentComponents.exists_persistent_component_positive_height
      I hI d P hP htop hheight hf hinitial
  refine ⟨r, hr, Q, hQr, ?_, hQP, hQlo, hQhi, ?_⟩
  · simpa -congrConsts only [I, Nat.cast_add, Nat.cast_one] using hQnext
  · intro g hg word hw
    apply derivative_vanishes_on_persistent_ideal D cost hcost
      ((r : ℝ) * delta) delta f g Q hg
    · have hb : (r : ℝ) * delta + delta = ((r + 1 : ℕ) : ℝ) * delta := by
        push_cast
        ring
      rw [hb]
      exact hQnext.le
    · exact hw

end PiExponent.DerivativeIdeals
end

end OAI

end Source011_012

-- Source: OAI.NumberTheory.PiExponent.Jets.OrdinaryDerivativeIdeals
section Source011_013


namespace OAI

noncomputable section
namespace PiExponent.OrdinaryDerivatives

open scoped BigOperators
open DerivativeIdeals

abbrev op_ordinaryPolynomial (n : ℕ) := MvPolynomial (Fin n) ℂ

def partialFrame (n : ℕ) (i : Fin n) : Derivation ℚ (op_ordinaryPolynomial n) (op_ordinaryPolynomial n) :=
  (MvPolynomial.pderiv i).restrictScalars ℚ

@[simp] theorem partialFrame_apply (n : ℕ) (i : Fin n) (p : op_ordinaryPolynomial n) :
    partialFrame n i p = MvPolynomial.pderiv i p := rfl

theorem partialFrame_commute (n : ℕ) (i j : Fin n) :
    Commute (partialFrame n i).toLinearMap (partialFrame n j).toLinearMap := by
  apply LinearMap.ext
  intro p
  change MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i p)
  by_cases hij : i = j
  · subst j
    rfl
  · apply MvPolynomial.ext
    intro d
    simp -congrConsts only [MvPolynomial.coeff_pderiv, Finsupp.add_apply,
      Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij), add_zero]
    rw [show d + Finsupp.single i 1 + Finsupp.single j 1 =
      d + Finsupp.single j 1 + Finsupp.single i 1 by ac_rfl]
    ring

def word (n : ℕ) (l : List (Fin n)) (p : op_ordinaryPolynomial n) : op_ordinaryPolynomial n :=
  wordDerivative (partialFrame n) l p

@[simp] theorem word_nil (n : ℕ) (p : op_ordinaryPolynomial n) : word n [] p = p := rfl
@[simp] theorem word_cons (n : ℕ) (i : Fin n) (l : List (Fin n)) (p : op_ordinaryPolynomial n) :
    word n (i :: l) p = MvPolynomial.pderiv i (word n l p) := rfl

def ideal (n : ℕ) (cost : Fin n → ℝ) (bound : ℝ) (p : op_ordinaryPolynomial n) : Ideal (op_ordinaryPolynomial n) :=
  derivativeIdeal (partialFrame n) cost bound p

theorem supportBound_pderiv {n : ℕ} (W : Fin n → ℝ) (N : ℝ)
    (p : op_ordinaryPolynomial n) (hp : WeightedSliceDegree.SupportBound W N p) (i : Fin n) :
    WeightedSliceDegree.SupportBound W (N - W i) (MvPolynomial.pderiv i p) := by
  intro d hd
  have hshift : d + Finsupp.single i 1 ∈ p.support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    have hh := MvPolynomial.mem_support_iff.mp hd
    apply hh
    rw [MvPolynomial.coeff_pderiv, hz, zero_mul]
  apply (le_sub_iff_add_le).mpr
  have h := hp _ hshift
  simpa -congrConsts only [map_add, Finsupp.weight_single, one_smul] using h

theorem supportBound_word {n : ℕ} (W : Fin n → ℝ) (N : ℝ)
    (p : op_ordinaryPolynomial n) (hp : WeightedSliceDegree.SupportBound W N p)
    (hW : ∀ i, 0 ≤ W i) (l : List (Fin n)) :
    WeightedSliceDegree.SupportBound W N (word n l p) := by
  induction l with
  | nil => exact hp
  | cons i l ih =>
    exact (supportBound_pderiv W N (word n l p) ih i).mono (sub_le_self N (hW i))

abbrev BoundedWords {n : ℕ} (cost : Fin n → ℝ) (bound : ℝ) :=
  {l : List (Fin n) // wordCost cost l ≤ bound}

def equations {n : ℕ} (cost : Fin n → ℝ) (bound : ℝ) (p : op_ordinaryPolynomial n) :
    BoundedWords cost bound → op_ordinaryPolynomial n := fun l => word n l.1 p

theorem span_equations {n : ℕ} (cost : Fin n → ℝ) (bound : ℝ) (p : op_ordinaryPolynomial n) :
    Ideal.span (Set.range (equations cost bound p)) = ideal n cost bound p := by
  unfold ideal derivativeIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.1, l.2, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l, hl⟩, rfl⟩

theorem equation_supportBound {n : ℕ} (cost W : Fin n → ℝ) (bound N : ℝ)
    (p : op_ordinaryPolynomial n) (hp : WeightedSliceDegree.SupportBound W N p)
    (hW : ∀ i, 0 ≤ W i) (l : BoundedWords cost bound) :
    WeightedSliceDegree.SupportBound W N (equations cost bound p l) :=
  supportBound_word W N p hp hW l.1

theorem exists_persistent_component {n : ℕ}
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (delta : ℝ) (hdelta : 0 ≤ delta) (p : op_ordinaryPolynomial n) (hp : p ≠ 0)
    (d : ℕ) (P : Ideal (op_ordinaryPolynomial n)) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ l : List (Fin n), wordCost cost l ≤ ((d : ℝ) + 2) * delta → word n l p ∈ P) :
    ∃ r < d + 2, ∃ Q : Ideal (op_ordinaryPolynomial n),
      Q ∈ (ideal n cost ((r : ℝ) * delta) p).minimalPrimes ∧
      Q ∈ (ideal n cost (((r : ℝ) + 1) * delta) p).minimalPrimes ∧
      Q ≤ P ∧ 1 ≤ Q.height ∧ Q.height ≤ d ∧
      ∀ g ∈ ideal n cost ((r : ℝ) * delta) p,
        ∀ l : List (Fin n), wordCost cost l ≤ delta → word n l g ∈ Q :=
  exists_persistent_derivative_component (partialFrame n) cost hcost delta hdelta p hp
    d P hP hheight hvanish

end PiExponent.OrdinaryDerivatives
end

end OAI

end Source011_013

-- Source: OAI.NumberTheory.PiExponent.Jets.ConormalPairing
section Source011_014


namespace OAI

noncomputable section
namespace PiExponentSiegel.W58

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable (I : Ideal R) (D : Derivation K R (R ⧸ I))

theorem ideal_smul_quotient_zero (x : I) (z : R ⧸ I) : (x : R) • z = 0 := by
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk I (x : R) * z = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.property, zero_mul]

def normalRestriction : I →ₗ[R] R ⧸ I where
  toFun x := D x
  map_add' x y := D.map_add x y
  map_smul' r x := by
    change D (r * (x : R)) = r • D (x : R)
    rw [D.leibniz, ideal_smul_quotient_zero I x, add_zero]

theorem normalRestriction_product_zero (x y : I) : normalRestriction I D (x * y) = 0 := by
  change D ((x : R) * (y : R)) = 0
  rw [D.leibniz, ideal_smul_quotient_zero I x, ideal_smul_quotient_zero I y, add_zero]

def conormalPairing : I.Cotangent →ₗ[R] R ⧸ I :=
  Ideal.Cotangent.lift (normalRestriction I D) (normalRestriction_product_zero I D)

@[simp] theorem conormalPairing_toCotangent (x : I) :
    conormalPairing I D (I.toCotangent x) = D x := rfl

end PiExponentSiegel.W58

end

end OAI

end Source011_014

-- Source: OAI.NumberTheory.PiExponent.Jets.ResidueConormalPairing
section Source012_000


namespace OAI

noncomputable section
namespace PiExponentSiegel.W58

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable (I : Ideal R) (D : Derivation K R (R ⧸ I))

instance cotangentQuotientScalarTower : IsScalarTower R (R ⧸ I) I.Cotangent :=
  inferInstance

def residueConormalPairing : I.Cotangent →ₗ[R ⧸ I] R ⧸ I :=
  (conormalPairing I D).extendScalarsOfSurjective
    (show Function.Surjective (algebraMap R (R ⧸ I)) from Ideal.Quotient.mk_surjective)

@[simp] theorem residueConormalPairing_apply (x : I.Cotangent) :
    residueConormalPairing I D x = conormalPairing I D x := rfl

@[simp] theorem residueConormalPairing_toCotangent (x : I) :
    residueConormalPairing I D (I.toCotangent x) = D x := rfl

theorem residueConormalPairing_restrictScalars :
    (residueConormalPairing I D).restrictScalars R = conormalPairing I D := by
  ext x
  rfl

def reducedDerivation (D₀ : Derivation K R R) : Derivation K R (R ⧸ I) :=
  (Ideal.Quotient.mkₐ R I).toLinearMap.compDer D₀

@[simp] theorem reducedDerivation_apply (D₀ : Derivation K R R) (x : R) :
    reducedDerivation I D₀ x = Ideal.Quotient.mk I (D₀ x) := rfl

def derivationNormal (D₀ : Derivation K R R) : I.Cotangent →ₗ[R ⧸ I] R ⧸ I :=
  residueConormalPairing I (reducedDerivation I D₀)

@[simp] theorem derivationNormal_toCotangent (D₀ : Derivation K R R) (x : I) :
    derivationNormal I D₀ (I.toCotangent x) = Ideal.Quotient.mk I (D₀ x) := rfl

end PiExponentSiegel.W58

end

end OAI

end Source012_000

-- Source: OAI.NumberTheory.PiExponent.Jets.PrimeNormalCotangent
section Source012_001


namespace OAI

noncomputable section

namespace PiExponent

open KaehlerDifferential
open scoped TensorProduct

def extendModuleDerivation
    {C R A E : Type*} [CommRing C] [CommRing R] [CommRing A] [CommRing E]
    [Algebra C R] [Algebra C A] [Algebra C E]
    [Algebra R A] [Algebra R E] [Algebra A E]
    [IsScalarTower C R A] [IsScalarTower C R E] [IsScalarTower C A E]
    [IsScalarTower R A E] [Algebra.FormallyEtale R A]
    (d : Derivation C R E) : Derivation C A E :=
  ((LinearMap.liftBaseChange A d.liftKaehlerDifferential).comp
    (tensorKaehlerEquivOfFormallyEtale C R A).symm.toLinearMap).compDer (D C A)

@[simp]
theorem extendModuleDerivation_algebraMap
    {C R A E : Type*} [CommRing C] [CommRing R] [CommRing A] [CommRing E]
    [Algebra C R] [Algebra C A] [Algebra C E]
    [Algebra R A] [Algebra R E] [Algebra A E]
    [IsScalarTower C R A] [IsScalarTower C R E] [IsScalarTower C A E]
    [IsScalarTower R A E] [Algebra.FormallyEtale R A]
    (d : Derivation C R E) (r : R) :
    extendModuleDerivation (A := A) d (algebraMap R A r) = d r := by
  simp -congrConsts [extendModuleDerivation, LinearMap.compDer,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Derivation.liftKaehlerDifferential_comp_D]

variable {C ι : Type*} [Field C] [Fintype ι]
variable (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]

abbrev PrimeLocalCotangent := IsLocalRing.CotangentSpace (Localization.AtPrime Q)

def primeResidueMap : MvPolynomial ι C →ₐ[C] Q.ResidueField :=
  IsScalarTower.toAlgHom C (MvPolynomial ι C) Q.ResidueField

def primeLocalPartial (i : ι) : Derivation C (Localization.AtPrime Q) Q.ResidueField := by
  let : Algebra.FormallyEtale (MvPolynomial ι C) (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.of_isLocalization Q.primeCompl
  exact extendModuleDerivation
    ((Algebra.linearMap (MvPolynomial ι C) Q.ResidueField).compDer (MvPolynomial.pderiv i))

omit [Fintype ι] in
@[simp]
theorem primeLocalPartial_polynomial (i : ι) (p : MvPolynomial ι C) :
    primeLocalPartial Q i (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p) =
      algebraMap (MvPolynomial ι C) Q.ResidueField (MvPolynomial.pderiv i p) := by
  let : Algebra.FormallyEtale (MvPolynomial ι C) (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.of_isLocalization Q.primeCompl
  change extendModuleDerivation _ (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p) = _
  rw [extendModuleDerivation_algebraMap]
  rfl

def primePartialNormal (i : ι) : PrimeLocalCotangent Q →ₗ[Q.ResidueField] Q.ResidueField :=
  PiExponentSiegel.W58.residueConormalPairing
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) (primeLocalPartial Q i)

def primeNormalPairing : (ι → Q.ResidueField) →ₗ[Q.ResidueField]
    (PrimeLocalCotangent Q →ₗ[Q.ResidueField] Q.ResidueField) where
  toFun v := ∑ i, v i • primePartialNormal Q i
  map_add' v w := by simp -congrConsts [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp -congrConsts [Finset.smul_sum, smul_smul]

def primePolynomialCotangent (p : Q) : PrimeLocalCotangent Q :=
  (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent
    ⟨algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p.1,
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q p.1).mpr p.2⟩

@[simp]
theorem primeNormalPairing_polynomial (v : ι → Q.ResidueField) (p : Q) :
    primeNormalPairing Q v (primePolynomialCotangent Q p) =
      ∑ i, v i * primeResidueMap Q (MvPolynomial.pderiv i p.1) := by
  change (∑ i, v i • primePartialNormal Q i) (primePolynomialCotangent Q p) = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change v i * primeLocalPartial Q i
    (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p.1) = _
  rw [primeLocalPartial_polynomial]
  rfl

theorem primeNormalPairing_ker_le_tangent :
    LinearMap.ker (primeNormalPairing Q) ≤ polynomialTangent (primeResidueMap Q) Q := by
  intro v hv
  change primeNormalPairing Q v = 0 at hv
  change polynomialJacobian (primeResidueMap Q) Q v = 0
  ext p
  have h := LinearMap.congr_fun hv (primePolynomialCotangent Q p)
  simpa -congrConsts only [primeNormalPairing_polynomial, LinearMap.zero_apply,
    polynomialJacobian, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_comm] using h

def primeLocalDirectional (v : ι → Q.ResidueField) :
    Derivation C (Localization.AtPrime Q) Q.ResidueField :=
  ∑ i, v i • primeLocalPartial Q i

@[simp]
theorem primeNormalPairing_toCotangent (v : ι → Q.ResidueField)
    (x : IsLocalRing.maximalIdeal (Localization.AtPrime Q)) :
    primeNormalPairing Q v ((IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent x) =
      primeLocalDirectional Q v x := by
  change (∑ i, v i • primePartialNormal Q i) _ = _
  rw [LinearMap.sum_apply]
  change (∑ i, v i * primeLocalPartial Q i x.1) = _
  change (∑ i, v i * primeLocalPartial Q i x.1) =
    (Derivation.coeFnAddMonoidHom (∑ i, v i • primeLocalPartial Q i)) x.1
  rw [map_sum, Finset.sum_apply]
  rfl

theorem primeNormalPairing_linearIndependent {σ : Type*} [Fintype σ]
    (v : σ → ι → Q.ResidueField)
    (hv : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ (v j))) :
    LinearIndependent Q.ResidueField (fun j => primeNormalPairing Q (v j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have hp : primeNormalPairing Q (∑ j, a j • v j) = 0 := by
    simpa -congrConsts only [map_sum, map_smul] using ha
  have hm := primeNormalPairing_ker_le_tangent Q hp
  have hq : (polynomialTangent (primeResidueMap Q) Q).mkQ (∑ j, a j • v j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hm
  have hsum : ∑ j, a j • (polynomialTangent (primeResidueMap Q) Q).mkQ (v j) = 0 := by
    simpa -congrConsts only [map_sum, map_smul] using hq
  exact Fintype.linearIndependent_iff.mp hv a hsum j

theorem prime_cotangent_evaluation_surjective {σ : Type*} [Fintype σ]
    (v : σ → ι → Q.ResidueField)
    (hv : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ (v j))) :
    Function.Surjective
      (fun x : PrimeLocalCotangent Q => fun j => primeNormalPairing Q (v j) x) := by
  classical
  let f := fun j => primeNormalPairing Q (v j)
  have hf : LinearIndependent Q.ResidueField f := primeNormalPairing_linearIndependent Q v hv
  intro a
  obtain ⟨g, hg⟩ := LinearMap.dualMap_surjective_of_injective
    hf.finsuppLinearCombination_injective (Finsupp.linearCombination Q.ResidueField a)
  refine ⟨(Module.evalEquiv Q.ResidueField (PrimeLocalCotangent Q)).symm g, ?_⟩
  funext j
  change f j ((Module.evalEquiv Q.ResidueField (PrimeLocalCotangent Q)).symm g) = a j
  rw [Module.apply_evalEquiv_symm_apply]
  have hj := LinearMap.congr_fun hg (Finsupp.single j (1 : Q.ResidueField))
  simpa -congrConsts only [LinearMap.dualMap_apply, Finsupp.linearCombination_single, one_smul] using hj

end PiExponent

end

end OAI

end Source012_001

-- Source: OAI.NumberTheory.PiExponent.Approximation.OrdinaryComponentRigidity
section Source012_002


namespace OAI

noncomputable section
namespace PiExponent.OrdinaryComponentRigidity

open scoped BigOperators
open NormalBasisRigidity DerivativeIdeals

def NormalProductComparison {n : ℕ} (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime]
    (w cost : Fin n → ℝ) (M : ℝ) : Prop :=
  ∀ A B : Finset (Fin n),
    IsNormalBasis (K := Q.ResidueField) (genericCoordinateNormals (primeResidueMap Q) Q) A →
    IsNormalBasis (K := Q.ResidueField) (genericCoordinateNormals (primeResidueMap Q) Q) B →
    (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j

def PersistentNormalComparison {n : ℕ} (w cost : Fin n → ℝ) (M delta : ℝ)
    (f : OrdinaryDerivatives.op_ordinaryPolynomial n) (d : ℕ)
    (P : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) : Prop :=
  ∀ r : ℕ, r < d + 2 → ∀ Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n), ∀ hQ : Q.IsPrime,
    Q ≤ P →
    Q ∈ (OrdinaryDerivatives.ideal n cost ((r : ℝ) * delta) f).minimalPrimes →
    Q ∈ (OrdinaryDerivatives.ideal n cost (((r : ℝ) + 1) * delta) f).minimalPrimes →
    1 ≤ Q.height → Q.height ≤ d →
    (∀ p ∈ OrdinaryDerivatives.ideal n cost ((r : ℝ) * delta) f,
      ∀ l : List (Fin n), wordCost cost l ≤ delta → OrdinaryDerivatives.word n l p ∈ Q) →
    @NormalProductComparison n Q hQ w cost M

theorem coordinate_constant_of_persistent_comparison {n : ℕ}
    (w cost : Fin n → ℝ) (M delta : ℝ) (hcost : ∀ i, 0 ≤ cost i) (hdelta : 0 ≤ delta)
    (f : OrdinaryDerivatives.op_ordinaryPolynomial n) (hf : f ≠ 0) (d : ℕ)
    (P : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ l : List (Fin n), wordCost cost l ≤ ((d : ℝ) + 2) * delta →
      OrdinaryDerivatives.word n l f ∈ P)
    (hcomparison : PersistentNormalComparison w cost M delta f d P)
    (hseparated : ∀ A B : Finset (Fin n), A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j) :
    ∃ i : Fin n, ∃ c : ℂ, MvPolynomial.X i - MvPolynomial.C c ∈ P := by
  obtain ⟨r, hr, Q, hQr, hQnext, hQP, hQlo, hQhi, hpersist⟩ :=
    OrdinaryDerivatives.exists_persistent_component cost hcost delta hdelta f hf
      d P hP hheight hvanish
  let : Q.IsPrime := hQr.isPrime
  let : Algebra.EssFiniteType ℂ Q.ResidueField :=
    Algebra.EssFiniteType.comp ℂ (OrdinaryDerivatives.op_ordinaryPolynomial n) Q.ResidueField
  have hfQ : f ∈ Q := hQr.le
    (self_mem_derivativeIdeal (OrdinaryDerivatives.partialFrame n) cost ((r : ℝ) * delta) f
      (mul_nonneg (Nat.cast_nonneg r) hdelta))
  have hQ0 : Q ≠ ⊥ := by
    intro h
    exact hf (by simpa -congrConsts only [h, Ideal.mem_bot] using hfQ)
  have hcomp := hcomparison r hr Q inferInstance hQP hQr hQnext hQlo hQhi hpersist
  have hker (p : OrdinaryDerivatives.op_ordinaryPolynomial n) : primeResidueMap Q p = 0 ↔ p ∈ Q :=
    Ideal.algebraMap_residueField_eq_zero
  obtain ⟨i, c, hc⟩ := coordinate_constant_of_generic_normal_weight_comparison
    (primeResidueMap Q) Q hker hQ0 w cost M hcomp hseparated
  exact ⟨i, c, hQP hc⟩

theorem at_most_one_center_of_persistent_comparison {n : ℕ}
    (w cost : Fin n → ℝ) (M delta : ℝ) (hcost : ∀ i, 0 ≤ cost i) (hdelta : 0 ≤ delta)
    (f : OrdinaryDerivatives.op_ordinaryPolynomial n) (hf : f ≠ 0) (d : ℕ)
    (P : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ l : List (Fin n), wordCost cost l ≤ ((d : ℝ) + 2) * delta →
      OrdinaryDerivatives.word n l f ∈ P)
    (hcomparison : PersistentNormalComparison w cost M delta f d P)
    (hseparated : ∀ A B : Finset (Fin n), A.card = B.card →
      ∀ i, i ∈ A → i ∉ B → (∀ j, i < j → (j ∈ A ↔ j ∈ B)) →
      M * (∏ j ∈ B, cost j) < ∏ j ∈ A, w j)
    {J : Type*} (centers : J → Fin n → ℂ)
    (hinj : ∀ i, Function.Injective (fun j => centers j i))
    (j l : J) (hj : ∀ p ∈ P, MvPolynomial.eval (centers j) p = 0)
    (hl : ∀ p ∈ P, MvPolynomial.eval (centers l) p = 0) : j = l := by
  obtain ⟨i, c, hc⟩ := coordinate_constant_of_persistent_comparison
    w cost M delta hcost hdelta f hf d P hP hheight hvanish hcomparison hseparated
  have hjc := hj _ hc
  have hlc := hl _ hc
  simp -congrConsts only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hjc hlc
  exact hinj i (hjc.trans hlc.symm)

end PiExponent.OrdinaryComponentRigidity
end

end OAI

end Source012_002

-- Source: OAI.NumberTheory.PiExponent.Approximation.RectangularVolume
section Source012_003


namespace OAI

open scoped BigOperators

namespace PiExponent

noncomputable def rectangularCutoff {k : ℕ} (κ : Fin k → ℝ) (T : ℝ) (i : Fin k) : ℕ :=
  ⌈T / ((k : ℝ) * κ i)⌉₊

theorem rectangularCutoff_pos {k : ℕ} (hk : 0 < k) (κ : Fin k → ℝ)
    (hκ : ∀ i, 0 < κ i) {T : ℝ} (hT : 0 < T) (i : Fin k) :
    0 < rectangularCutoff κ T i := by
  apply Nat.lt_ceil.mpr
  simpa -congrConsts only [Nat.cast_zero] using
    div_pos hT (mul_pos (by exact_mod_cast hk) (hκ i))

theorem two_le_rectangularCutoff {k : ℕ} (hk : 0 < k) (κ : Fin k → ℝ)
    (hκ : ∀ i, 0 < κ i) {T : ℝ} (i : Fin k)
    (hT : (k : ℝ) * κ i < T) :
    2 ≤ rectangularCutoff κ T i := by
  have hd : 0 < (k : ℝ) * κ i :=
    mul_pos (by exact_mod_cast hk) (hκ i)
  have h : (1 : ℝ) < T / ((k : ℝ) * κ i) :=
    (lt_div_iff₀ hd).mpr (by simpa -congrConsts using hT)
  exact Nat.lt_ceil.mpr (by simpa -congrConsts using h)

theorem eventually_two_le_rectangularCutoff {k : ℕ} (hk : 0 < k)
    (κ : Fin k → ℝ) (hκ : ∀ i, 0 < κ i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ i, 2 ≤ rectangularCutoff κ (ε * N) i := by
  have ht : Filter.Tendsto (fun N : ℝ => ε * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hε
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop ((k : ℝ) * κ i))] with N hN
  exact two_le_rectangularCutoff hk κ hκ i hN

theorem rectangularCutoff_coordinate_weight_lt {k : ℕ} (hk : 0 < k)
    (κ : Fin k → ℝ) (hκ : ∀ i, 0 < κ i) {T : ℝ}
    (β : Fin k → ℕ) (hβ : ∀ i, β i < rectangularCutoff κ T i) (i : Fin k) :
    κ i * (β i : ℝ) < T / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : (β i : ℝ) < T / ((k : ℝ) * κ i) := Nat.lt_ceil.mp (hβ i)
  have h := mul_lt_mul_of_pos_left hb (hκ i)
  have he : κ i * (T / ((k : ℝ) * κ i)) = T / (k : ℝ) := by
    field_simp [(hκ i).ne']
  simpa -congrConsts only [he] using h

theorem rectangularCutoff_weight_lt {k : ℕ} (hk : 0 < k)
    (κ : Fin k → ℝ) (hκ : ∀ i, 0 < κ i) {T : ℝ}
    (β : Fin k → ℕ) (hβ : ∀ i, β i < rectangularCutoff κ T i) :
    (∑ i, κ i * (β i : ℝ)) < T := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : (∑ i, κ i * (β i : ℝ)) < ∑ _i : Fin k, T / (k : ℝ) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact (rectangularCutoff_coordinate_weight_lt hk κ hκ β hβ i).le
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _,
        rectangularCutoff_coordinate_weight_lt hk κ hκ β hβ ⟨0, hk⟩⟩
  have he : (∑ _i : Fin k, T / (k : ℝ)) = T := by
    simp -congrConsts only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkR.ne']
  simpa -congrConsts only [he] using hsum

theorem rectangularCutoff_product_lower {k : ℕ} (hk : 0 < k)
    (κ : Fin k → ℝ) (hκ : ∀ i, 0 < κ i) {T : ℝ} (hT : 0 < T) :
    T ^ k / ((k : ℝ) ^ k * ∏ i, κ i) ≤
      ∏ i, (rectangularCutoff κ T i : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (∏ i, T / ((k : ℝ) * κ i)) ≤
      ∏ i, (rectangularCutoff κ T i : ℝ) := by
    apply Finset.prod_le_prod
    · intro i hi
      exact (div_pos hT (mul_pos hkR (hκ i))).le
    · intro i hi
      exact Nat.le_ceil _
  simpa -congrConsts only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using hp

end PiExponent

end OAI

end Source012_003

-- Source: OAI.NumberTheory.PiExponent.Jets.FilteredLength
section Source012_004


namespace OAI

namespace PiExponentJets.W24

section Modules

variable {R M P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup P]
  [Module R M] [Module R P]

def filtrationRestriction (f : M →ₗ[R] P)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R P)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n) (n : ℕ) : F n →ₗ[R] G n :=
  (f.domRestrict (F n)).codRestrict (G n) (fun x => hf n x x.property)

def filtrationLayerMap (f : M →ₗ[R] P)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R P)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n) (n : ℕ) :
    (F n ⧸ (F (n + 1)).comap (F n).subtype) →ₗ[R]
      (G n ⧸ (G (n + 1)).comap (G n).subtype) :=
  Submodule.mapQ _ _ (filtrationRestriction f F G hf n) (by
    intro x hx
    exact hf (n + 1) x hx)

theorem correction_of_layer_surjective (f : M →ₗ[R] P)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R P)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n) (n : ℕ)
    (hs : Function.Surjective (filtrationLayerMap f F G hf n))
    (y : P) (hy : y ∈ G n) :
    ∃ x ∈ F n, y - f x ∈ G (n + 1) := by
  obtain ⟨z, hz⟩ := hs (Submodule.Quotient.mk (⟨y, hy⟩ : G n))
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  have hdiffLayer : filtrationRestriction f F G hf n x - (⟨y, hy⟩ : G n) ∈
      (G (n + 1)).comap (G n).subtype :=
    (Submodule.Quotient.eq ((G (n + 1)).comap (G n).subtype)).mp hz
  have hdiff : f x - y ∈ G (n + 1) := hdiffLayer
  exact ⟨x, x.property, by simpa -congrConsts only [neg_sub] using (G (n + 1)).neg_mem hdiff⟩

theorem surjective_of_finite_corrections (f : M →ₗ[R] P)
    (G : ℕ → Submodule R P) (d : ℕ) (hzero : G 0 = ⊤) (hend : G d = ⊥)
    (hstep : ∀ n < d, ∀ y ∈ G n, ∃ x : M, y - f x ∈ G (n + 1)) :
    Function.Surjective f := by
  intro y
  have hlift : ∀ n, n ≤ d → ∃ x : M, y - f x ∈ G n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0, by simp -congrConsts [hzero]⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hx⟩ := ih (Nat.le_trans (Nat.le_succ n) hn)
      obtain ⟨z, hz⟩ := hstep n (Nat.lt_of_succ_le hn) (y - f x) hx
      exact ⟨x + z, by simpa -congrConsts only [map_add, sub_add_eq_sub_sub] using hz⟩
  obtain ⟨x, hx⟩ := hlift d le_rfl
  rw [hend, Submodule.mem_bot] at hx
  exact ⟨x, (sub_eq_zero.mp hx).symm⟩

theorem surjective_of_finite_layers (f : M →ₗ[R] P)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R P)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n)
    (d : ℕ) (hzero : G 0 = ⊤) (hend : G d = ⊥)
    (hs : ∀ n < d, Function.Surjective (filtrationLayerMap f F G hf n)) :
    Function.Surjective f := by
  apply surjective_of_finite_corrections f G d hzero hend
  intro n hn y hy
  obtain ⟨x, _, hx⟩ := correction_of_layer_surjective f F G hf n (hs n hn) y hy
  exact ⟨x, hx⟩

theorem length_le_of_finite_layers (f : M →ₗ[R] P)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R P)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n)
    (d : ℕ) (hzero : G 0 = ⊤) (hend : G d = ⊥)
    (hs : ∀ n < d, Function.Surjective (filtrationLayerMap f F G hf n)) :
    Module.length R P ≤ Module.length R M :=
  Module.length_le_of_surjective f
    (surjective_of_finite_layers f F G hf d hzero hend hs)

end Modules

variable {A : Type*} [CommRing A]

theorem scalar_lift_difference (I : Ideal A) (n : ℕ) {a b x : A}
    (hab : a - b ∈ I) (hx : x ∈ I ^ n) :
    a * x - b * x ∈ I ^ (n + 1) := by
  rw [← sub_mul, pow_succ']
  exact Ideal.mul_mem_mul hab hx

end PiExponentJets.W24

end OAI

end Source012_004

-- Source: OAI.NumberTheory.PiExponent.Jets.GradedGeneration
section Source012_005


namespace OAI

namespace PiExponentJets.W24

section RingHom

variable {A B : Type*} [CommRing A] [CommRing B]

theorem residue_corrections_of_surjective {K : Type*} [CommRing K]
    (f : A →+* B) (ρ : A →+* K) (π : B →+* K)
    (hρ : Function.Surjective ρ) (hcomm : π.comp f = ρ) :
    ∀ y : B, ∃ x : A, y - f x ∈ RingHom.ker π := by
  intro y
  obtain ⟨x, hx⟩ := hρ (π y)
  have hc : π (f x) = ρ x := congrArg (fun g : A →+* K => g x) hcomm
  refine ⟨x, ?_⟩
  rw [RingHom.mem_ker, map_sub, hc, hx, sub_self]

theorem ideal_power_corrections (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (hf : I ≤ J.comap f)
    (hres : ∀ y : B, ∃ x : A, y - f x ∈ J)
    (hone : ∀ y ∈ J, ∃ x ∈ I, y - f x ∈ J ^ 2) :
    ∀ n : ℕ, ∀ y ∈ J ^ n, ∃ x ∈ I ^ n, y - f x ∈ J ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro y _
    obtain ⟨x, hx⟩ := hres y
    exact ⟨x, by simp -congrConsts, by simpa -congrConsts using hx⟩
  | succ n ih =>
    intro y hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hex⟩ := hone a ha
      obtain ⟨z, hz, hez⟩ := ih b hb
      refine ⟨x * z, ?_, ?_⟩
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hx hz
      · have hleft : (a - f x) * b ∈ J ^ (n + 1 + 1) := by
          simpa -congrConsts only [← pow_add, Nat.add_comm 2 n, Nat.add_assoc] using
            (Ideal.mul_mem_mul hex hb)
        have hright : f x * (b - f z) ∈ J ^ (n + 1 + 1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul (hf hx) hez
        have heq : a * b - f (x * z) = (a - f x) * b + f x * (b - f z) := by
          rw [map_mul]
          ring
        rw [heq]
        exact (J ^ (n + 1 + 1)).add_mem hleft hright
    · intro a b ha hb
      obtain ⟨x, hx, hex⟩ := ha
      obtain ⟨z, hz, hez⟩ := hb
      refine ⟨x + z, (I ^ (n + 1)).add_mem hx hz, ?_⟩
      have heq : a + b - f (x + z) = (a - f x) + (b - f z) := by
        rw [map_add]
        ring
      rw [heq]
      exact (J ^ (n + 1 + 1)).add_mem hex hez

end RingHom

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem ideal_power_preservation (I : Ideal A) (J : Ideal B)
    (hf : I ≤ J.comap (algebraMap A B)) :
    ∀ n, ∀ x ∈ (I ^ n : Ideal A), algebraMap A B x ∈ J ^ n := by
  intro n x hx
  exact Ideal.le_comap_pow (algebraMap A B) n (Ideal.pow_right_mono hf n hx)

def idealPowerLayerMap (I : Ideal A) (J : Ideal B)
    (hf : I ≤ J.comap (algebraMap A B)) (n : ℕ) :=
  filtrationLayerMap (Algebra.linearMap A B) (fun n => (I ^ n : Ideal A))
    (fun n => (J ^ n).restrictScalars A) (ideal_power_preservation I J hf) n

theorem layer_surjective_of_corrections
    {R M P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] (f : M →ₗ[R] P)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R P)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n) (n : ℕ)
    (hc : ∀ y ∈ G n, ∃ x ∈ F n, y - f x ∈ G (n + 1)) :
    Function.Surjective (filtrationLayerMap f F G hf n) := by
  intro z
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x, hx, he⟩ := hc y y.property
  refine ⟨Submodule.Quotient.mk (⟨x, hx⟩ : F n), ?_⟩
  apply (Submodule.Quotient.eq ((G (n + 1)).comap (G n).subtype)).mpr
  change f x - (y : P) ∈ G (n + 1)
  simpa -congrConsts only [neg_sub] using (G (n + 1)).neg_mem he

theorem idealPowerLayerMap_surjective (I : Ideal A) (J : Ideal B)
    (hf : I ≤ J.comap (algebraMap A B))
    (hzero : Function.Surjective (idealPowerLayerMap I J hf 0))
    (hone : Function.Surjective (idealPowerLayerMap I J hf 1)) (n : ℕ) :
    Function.Surjective (idealPowerLayerMap I J hf n) := by
  have hres : ∀ y : B, ∃ x : A, y - algebraMap A B x ∈ J := by
    intro y
    obtain ⟨x, _, hx⟩ := correction_of_layer_surjective (Algebra.linearMap A B)
      (fun n => (I ^ n : Ideal A)) (fun n => (J ^ n).restrictScalars A)
      (ideal_power_preservation I J hf) 0 hzero y (by simp -congrConsts)
    exact ⟨x, by simpa -congrConsts using hx⟩
  have hfirst : ∀ y ∈ J, ∃ x ∈ I, y - algebraMap A B x ∈ J ^ 2 := by
    intro y hy
    obtain ⟨x, hx, he⟩ := correction_of_layer_surjective (Algebra.linearMap A B)
      (fun n => (I ^ n : Ideal A)) (fun n => (J ^ n).restrictScalars A)
      (ideal_power_preservation I J hf) 1 hone y (by simpa -congrConsts using hy)
    exact ⟨x, by simpa -congrConsts using hx, by simpa -congrConsts using he⟩
  apply layer_surjective_of_corrections
  exact ideal_power_corrections (algebraMap A B) I J hf hres hfirst n

theorem algebraMap_surjective_of_nilpotent_ideal_layers (I : Ideal A) (J : Ideal B)
    (hf : I ≤ J.comap (algebraMap A B))
    (hzero : Function.Surjective (idealPowerLayerMap I J hf 0))
    (hone : Function.Surjective (idealPowerLayerMap I J hf 1))
    (d : ℕ) (hd : J ^ d = ⊥) : Function.Surjective (algebraMap A B) := by
  apply surjective_of_finite_layers (Algebra.linearMap A B)
    (fun n => (I ^ n : Ideal A)) (fun n => (J ^ n).restrictScalars A)
    (ideal_power_preservation I J hf) d
  · simp -congrConsts
  · simp -congrConsts [hd]
  · intro n _
    exact idealPowerLayerMap_surjective I J hf hzero hone n

theorem ring_length_le_of_residue_and_cotangent (I : Ideal A) (J : Ideal B)
    (hf : I ≤ J.comap (algebraMap A B))
    (hzero : Function.Surjective (idealPowerLayerMap I J hf 0))
    (hone : Function.Surjective (idealPowerLayerMap I J hf 1))
    (d : ℕ) (hd : J ^ d = ⊥) : Module.length B B ≤ Module.length A A := by
  have hsurj := algebraMap_surjective_of_nilpotent_ideal_layers I J hf hzero hone d hd
  rw [← Module.length_eq_of_surjective (M := B) hsurj]
  exact Module.length_le_of_surjective (Algebra.linearMap A B) hsurj

end PiExponentJets.W24

end OAI

end Source012_005

-- Source: OAI.NumberTheory.PiExponent.Jets.CotangentGeneration
section Source012_006


namespace OAI

namespace PiExponentJets.W24

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

theorem corrections_of_mapCotangent_surjective (I : Ideal A) (J : Ideal B)
    (f : A →ₐ[R] B) (hf : I ≤ J.comap f)
    (hs : Function.Surjective (Ideal.mapCotangent I J f hf)) :
    ∀ y ∈ J, ∃ x ∈ I, y - f x ∈ J ^ 2 := by
  intro y hy
  obtain ⟨z, hz⟩ := hs (J.toCotangent ⟨y, hy⟩)
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
  rw [Ideal.mapCotangent_toCotangent] at hz
  have he : f x - y ∈ J ^ 2 := J.toCotangent_eq.mp hz
  exact ⟨x, x.property, by simpa -congrConsts only [neg_sub] using (J ^ 2).neg_mem he⟩

theorem algHom_surjective_of_residue_cotangent
    {K : Type*} [CommRing K] (I : Ideal A) (J : Ideal B)
    (f : A →ₐ[R] B) (hf : I ≤ J.comap f)
    (ρ : A →+* K) (π : B →+* K) (hρ : Function.Surjective ρ)
    (hcomm : π.comp f.toRingHom = ρ) (hJ : J = RingHom.ker π)
    (hs : Function.Surjective (Ideal.mapCotangent I J f hf))
    (d : ℕ) (hd : J ^ d = ⊥) : Function.Surjective f := by
  have hres : ∀ y : B, ∃ x : A, y - f x ∈ J := by
    rw [hJ]
    exact residue_corrections_of_surjective f.toRingHom ρ π hρ hcomm
  have hcor := ideal_power_corrections f.toRingHom I J hf hres
    (corrections_of_mapCotangent_surjective I J f hf hs)
  let : Algebra A B := f.toRingHom.toAlgebra
  apply surjective_of_finite_corrections (Algebra.linearMap A B)
    (fun n => (J ^ n).restrictScalars A) d
  · simp -congrConsts
  · simp -congrConsts [hd]
  · intro n _ y hy
    obtain ⟨x, _, hx⟩ := hcor n y hy
    exact ⟨x, hx⟩

theorem length_le_of_residue_cotangent_map
    {K : Type*} [CommRing K] (I : Ideal A) (J : Ideal B)
    (f : A →ₐ[R] B) (hf : I ≤ J.comap f)
    (ρ : A →+* K) (π : B →+* K) (hρ : Function.Surjective ρ)
    (hcomm : π.comp f.toRingHom = ρ) (hJ : J = RingHom.ker π)
    (hs : Function.Surjective (Ideal.mapCotangent I J f hf))
    (d : ℕ) (hd : J ^ d = ⊥) : Module.length B B ≤ Module.length A A := by
  have hsurj := algHom_surjective_of_residue_cotangent I J f hf ρ π hρ hcomm hJ hs d hd
  let : Algebra A B := f.toRingHom.toAlgebra
  have hsurj' : Function.Surjective (algebraMap A B) := hsurj
  rw [← Module.length_eq_of_surjective (M := B) hsurj']
  exact Module.length_le_of_surjective (Algebra.linearMap A B) hsurj'

end PiExponentJets.W24

end OAI

end Source012_006

-- Source: OAI.NumberTheory.PiExponent.Jets.IntrinsicLength
section Source012_007


namespace OAI

namespace PiExponentJets.W24

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem augmentation_surjective (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k) : Function.Surjective ε :=
  fun k => ⟨algebraMap K A k, hε k⟩

variable [IsLocalRing A]

theorem simple_annihilator_eq_augmentation_kernel (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    Module.annihilator A M = RingHom.ker ε := by
  have hker : (RingHom.ker ε).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ε (augmentation_surjective ε hε)
  exact (IsLocalRing.eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := A)
    (M := M))).trans (IsLocalRing.eq_maximalIdeal hker).symm

theorem simple_smul_eq_augmentation_smul (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [IsSimpleModule A M] (a : A) (x : M) :
    a • x = ε a • x := by
  have ha : a - algebraMap K A (ε a) ∈ Module.annihilator A M := by
    rw [simple_annihilator_eq_augmentation_kernel ε hε]
    rw [RingHom.mem_ker, map_sub, hε, sub_self]
  have hx := Module.mem_annihilator.mp ha x
  exact sub_eq_zero.mp (by simpa -congrConsts only [sub_smul, algebraMap_smul] using hx)

theorem simple_over_coefficient_field (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [IsSimpleModule A M] : IsSimpleModule K M := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨IsSimpleModule.nontrivial A M, ?_⟩
  intro x hx y
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hx y
  refine ⟨ε a, ?_⟩
  change ε a • x = y
  rw [← simple_smul_eq_augmentation_smul ε hε a x]
  exact ha

theorem length_eq_coefficient_length (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) :
    ∀ [Module K M] [IsScalarTower K A M], Module.length A M = Module.length K M := by
  induction hM with
  | of_subsingleton =>
    intro _ _
    simp -congrConsts only [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N hsimple hN ih =>
    intro _ _
    have : IsSimpleModule K (M ⧸ N) := simple_over_coefficient_field ε hε
    have hexact : Function.Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
    have hA := Module.length_eq_add_of_exact N.subtype N.mkQ
      (Submodule.subtype_injective N) (Submodule.mkQ_surjective N) hexact
    have hK := Module.length_eq_add_of_exact (N.subtype.restrictScalars K)
      (N.mkQ.restrictScalars K) (Submodule.subtype_injective N)
      (Submodule.mkQ_surjective N) hexact
    calc
      Module.length A M = Module.length A N + Module.length A (M ⧸ N) := hA
      _ = Module.length K N + Module.length K (M ⧸ N) := by
        rw [ih, Module.length_eq_one A (M ⧸ N), Module.length_eq_one K (M ⧸ N)]
      _ = Module.length K M := hK.symm

theorem module_length_eq_finrank_of_augmentation (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [Module.Finite K M] :
    Module.length A M = Module.finrank K M := by
  have : IsNoetherian A M := isNoetherian_of_tower K inferInstance
  have : IsArtinian A M := isArtinian_of_tower K inferInstance
  have hM : IsFiniteLength A M := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, inferInstance⟩
  rw [length_eq_coefficient_length ε hε hM, Module.length_eq_finrank]

theorem ring_length_eq_finrank_of_augmentation [Module.Finite K A] (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k) :
    Module.length A A = Module.finrank K A :=
  module_length_eq_finrank_of_augmentation ε hε

end PiExponentJets.W24

end OAI

end Source012_007

-- Source: OAI.NumberTheory.PiExponent.Jets.JetGeometry
section Source012_008


namespace OAI

namespace PiExponent.JetGeometry

noncomputable section

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

def weightedIdeal (w : σ → ℕ) (N : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | (N : ℕ∞) ≤ f.weightedOrder w}
  zero_mem' := by simp -congrConsts
  add_mem' hf hg := (le_min hf hg).trans (min_weightedOrder_le_add w)
  smul_mem' a f hf := by
    change (N : ℕ∞) ≤ weightedOrder w (a * f)
    exact hf.trans (le_add_self.trans (le_weightedOrder_mul w))

@[simp] theorem mem_weightedIdeal (w : σ → ℕ) (N : ℕ)
    (f : MvPowerSeries σ R) :
    f ∈ weightedIdeal w N ↔ (N : ℕ∞) ≤ f.weightedOrder w := Iff.rfl

theorem mem_weightedIdeal_iff (w : σ → ℕ) (N : ℕ)
    (f : MvPowerSeries σ R) :
    f ∈ weightedIdeal w N ↔ ∀ d, Finsupp.weight w d < N → coeff d f = 0 := by
  constructor
  · intro hf d hd
    have hd' : (Finsupp.weight w d : ℕ∞) < (N : ℕ∞) := by exact_mod_cast hd
    exact coeff_eq_zero_of_lt_weightedOrder w (hd'.trans_le hf)
  · intro hf
    exact nat_le_weightedOrder w hf

theorem weightedIdeal_mul_le (w : σ → ℕ) (M N : ℕ) :
    (weightedIdeal w M : Ideal (MvPowerSeries σ R)) * weightedIdeal w N ≤
      weightedIdeal w (M + N) := by
  apply Ideal.mul_le.mpr
  intro f hf g hg
  change ((M + N : ℕ) : ℕ∞) ≤ weightedOrder w (f * g)
  rw [Nat.cast_add]
  exact (add_le_add hf hg).trans (le_weightedOrder_mul w)

theorem ideal_pow_le_weightedIdeal (w : σ → ℕ) (I : Ideal (MvPowerSeries σ R))
    (R₀ : ℕ) (hI : I ≤ weightedIdeal w R₀) (n : ℕ) :
    I ^ n ≤ weightedIdeal w (n * R₀) := by
  induction n with
  | zero =>
      intro f hf
      change ((0 * R₀ : ℕ) : ℕ∞) ≤ weightedOrder w f
      simp -congrConsts
  | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      apply Ideal.mul_le.mpr
      intro f hf g hg
      exact (Ideal.mul_le.mp (weightedIdeal_mul_le w (n * R₀) R₀)) f (ih hf) g (hI hg)

def coordinatePowerIdeal (e : σ → ℕ) : Ideal (MvPowerSeries σ R) :=
  Ideal.span (Set.range (fun i => (X i : MvPowerSeries σ R) ^ e i))

theorem X_pow_mem_weightedIdeal (w e : σ → ℕ) (R₀ : ℕ)
    (he : ∀ i, R₀ ≤ e i * w i) (i : σ) :
    (X i : MvPowerSeries σ R) ^ e i ∈ weightedIdeal w R₀ := by
  classical
  apply (mem_weightedIdeal_iff w R₀ _).mpr
  intro d hd
  rw [coeff_X_pow]
  split_ifs with h
  · subst d
    have hweight : Finsupp.weight w (Finsupp.single i (e i)) = e i * w i := by
      simp -congrConsts [Finsupp.weight]
    rw [hweight] at hd
    exact False.elim ((not_lt_of_ge (he i)) hd)
  · rfl

theorem coordinatePowerIdeal_pow_le (w e : σ → ℕ) (R₀ : ℕ)
    (he : ∀ i, R₀ ≤ e i * w i) (n : ℕ) :
    (coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n ≤
      weightedIdeal w (n * R₀) := by
  apply ideal_pow_le_weightedIdeal w _ R₀ _ n
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact X_pow_mem_weightedIdeal w e R₀ he i

theorem quotient_surjective_of_le {A α : Type*} [CommRing A]
    (I J : Ideal A) (hIJ : I ≤ J) (f : α → A)
    (hf : Function.Surjective (fun a => Ideal.Quotient.mk I (f a))) :
    Function.Surjective (fun a => Ideal.Quotient.mk J (f a)) := by
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.factor_surjective hIJ y
  obtain ⟨a, ha⟩ := hf x
  refine ⟨a, ?_⟩
  rw [← hx, ← ha]
  exact (Ideal.Quotient.factor_mk hIJ (f a)).symm

def CoefficientPacket (w : σ → ℕ) (N : ℕ) :=
  {d : σ →₀ ℕ // Finsupp.weight w d < N} → R

def coefficientPacket (w : σ → ℕ) (N : ℕ) (f : MvPowerSeries σ R) :
    CoefficientPacket (R := R) w N := fun d => coeff d.val f

theorem coefficientPacket_surjective_of_quotient {α : Type*}
    (w : σ → ℕ) (N : ℕ) (I : Ideal (MvPowerSeries σ R))
    (hI : I ≤ weightedIdeal w N) (f : α → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a => Ideal.Quotient.mk I (f a))) :
    Function.Surjective (fun a => coefficientPacket w N (f a)) := by
  classical
  intro packet
  let F : MvPowerSeries σ R := fun d =>
    if hd : Finsupp.weight w d < N then packet ⟨d, hd⟩ else 0
  obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk I F)
  have hdiff : f a - F ∈ weightedIdeal w N :=
    hI (Ideal.Quotient.eq.mp ha)
  refine ⟨a, ?_⟩
  funext d
  have hzero := (mem_weightedIdeal_iff w N (f a - F)).mp hdiff d.val d.property
  rw [map_sub, sub_eq_zero] at hzero
  change coeff d.val (f a) = packet d
  rw [hzero]
  change (if hd : Finsupp.weight w d.val < N then packet ⟨d.val, hd⟩ else 0) = packet d
  simp -congrConsts only [dif_pos d.property]

theorem coefficientPacket_surjective_of_coordinatePowerIdeal {α : Type*}
    (w e : σ → ℕ) (R₀ : ℕ) (he : ∀ i, R₀ ≤ e i * w i)
    (n : ℕ) (f : α → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a =>
      Ideal.Quotient.mk ((coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n) (f a))) :
    Function.Surjective (fun a => coefficientPacket w (n * R₀) (f a)) :=
  coefficientPacket_surjective_of_quotient w (n * R₀) _
    (coordinatePowerIdeal_pow_le w e R₀ he n) f hf

theorem rational_weight_nonneg (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (d : σ →₀ ℕ) : 0 ≤ Finsupp.weight v d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg (fun i _ => nsmul_nonneg (hv i) (d i))

def rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ) :
    Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ d, Finsupp.weight v d < H → coeff d f = 0}
  zero_mem' := by simp -congrConsts
  add_mem' hf hg := by
    intro d hd
    rw [map_add, hf d hd, hg d hd, add_zero]
  smul_mem' a f hf := by
    classical
    intro d hd
    change coeff d (a * f) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have he : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hw : Finsupp.weight v ij.2 ≤ Finsupp.weight v d := by
      rw [← he, map_add]
      exact le_add_of_nonneg_left (rational_weight_nonneg v hv ij.1)
    rw [hf ij.2 (hw.trans_lt hd), mul_zero]

@[simp] theorem mem_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (H : ℚ) (f : MvPowerSeries σ R) :
    f ∈ rationalWeightedIdeal v hv H ↔
      ∀ d, Finsupp.weight v d < H → coeff d f = 0 := Iff.rfl

theorem rationalWeightedIdeal_mul_le (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (H K : ℚ) :
    (rationalWeightedIdeal v hv H : Ideal (MvPowerSeries σ R)) *
      rationalWeightedIdeal v hv K ≤ rationalWeightedIdeal v hv (H + K) := by
  classical
  apply Ideal.mul_le.mpr
  intro f hf g hg d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have he : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hfirst : Finsupp.weight v ij.1 < H
  · rw [hf ij.1 hfirst, zero_mul]
  · have hsecond : Finsupp.weight v ij.2 < K := by
      apply lt_of_not_ge
      intro hsecond
      have hsum := add_le_add (le_of_not_gt hfirst) hsecond
      rw [← map_add, he] at hsum
      exact (not_le_of_gt hd) hsum
    rw [hg ij.2 hsecond, mul_zero]

theorem ideal_pow_le_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (I : Ideal (MvPowerSeries σ R)) (H : ℚ)
    (hI : I ≤ rationalWeightedIdeal v hv H) (n : ℕ) :
    I ^ n ≤ rationalWeightedIdeal v hv (n * H) := by
  induction n with
  | zero =>
      intro f hf d hd
      have hzero := rational_weight_nonneg v hv d
      simp -congrConsts only [Nat.cast_zero, zero_mul] at hd
      exact False.elim ((not_lt_of_ge hzero) hd)
  | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      apply Ideal.mul_le.mpr
      intro f hf g hg
      exact (Ideal.mul_le.mp (rationalWeightedIdeal_mul_le v hv (n * H) H))
        f (ih hf) g (hI hg)

theorem coordinatePowerIdeal_pow_le_rational (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (e : σ → ℕ) (H : ℚ) (he : ∀ i, H ≤ (e i : ℚ) * v i) (n : ℕ) :
    (coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n ≤
      rationalWeightedIdeal v hv (n * H) := by
  classical
  apply ideal_pow_le_rationalWeightedIdeal v hv _ H _ n
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩ d hd
  rw [coeff_X_pow]
  split_ifs with h
  · subst d
    rw [Finsupp.weight_single, nsmul_eq_mul] at hd
    exact False.elim ((not_lt_of_ge (he i)) hd)
  · rfl

def RationalCoefficientPacket (v : σ → ℚ) (H : ℚ) :=
  {d : σ →₀ ℕ // Finsupp.weight v d < H} → R

def rationalCoefficientPacket (v : σ → ℚ) (H : ℚ) (f : MvPowerSeries σ R) :
    RationalCoefficientPacket (R := R) v H := fun d => coeff d.val f

theorem rationalCoefficientPacket_surjective_of_coordinatePowerIdeal {α : Type*}
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (e : σ → ℕ) (H : ℚ)
    (he : ∀ i, H ≤ (e i : ℚ) * v i) (n : ℕ)
    (f : α → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a =>
      Ideal.Quotient.mk ((coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n) (f a))) :
    Function.Surjective (fun a => rationalCoefficientPacket v (n * H) (f a)) := by
  classical
  intro packet
  let F : MvPowerSeries σ R := fun d =>
    if hd : Finsupp.weight v d < n * H then packet ⟨d, hd⟩ else 0
  obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk _ F)
  have hdiff : f a - F ∈ rationalWeightedIdeal v hv (n * H) :=
    coordinatePowerIdeal_pow_le_rational v hv e H he n (Ideal.Quotient.eq.mp ha)
  refine ⟨a, ?_⟩
  funext d
  have hzero := hdiff d.val d.property
  rw [map_sub, sub_eq_zero] at hzero
  change coeff d.val (f a) = packet d
  rw [hzero]
  change (if hd : Finsupp.weight v d.val < n * H then packet ⟨d.val, hd⟩ else 0) = packet d
  simp -congrConsts only [dif_pos d.property]

theorem rationalCoefficientPackets_surjective_of_coordinatePowerIdeal {α J : Type*}
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (e : σ → ℕ) (H : ℚ)
    (he : ∀ i, H ≤ (e i : ℚ) * v i) (n : ℕ)
    (f : α → J → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a j =>
      Ideal.Quotient.mk ((coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n) (f a j))) :
    Function.Surjective (fun a j => rationalCoefficientPacket v (n * H) (f a j)) := by
  classical
  intro packets
  let F : J → MvPowerSeries σ R := fun j d =>
    if hd : Finsupp.weight v d < n * H then packets j ⟨d, hd⟩ else 0
  obtain ⟨a, ha⟩ := hf (fun j => Ideal.Quotient.mk _ (F j))
  refine ⟨a, ?_⟩
  funext j d
  have hdiff : f a j - F j ∈ rationalWeightedIdeal v hv (n * H) :=
    coordinatePowerIdeal_pow_le_rational v hv e H he n
      (Ideal.Quotient.eq.mp (congrFun ha j))
  have hzero := hdiff d.val d.property
  rw [map_sub, sub_eq_zero] at hzero
  change coeff d.val (f a j) = packets j d
  rw [hzero]
  change (if hd : Finsupp.weight v d.val < n * H then packets j ⟨d.val, hd⟩ else 0) = packets j d
  simp -congrConsts only [dif_pos d.property]

end

end PiExponent.JetGeometry

end OAI

end Source012_008

-- Source: OAI.NumberTheory.PiExponent.Jets.TransverseMultiplicity
section Source012_009


namespace OAI

namespace PiExponentApprox.TransverseMultiplicity

noncomputable section

open MvPowerSeries

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]

def RectIndex (n : σ → ℕ) := {d : σ →₀ ℕ // ∀ i, d i < n i}

def rectangularIdeal (n : σ → ℕ) : Ideal (MvPowerSeries σ K) where
  carrier := {f | ∀ d, (∀ i, d i < n i) → coeff d f = 0}
  zero_mem' := by intro d hd; exact map_zero _
  add_mem' := by
    intro f g hf hg d hd
    rw [map_add, hf d hd, hg d hd, zero_add]
  smul_mem' := by
    intro a f hf d hd
    change coeff d (a * f) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have heq : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hb : ∀ i, ab.2 i < n i := by
      intro i
      have hdi := hd i
      rw [← heq, Finsupp.add_apply] at hdi
      omega
    rw [hf ab.2 hb, mul_zero]

def rectangularPacket (n : σ → ℕ) :
    MvPowerSeries σ K →ₗ[K] (RectIndex n → K) where
  toFun f d := coeff d.val f
  map_add' f g := by ext d; exact map_add _ _ _
  map_smul' a f := by ext d; exact map_smul _ _ _

omit [DecidableEq σ] in
theorem rectangularPacket_surjective (n : σ → ℕ) :
    Function.Surjective (rectangularPacket (K := K) n) := by
  classical
  intro packet
  let f : MvPowerSeries σ K := fun d =>
    if hd : ∀ i, d i < n i then packet ⟨d, hd⟩ else 0
  refine ⟨f, ?_⟩
  funext d
  change (if hd : ∀ i, d.val i < n i then packet ⟨d.val, hd⟩ else 0) = packet d
  simp -congrConsts only [dif_pos d.property]
  exact congrArg packet (Subtype.ext rfl)

def rectangularQuotientCoefficients (n : σ → ℕ) :
    (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) →ₗ[K] (RectIndex n → K) :=
  Submodule.liftQ ((rectangularIdeal (K := K) n).restrictScalars K)
    (rectangularPacket n) (by
      intro f hf
      change rectangularPacket n f = 0
      funext d
      exact hf d.val d.property)

omit [Fintype σ] in
@[simp] theorem rectangularQuotientCoefficients_mk (n : σ → ℕ)
    (f : MvPowerSeries σ K) (d : RectIndex n) :
    rectangularQuotientCoefficients (K := K) n (Ideal.Quotient.mk (rectangularIdeal (K := K) n) f) d =
      coeff d.val f := rfl

theorem rectangularQuotientCoefficients_bijective (n : σ → ℕ) :
    Function.Bijective (rectangularQuotientCoefficients (K := K) n) := by
  constructor
  · intro a b hab
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    intro d hd
    have hc := congrFun hab (⟨d, hd⟩ : RectIndex n)
    change coeff d f = coeff d g at hc
    rw [map_sub, hc, sub_self]
  · intro packet
    obtain ⟨f, hf⟩ := rectangularPacket_surjective (K := K) n packet
    exact ⟨Ideal.Quotient.mk (rectangularIdeal (K := K) n) f, hf⟩

def rectangularQuotientEquiv (n : σ → ℕ) :
    (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) ≃ₗ[K] (RectIndex n → K) :=
  LinearEquiv.ofBijective (rectangularQuotientCoefficients n)
    (rectangularQuotientCoefficients_bijective n)

def rectIndexEquiv (n : σ → ℕ) : RectIndex n ≃ (∀ i, Fin (n i)) where
  toFun d i := ⟨d.val i, d.property i⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun i => (a i).val), by
    intro i
    exact (a i).isLt⟩
  left_inv d := by
    apply Subtype.ext
    exact Finsupp.ext fun i => rfl
  right_inv a := by
    funext i
    apply Fin.ext
    rfl

instance rectIndexFintype (n : σ → ℕ) : Fintype (RectIndex n) :=
  Fintype.ofEquiv (∀ i, Fin (n i)) (rectIndexEquiv n).symm

theorem card_rectIndex (n : σ → ℕ) : Fintype.card (RectIndex n) = ∏ i, n i := by
  rw [Fintype.card_congr (rectIndexEquiv n), Fintype.card_pi]
  simp -congrConsts only [Fintype.card_fin]

instance rectangularQuotientFinite (n : σ → ℕ) :
    Module.Finite K (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) :=
  Module.Finite.equiv (rectangularQuotientEquiv n).symm

theorem finrank_rectangularQuotient (n : σ → ℕ) :
    Module.finrank K (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) = ∏ i, n i := by
  rw [(rectangularQuotientEquiv (K := K) n).finrank_eq,
    Module.finrank_fintype_fun_eq_card, card_rectIndex]

def rectangularAugmentation (n : σ → ℕ) (hn : ∀ i, 0 < n i) :
    (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) →+* K :=
  Ideal.Quotient.lift (rectangularIdeal (K := K) n)
    (constantCoeff : MvPowerSeries σ K →+* K) (by
    intro f hf
    change coeff 0 f = 0
    exact hf 0 hn)

omit [Fintype σ] in
@[simp] theorem rectangularAugmentation_mk (n : σ → ℕ) (hn : ∀ i, 0 < n i)
    (f : MvPowerSeries σ K) :
    rectangularAugmentation (K := K) n hn
      (Ideal.Quotient.mk (rectangularIdeal (K := K) n) f) = constantCoeff f := rfl

omit [Fintype σ] in
@[simp] theorem rectangularAugmentation_algebraMap (n : σ → ℕ) (hn : ∀ i, 0 < n i)
    (a : K) : rectangularAugmentation (K := K) n hn
      (algebraMap K (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) a) = a := by
  change constantCoeff (C a : MvPowerSeries σ K) = a
  exact constantCoeff_C a

omit [Fintype σ] in
theorem rectangularQuotient_isLocal (n : σ → ℕ) (hn : ∀ i, 0 < n i) :
    IsLocalRing (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) := by
  let := (rectangularAugmentation (K := K) n hn).domain_nontrivial
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (rectangularIdeal (K := K) n))
    Ideal.Quotient.mk_surjective

theorem ordinaryIdeal_le_rectangularIdeal (n : σ → ℕ) :
    PiExponent.JetGeometry.weightedIdeal (fun _ : σ => 1) (1 + ∑ i, n i) ≤
      rectangularIdeal (K := K) n := by
  intro f hf d hd
  apply (PiExponent.JetGeometry.mem_weightedIdeal_iff _ _ f).mp hf d
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  have hsum : (∑ i, d i) ≤ ∑ i, n i :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt (hd i)
  omega

omit [Fintype σ] [DecidableEq σ] in
theorem ordinaryOneIdeal_eq_constantKernel :
    (PiExponent.JetGeometry.weightedIdeal (fun _ : σ => 1) 1 :
      Ideal (MvPowerSeries σ K)) = RingHom.ker constantCoeff := by
  ext f
  change (1 : ℕ∞) ≤ f.order ↔ constantCoeff f = 0
  exact one_le_order_iff_constCoeff_eq_zero

omit [Fintype σ] in
theorem rectangularAugmentation_ker_eq_map (n : σ → ℕ) (hn : ∀ i, 0 < n i) :
    RingHom.ker (rectangularAugmentation (K := K) n hn) =
      Ideal.map (Ideal.Quotient.mk (rectangularIdeal (K := K) n))
        (PiExponent.JetGeometry.weightedIdeal (fun _ : σ => 1) 1) := by
  rw [ordinaryOneIdeal_eq_constantKernel]
  let q := Ideal.Quotient.mk (rectangularIdeal (K := K) n)
  have hker : Ideal.comap q (RingHom.ker (rectangularAugmentation (K := K) n hn)) =
      RingHom.ker (constantCoeff : MvPowerSeries σ K →+* K) := by
    ext f
    rfl
  rw [← hker, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]

theorem rectangularAugmentation_ker_pow (n : σ → ℕ) (hn : ∀ i, 0 < n i) :
    (RingHom.ker (rectangularAugmentation (K := K) n hn)) ^ (1 + ∑ i, n i) = ⊥ := by
  rw [rectangularAugmentation_ker_eq_map, ← Ideal.map_pow]
  apply le_antisymm _ bot_le
  calc
    _ ≤ Ideal.map (Ideal.Quotient.mk (rectangularIdeal (K := K) n))
          (PiExponent.JetGeometry.weightedIdeal (fun _ : σ => 1) (1 + ∑ i, n i)) := by
      apply Ideal.map_mono
      simpa -congrConsts only [Nat.mul_one] using
        PiExponent.JetGeometry.ideal_pow_le_weightedIdeal (R := K) (fun _ : σ => 1)
          (PiExponent.JetGeometry.weightedIdeal (fun _ : σ => 1) 1) 1 le_rfl (1 + ∑ i, n i)
    _ ≤ Ideal.map (Ideal.Quotient.mk (rectangularIdeal (K := K) n))
          (rectangularIdeal (K := K) n) :=
      Ideal.map_mono (ordinaryIdeal_le_rectangularIdeal n)
    _ = ⊥ := Ideal.map_quotient_self _

theorem length_rectangularQuotient (n : σ → ℕ) (hn : ∀ i, 0 < n i) :
    Module.length (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n)
      (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) = (∏ i, n i : ℕ) := by
  let := (rectangularAugmentation (K := K) n hn).domain_nontrivial
  let := rectangularQuotient_isLocal (K := K) n hn
  rw [PiExponentJets.W24.ring_length_eq_finrank_of_augmentation
    (rectangularAugmentation (K := K) n hn)
    (rectangularAugmentation_algebraMap n hn), finrank_rectangularQuotient]

def rectangularTaylorFactor {A : Type*} [CommRing A] (n : σ → ℕ)
    (I : Ideal A) (tau : A →+* MvPowerSeries σ K)
    (hvanish : ∀ a ∈ I, ∀ d, (∀ i, d i < n i) → coeff d (tau a) = 0) :
    (A ⧸ I) →+* (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) :=
  Ideal.Quotient.lift I
    ((Ideal.Quotient.mk (rectangularIdeal (K := K) n)).comp tau)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hvanish a ha))

omit [Fintype σ] in
@[simp] theorem rectangularTaylorFactor_mk {A : Type*} [CommRing A]
    (n : σ → ℕ) (I : Ideal A) (tau : A →+* MvPowerSeries σ K)
    (hvanish : ∀ a ∈ I, ∀ d, (∀ i, d i < n i) → coeff d (tau a) = 0)
    (a : A) : rectangularTaylorFactor n I tau hvanish (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (rectangularIdeal (K := K) n) (tau a) := rfl

theorem rectangular_length_le_of_residue_cotangent
    {A C : Type*} [CommRing A] [CommRing C] [Algebra C A]
    (n : σ → ℕ) (hn : ∀ i, 0 < n i)
    [Algebra C (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n)]
    (P : Ideal A)
    (f : A →ₐ[C] (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n))
    (rho : A →+* K) (hrho : Function.Surjective rho)
    (hcomm : (rectangularAugmentation (K := K) n hn).comp f.toRingHom = rho)
    (hf : P ≤ (RingHom.ker (rectangularAugmentation (K := K) n hn)).comap f)
    (hCot : Function.Surjective
      (Ideal.mapCotangent P (RingHom.ker (rectangularAugmentation (K := K) n hn)) f hf)) :
    (∏ i, n i : ℕ) ≤ Module.length A A := by
  have hlength := PiExponentJets.W24.length_le_of_residue_cotangent_map
    P (RingHom.ker (rectangularAugmentation (K := K) n hn)) f hf
    rho (rectangularAugmentation (K := K) n hn) hrho hcomm rfl hCot
    (1 + ∑ i, n i) (rectangularAugmentation_ker_pow n hn)
  rw [length_rectangularQuotient n hn] at hlength
  exact hlength

theorem rectangular_quotient_length_le_of_residue_cotangent
    {A C : Type*} [CommRing A] [CommRing C] [Algebra C A]
    (n : σ → ℕ) (hn : ∀ i, 0 < n i)
    [Algebra C (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n)]
    (P I : Ideal A)
    (f : A →ₐ[C] (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n))
    (rho : A →+* K) (hrho : Function.Surjective rho)
    (hcomm : (rectangularAugmentation (K := K) n hn).comp f.toRingHom = rho)
    (hf : P ≤ (RingHom.ker (rectangularAugmentation (K := K) n hn)).comap f)
    (hCot : Function.Surjective
      (Ideal.mapCotangent P (RingHom.ker (rectangularAugmentation (K := K) n hn)) f hf))
    (hI : I ≤ RingHom.ker f.toRingHom) :
    (∏ i, n i : ℕ) ≤ Module.length A (A ⧸ I) := by
  let B := MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n
  have hs := PiExponentJets.W24.algHom_surjective_of_residue_cotangent
    P (RingHom.ker (rectangularAugmentation (K := K) n hn)) f hf
    rho (rectangularAugmentation (K := K) n hn) hrho hcomm rfl hCot
    (1 + ∑ i, n i) (rectangularAugmentation_ker_pow n hn)
  let g : (A ⧸ I) →+* B := Ideal.Quotient.lift I f.toRingHom hI
  have hg : Function.Surjective g :=
    Ideal.Quotient.lift_surjective_of_surjective I hI hs
  let : Algebra (A ⧸ I) B := g.toAlgebra
  have hg' : Function.Surjective (algebraMap (A ⧸ I) B) := hg
  have hlength : Module.length B B ≤ Module.length (A ⧸ I) (A ⧸ I) := by
    rw [← Module.length_eq_of_surjective (M := B) hg']
    exact Module.length_le_of_surjective (Algebra.linearMap (A ⧸ I) B) hg'
  rw [Module.length_eq_of_surjective (R := A ⧸ I) (M := A ⧸ I)
    (Ideal.Quotient.mk_surjective : Function.Surjective (algebraMap A (A ⧸ I)))]
  rw [length_rectangularQuotient n hn] at hlength
  exact hlength

def rectangularTaylorAlgHom {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℚ K]
    (n : σ → ℕ) (tau : A →+* MvPowerSeries σ K) :
    A →ₐ[ℚ] (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) :=
  ((Ideal.Quotient.mk (rectangularIdeal (K := K) n)).comp tau).toRatAlgHom

omit [Fintype σ] in
@[simp] theorem rectangularTaylorAlgHom_apply {A : Type*}
    [CommRing A] [Algebra ℚ A] [Algebra ℚ K]
    (n : σ → ℕ) (tau : A →+* MvPowerSeries σ K) (a : A) :
    rectangularTaylorAlgHom n tau a =
      Ideal.Quotient.mk (rectangularIdeal (K := K) n) (tau a) := rfl

omit [Fintype σ] in
theorem rectangularTaylorAlgHom_augmentation {A : Type*}
    [CommRing A] [Algebra ℚ A] [Algebra ℚ K]
    (n : σ → ℕ) (hn : ∀ i, 0 < n i) (tau : A →+* MvPowerSeries σ K)
    (rho : A →+* K) (hconstant : ∀ a, constantCoeff (tau a) = rho a) :
    (rectangularAugmentation (K := K) n hn).comp
      (rectangularTaylorAlgHom n tau).toRingHom = rho := by
  ext a
  exact hconstant a

omit [Fintype σ] in
theorem rectangularTaylorAlgHom_maps_residueIdeal {A : Type*}
    [CommRing A] [Algebra ℚ A] [Algebra ℚ K]
    (n : σ → ℕ) (hn : ∀ i, 0 < n i) (tau : A →+* MvPowerSeries σ K)
    (rho : A →+* K) (hconstant : ∀ a, constantCoeff (tau a) = rho a)
    (P : Ideal A) (hP : P ≤ RingHom.ker rho) :
    P ≤ (RingHom.ker (rectangularAugmentation (K := K) n hn)).comap
      (rectangularTaylorAlgHom n tau) := by
  intro a ha
  change constantCoeff (tau a) = 0
  rw [hconstant]
  exact hP ha

theorem rectangularTaylor_length_lower {A : Type*}
    [CommRing A] [Algebra ℚ A] [Algebra ℚ K]
    (n : σ → ℕ) (hn : ∀ i, 0 < n i) (tau : A →+* MvPowerSeries σ K)
    (rho : A →+* K) (hrho : Function.Surjective rho)
    (hconstant : ∀ a, constantCoeff (tau a) = rho a)
    (P I : Ideal A) (hP : P ≤ RingHom.ker rho)
    (hCot : Function.Surjective
      (Ideal.mapCotangent P (RingHom.ker (rectangularAugmentation (K := K) n hn))
        (rectangularTaylorAlgHom n tau)
        (rectangularTaylorAlgHom_maps_residueIdeal n hn tau rho hconstant P hP)))
    (hvanish : ∀ a ∈ I, ∀ d, (∀ i, d i < n i) → coeff d (tau a) = 0) :
    (∏ i, n i : ℕ) ≤ Module.length A (A ⧸ I) := by
  apply rectangular_quotient_length_le_of_residue_cotangent n hn P I
    (rectangularTaylorAlgHom n tau) rho hrho
    (rectangularTaylorAlgHom_augmentation n hn tau rho hconstant)
    (rectangularTaylorAlgHom_maps_residueIdeal n hn tau rho hconstant P hP) hCot
  intro a ha
  change Ideal.Quotient.mk (rectangularIdeal (K := K) n) (tau a) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hvanish a ha)

def localizedTaylorMap {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a)) :
    L →+* MvPowerSeries σ K :=
  IsLocalization.lift (M := M) (S := L) (g := tau) (fun s : M => by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hconstant]
    exact (IsLocalization.map_units L s).map rho)

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem localizedTaylorMap_algebraMap {A L : Type*}
    [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a)) (a : A) :
    localizedTaylorMap M tau rho hconstant (algebraMap A L a) = tau a := by
  simp -congrConsts only [localizedTaylorMap, IsLocalization.lift_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem localizedTaylorMap_constant {A L : Type*}
    [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a)) :
    (constantCoeff : MvPowerSeries σ K →+* K).comp
      (localizedTaylorMap M tau rho hconstant) = rho := by
  apply IsLocalization.ringHom_ext M
  ext a
  simp -congrConsts only [RingHom.comp_apply, localizedTaylorMap_algebraMap]
  exact hconstant a

omit [Fintype σ] [DecidableEq σ] in
theorem linearCoefficient_mul (i : σ) (f g : MvPowerSeries σ K) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
      constantCoeff g * coeff (Finsupp.single i 1) f := by
  have h (p : MvPowerSeries σ K) :
      constantCoeff (MvPowerSeries.pderiv _ i p) = coeff (Finsupp.single i 1) p := by
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
    simp -congrConsts
  rw [← h, (MvPowerSeries.pderiv _ i).leibniz]
  simp -congrConsts only [smul_eq_mul, map_add, map_mul, h]

omit [Fintype σ] [DecidableEq σ] in
theorem localizedTaylorMap_linearCoefficient {A L : Type*}
    [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a))
    (i : σ) (d : L → K)
    (hd : ∀ x y, d (x * y) = rho x * d y + rho y * d x)
    (ha : ∀ a, coeff (Finsupp.single i 1) (tau a) = d (algebraMap A L a))
    (x : L) :
    coeff (Finsupp.single i 1) (localizedTaylorMap M tau rho hconstant x) = d x := by
  obtain ⟨a, s, hs⟩ := IsLocalization.exists_mk'_eq M x
  have heq : x * algebraMap A L s = algebraMap A L a :=
    (IsLocalization.mk'_eq_iff_eq_mul.mp hs).symm
  have hc0 (y : L) :
      constantCoeff (localizedTaylorMap M tau rho hconstant y) = rho y :=
    RingHom.congr_fun (localizedTaylorMap_constant M tau rho hconstant) y
  have hc := congrArg
    (fun y => coeff (Finsupp.single i 1) (localizedTaylorMap M tau rho hconstant y)) heq
  rw [map_mul, linearCoefficient_mul, hc0, hc0,
    localizedTaylorMap_algebraMap, localizedTaylorMap_algebraMap, ha, ha] at hc
  have hd' := hd x (algebraMap A L s)
  rw [heq] at hd'
  have he : rho (algebraMap A L s) *
      coeff (Finsupp.single i 1) (localizedTaylorMap M tau rho hconstant x) =
        rho (algebraMap A L s) * d x := by
    exact add_left_cancel (hc.trans hd')
  exact mul_left_cancel₀ ((IsLocalization.map_units L s).map rho).ne_zero he

omit [Fintype σ] in
theorem localizedTaylorMap_ideal_le {A L : Type*}
    [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a))
    (n : σ → ℕ) (I : Ideal A)
    (hvanish : ∀ a ∈ I, ∀ d, (∀ i, d i < n i) → coeff d (tau a) = 0) :
    I.map (algebraMap A L) ≤
      (rectangularIdeal (K := K) n).comap (localizedTaylorMap M tau rho hconstant) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change localizedTaylorMap M tau rho hconstant (algebraMap A L a) ∈ rectangularIdeal n
  rw [localizedTaylorMap_algebraMap]
  exact hvanish a ha

def localizedRectangularTaylorFactor {A L : Type*}
    [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a))
    (n : σ → ℕ) (I : Ideal A)
    (hvanish : ∀ a ∈ I, ∀ d, (∀ i, d i < n i) → coeff d (tau a) = 0) :
    (L ⧸ I.map (algebraMap A L)) →+*
      (MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n) :=
  rectangularTaylorFactor n (I.map (algebraMap A L))
    (localizedTaylorMap M tau rho hconstant)
    (localizedTaylorMap_ideal_le M tau rho hconstant n I hvanish)

omit [Fintype σ] in
@[simp] theorem localizedRectangularTaylorFactor_mk {A L : Type*}
    [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L]
    (tau : A →+* MvPowerSeries σ K) (rho : L →+* K)
    (hconstant : ∀ a, constantCoeff (tau a) = rho (algebraMap A L a))
    (n : σ → ℕ) (I : Ideal A)
    (hvanish : ∀ a ∈ I, ∀ d, (∀ i, d i < n i) → coeff d (tau a) = 0) (a : A) :
    localizedRectangularTaylorFactor M tau rho hconstant n I hvanish
      (Ideal.Quotient.mk (I.map (algebraMap A L)) (algebraMap A L a)) =
        Ideal.Quotient.mk (rectangularIdeal (K := K) n) (tau a) := by
  change Ideal.Quotient.mk (rectangularIdeal (K := K) n)
    (localizedTaylorMap M tau rho hconstant (algebraMap A L a)) = _
  rw [localizedTaylorMap_algebraMap]

end
end PiExponentApprox.TransverseMultiplicity

end OAI

end Source012_009

-- Source: OAI.NumberTheory.PiExponent.Jets.TransverseWeightedMultiplicity
section Source012_010


namespace OAI

noncomputable section
namespace PiExponent.TransverseWeightedMultiplicity

open scoped BigOperators

theorem eventually_uniform_rectangularCutoff_two_le (m : ℕ)
    (cost : Fin (m + 1) → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ k : ℕ, 0 < k → k ≤ m →
      ∀ B : Fin k → Fin (m + 1), ∀ i,
        2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i := by
  have ht : Filter.Tendsto (fun N : ℝ => epsilon * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hepsilon
  have hb : ∀ᶠ N : ℝ in Filter.atTop, ∀ j : Fin (m + 1),
      (m : ℝ) * cost j < epsilon * N :=
    Filter.eventually_all.mpr (fun j =>
      ht.eventually (Filter.eventually_gt_atTop ((m : ℝ) * cost j)))
  filter_upwards [hb] with N hN
  intro k hk hkm B i
  have hdim : (k : ℝ) ≤ m := by exact_mod_cast hkm
  apply two_le_rectangularCutoff hk (fun j => cost (B j)) (fun j => hcost _) i
  exact (mul_le_mul_of_nonneg_right hdim (hcost _).le).trans_lt (hN (B i))

theorem rectangularCutoff_budget {k : ℕ} (hk : 0 < k)
    (kappa : Fin k → ℝ) (hkappa : ∀ i, 0 < kappa i)
    (T : ℝ) (hT : 0 < T) :
    ∑ i, ((rectangularCutoff kappa T i - 1 : ℕ) : ℝ) * kappa i ≤ T := by
  have hpos := rectangularCutoff_pos hk kappa hkappa hT
  have hlt : ∀ i, rectangularCutoff kappa T i - 1 < rectangularCutoff kappa T i := by
    intro i
    exact Nat.sub_lt (hpos i) (by norm_num)
  have h := rectangularCutoff_weight_lt hk kappa hkappa
    (fun i => rectangularCutoff kappa T i - 1) hlt
  simpa -congrConsts only [mul_comm] using h.le

theorem rectangular_weight_product_comparison {k : ℕ} (hk : 0 < k)
    (rho kappa : Fin k → ℝ) (epsilon N L : ℝ)
    (hrho : ∀ i, 0 < rho i) (hkappa : ∀ i, 0 < kappa i)
    (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hlower : (epsilon * N) ^ k / ((k : ℝ) ^ k * ∏ i, kappa i) ≤ L)
    (hupper : L ≤ N ^ k / ∏ i, rho i) :
    (∏ i, rho i) ≤ (k : ℝ) ^ k * (∏ i, kappa i) / epsilon ^ k := by
  have hA : 0 < ∏ i, rho i := Finset.prod_pos (fun i _ => hrho i)
  have hB : 0 < (k : ℝ) ^ k * ∏ i, kappa i :=
    mul_pos (pow_pos (by exact_mod_cast hk) _) (Finset.prod_pos (fun i _ => hkappa i))
  have h := (div_le_div_iff₀ hB hA).mp (hlower.trans hupper)
  rw [mul_pow] at h
  apply (le_div_iff₀ (pow_pos hepsilon k)).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos hN k)).mp
  calc
    N ^ k * ((∏ i, rho i) * epsilon ^ k) =
        epsilon ^ k * N ^ k * ∏ i, rho i := by ring
    _ ≤ N ^ k * ((k : ℝ) ^ k * ∏ i, kappa i) := h

theorem weight_comparison_of_rectangular_count {k : ℕ} (hk : 0 < k)
    (rho kappa : Fin k → ℝ) (epsilon N : ℝ) (L : ℕ)
    (hrho : ∀ i, 0 < rho i) (hkappa : ∀ i, 0 < kappa i)
    (hepsilon : 0 < epsilon) (hN : 0 < N)
    (hlower : (∏ i, rectangularCutoff kappa (epsilon * N) i : ℕ) ≤ L)
    (hupper : (L : ℝ) ≤ N ^ k / ∏ i, rho i) :
    (∏ i, rho i) ≤ (k : ℝ) ^ k * (∏ i, kappa i) / epsilon ^ k := by
  apply rectangular_weight_product_comparison hk rho kappa epsilon N L
    hrho hkappa hepsilon hN _ hupper
  have hv := rectangularCutoff_product_lower hk kappa hkappa (mul_pos hepsilon hN)
  apply hv.trans
  exact_mod_cast hlower

theorem rectangular_comparison_le_separation_constant {m k : ℕ}
    (hkm : k ≤ m) (kappa : Fin k → ℝ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkappa : ∀ i, 0 ≤ kappa i) :
    (k : ℝ) ^ k * (∏ i, kappa i) / (sigma / ((m : ℝ) + 2)) ^ k ≤
      (2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2)) * ∏ i, kappa i := by
  have h := PiExponentApprox.rectangular_multiplicity_constant_le_enlarged
    m k sigma hsigma hkm
  have hp : 0 ≤ ∏ i, kappa i := Finset.prod_nonneg (fun i _ => hkappa i)
  have hh := mul_le_mul_of_nonneg_right h hp
  calc
    _ = (k : ℝ) ^ k * (((m : ℝ) + 2) / sigma) ^ k * (∏ i, kappa i) := by
      simp -congrConsts only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv]
      ring
    _ ≤ _ := hh

end PiExponent.TransverseWeightedMultiplicity
end

end OAI

end Source012_010

-- Source: OAI.NumberTheory.PiExponent.Jets.NormalBasisProducts
section Source013_000


namespace OAI

noncomputable section
namespace PiExponent.NormalBasisProducts

open scoped BigOperators
open NormalBasisRigidity TransverseWeightedMultiplicity

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def enumeration (A B : Finset ι) (hcard : A.card = B.card) : Fin A.card → ι :=
  fun i => (B.equivFin.symm (Fin.cast hcard i)).val

theorem enumeration_linearIndependent {v : ι → V} (A B : Finset ι)
    (hcard : A.card = B.card) (hB : IsNormalBasis (K := K) v B) :
    LinearIndependent K (fun i => v (enumeration A B hcard i)) := by
  have hli : LinearIndependent K (fun i : B => v i) := hB.1
  exact hli.comp (fun i => B.equivFin.symm (Fin.cast hcard i))
    (B.equivFin.symm.injective.comp (Fin.cast_injective hcard))

theorem prod_equivFin {M : Type*} [CommMonoid M] (A : Finset ι) (f : ι → M) :
    (∏ i : Fin A.card, f (A.equivFin.symm i)) = ∏ i ∈ A, f i := by
  calc
    _ = ∏ i : A, f i := Fintype.prod_equiv A.equivFin.symm _ _ (fun _ => rfl)
    _ = _ := Finset.prod_coe_sort A f

theorem prod_enumeration {M : Type*} [CommMonoid M]
    (A B : Finset ι) (hcard : A.card = B.card) (f : ι → M) :
    (∏ i : Fin A.card, f (enumeration A B hcard i)) = ∏ i ∈ B, f i := by
  calc
    _ = ∏ i : Fin B.card, f (B.equivFin.symm i) :=
      Fintype.prod_equiv (finCongr hcard) _ _ (fun _ => rfl)
    _ = _ := prod_equivFin B f

theorem eventually_uniform_cutoff (n : ℕ)
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 < cost i)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ k : ℕ, 0 < k → k ≤ n →
      ∀ B : Fin k → Fin n, ∀ i,
        2 ≤ rectangularCutoff (fun j => cost (B j)) (epsilon * N) i := by
  have ht : Filter.Tendsto (fun N : ℝ => epsilon * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hepsilon
  have hb : ∀ᶠ N : ℝ in Filter.atTop, ∀ j : Fin n,
      (n : ℝ) * cost j < epsilon * N :=
    Filter.eventually_all.mpr (fun j =>
      ht.eventually (Filter.eventually_gt_atTop ((n : ℝ) * cost j)))
  filter_upwards [hb] with N hN
  intro k hk hkn B i
  have hdim : (k : ℝ) ≤ n := by exact_mod_cast hkn
  apply two_le_rectangularCutoff hk (fun j => cost (B j)) (fun j => hcost _) i
  exact (mul_le_mul_of_nonneg_right hdim (hcost _).le).trans_lt (hN (B i))

theorem rectangular_factor_le_constant (m k : ℕ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkm : k ≤ m + 2) :
    (k : ℝ) ^ k * (((m : ℝ) + 2) / sigma) ^ k ≤
      2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
  have hbase : 0 ≤ ((m : ℝ) + 2) / sigma := by positivity
  have hdim : (k : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hkm
  have hp : (k : ℝ) ^ k ≤ ((m : ℝ) + 2) ^ (m + 2) := by
    calc
      _ ≤ ((m : ℝ) + 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg k) hdim k
      _ ≤ _ := pow_le_pow_right₀ (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) hkm
  have hfactor : (k : ℝ) ^ k ≤ 2 * ((m : ℝ) + 2) ^ (m + 2) := hp.trans (by
    have h : 0 ≤ ((m : ℝ) + 2) ^ (m + 2) := by positivity
    linarith)
  have hpow : (((m : ℝ) + 2) / sigma) ^ k ≤
      (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2) := by
    calc
      _ ≤ (1 + ((m : ℝ) + 2) / sigma) ^ k :=
        pow_le_pow_left₀ hbase (le_add_of_nonneg_left zero_le_one) k
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hbase) hkm
  exact mul_le_mul hfactor hpow (pow_nonneg hbase _) (by positivity)

theorem rectangular_comparison_le_constant {m k : ℕ}
    (hkm : k ≤ m + 2) (kappa : Fin k → ℝ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkappa : ∀ i, 0 ≤ kappa i) :
    (k : ℝ) ^ k * (∏ i, kappa i) / (sigma / ((m : ℝ) + 2)) ^ k ≤
      (2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2)) * ∏ i, kappa i := by
  have h := rectangular_factor_le_constant m k sigma hsigma hkm
  have hp : 0 ≤ ∏ i, kappa i := Finset.prod_nonneg (fun i _ => hkappa i)
  have hh := mul_le_mul_of_nonneg_right h hp
  calc
    _ = (k : ℝ) ^ k * (((m : ℝ) + 2) / sigma) ^ k * (∏ i, kappa i) := by
      simp -congrConsts only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_inv]
      ring
    _ ≤ _ := hh

end PiExponent.NormalBasisProducts
end

end OAI

end Source013_000

-- Source: OAI.NumberTheory.PiExponent.Jets.CommutingTaylor
section Source013_001


namespace OAI

noncomputable section
namespace PiExponent.CommutingTaylor

open Finset Nat
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def iter (D : Derivation ℚ R R) (n : ℕ) : R →ₗ[ℚ] R := D.toLinearMap ^ n

@[simp] theorem iter_zero (D : Derivation ℚ R R) (a : R) : iter D 0 a = a := rfl
@[simp] theorem iter_succ (D : Derivation ℚ R R) (n : ℕ) (a : R) :
    iter D (n+1) a = D (iter D n a) := by
  change (D.toLinearMap ^ (n + 1)) a = D ((D.toLinearMap ^ n) a)
  calc
    (D.toLinearMap ^ (n + 1)) a = (D.toLinearMap * D.toLinearMap ^ n) a :=
      congrArg (fun f : Module.End ℚ R => f a) (_root_.pow_succ' D.toLinearMap n)
    _ = D.toLinearMap ((D.toLinearMap ^ n) a) :=
      Module.End.mul_apply D.toLinearMap (D.toLinearMap ^ n) a
    _ = D ((D.toLinearMap ^ n) a) :=
      congrFun (Derivation.coeFn_coe D) ((D.toLinearMap ^ n) a)

theorem iter_mul (D : Derivation ℚ R R) (n : ℕ) (a b : R) :
    iter D n (a*b) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • (iter D ij.1 a * iter D ij.2 b) := by
  induction n with
  | zero => simp -congrConsts
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun i j => iter D i a * iter D j b) n]
    simp -congrConsts only [iter_succ, ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro ij hij
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]
    rw [mul_comm]

private theorem opPacked_Source013_001_factorial_normalize (i j : ℕ) :
    (1 / ((i+j).factorial : ℚ)) * ((i+j).choose i : ℚ) =
      (1 / (i.factorial : ℚ)) * (1 / (j.factorial : ℚ)) := by
  have h : (((i+j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ)) =
      ((i+j).factorial : ℚ) := by
    exact_mod_cast (by
      simpa -congrConsts using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j) :
        (i+j).choose i * i.factorial * j.factorial = (i+j).factorial)
  have hi : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hn : ((i+j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i+j)
  field_simp
  nlinarith [h]

def taylorSeries (D : Derivation ℚ R R) (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => (1 / (n.factorial : ℚ)) • iter D n a

@[simp] theorem coeff_taylorSeries (D : Derivation ℚ R R) (a : R) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries D a) = (1 / (n.factorial : ℚ)) • iter D n a := by
  exact PowerSeries.coeff_mk n _

theorem taylorSeries_mul (D : Derivation ℚ R R) (a b : R) :
    taylorSeries D (a*b) = taylorSeries D a * taylorSeries D b := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_taylorSeries, iter_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hn : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  rw [coeff_taylorSeries, coeff_taylorSeries]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]
  rw [← hn, opPacked_Source013_001_factorial_normalize]

def taylorHom (D : Derivation ℚ R R) : R →+* PowerSeries R where
  toFun := taylorSeries D
  map_zero' := by ext n; simp -congrConsts [taylorSeries]
  map_one' := by
    ext n
    cases n with
    | zero => simp -congrConsts [taylorSeries]
    | succ n =>
      have h : iter D (n+1) (1:R) = 0 := by
        induction n with
        | zero => simp -congrConsts
        | succ n ih => simp -congrConsts [ih]
      simp -congrConsts [taylorSeries, h]
  map_add' a b := by ext n; simp -congrConsts [taylorSeries, smul_add]
  map_mul' := taylorSeries_mul D

@[simp] theorem coeff_taylorHom (D : Derivation ℚ R R) (a : R) (n : ℕ) :
    PowerSeries.coeff n (taylorHom D a) = (1 / (n.factorial : ℚ)) • iter D n a := by
  exact coeff_taylorSeries D a n

@[simp] theorem constantCoeff_taylorHom (D : Derivation ℚ R R) (a : R) :
    PowerSeries.constantCoeff (taylorHom D a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorHom]
  simp -congrConsts

-- Explicit recursor for the local declaration rules.
noncomputable def mixedIter : (m : ℕ) → (Fin m → Derivation ℚ R R) → (Fin m →₀ ℕ) → R →ₗ[ℚ] R :=
  Nat.rec (fun _ _ => LinearMap.id)
    (fun _ ih D α => (ih (fun i => D i.succ) α.tail).comp (iter (D 0) (α 0)))

theorem op_mixedIter_succ (m : ℕ) (D : Fin (m + 1) → Derivation ℚ R R)
    (α : Fin (m + 1) →₀ ℕ) :
    mixedIter (m + 1) D α =
      (mixedIter m (fun i => D i.succ) α.tail).comp (iter (D 0) (α 0)) := rfl

-- Explicit recursor for the local declaration rules.
noncomputable def taylorHomFin : (m : ℕ) → (Fin m → Derivation ℚ R R) → R →+* MvPowerSeries (Fin m) R :=
  Nat.rec (fun _ => MvPowerSeries.C)
    (fun m ih D => (MvPowerSeries.finSuccEquiv R m).symm.toRingHom.comp
      ((PowerSeries.map (ih (fun i => D i.succ))).comp (taylorHom (D 0))))

theorem coeff_taylorHomFin (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (α : Fin m →₀ ℕ) (a : R) :
    MvPowerSeries.coeff α (taylorHomFin m D a) =
      (∏ i, (1 / ((α i).factorial : ℚ))) • mixedIter m D α a := by
  induction m generalizing a with
  | zero =>
    have hα : α = 0 := Subsingleton.elim _ _
    simp -congrConsts [taylorHomFin, mixedIter, hα]
  | succ m ih =>
    have hcoeff := MvPowerSeries.coeff_coeff_finSuccEquiv
      ((MvPowerSeries.finSuccEquiv R m).symm
        (PowerSeries.map (taylorHomFin m (fun i => D i.succ)) (taylorHom (D 0) a)))
      (k := α 0) (x := α.tail)
    simp -congrConsts only [AlgEquiv.apply_symm_apply] at hcoeff
    rw [show α.tail.cons (α 0) = α by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp -congrConsts] at hcoeff
    rw [taylorHomFin, RingHom.comp_apply, RingHom.comp_apply]
    change MvPowerSeries.coeff α ((MvPowerSeries.finSuccEquiv R m).symm
      (PowerSeries.map (taylorHomFin m (fun i => D i.succ)) (taylorHom (D 0) a))) = _
    rw [← hcoeff, PowerSeries.coeff_map, coeff_taylorHom, ih]
    simp -congrConsts only [map_smul, mixedIter, LinearMap.comp_apply, Fin.prod_univ_succ,
      Finsupp.tail_apply, smul_smul]
    rw [mul_comm]

@[simp] theorem mixedIter_zero (m : ℕ) (D : Fin m → Derivation ℚ R R) (a : R) :
    mixedIter m D 0 a = a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have ht : (0 : Fin (m+1) →₀ ℕ).tail = 0 := by ext i; rfl
    simp -congrConsts [op_mixedIter_succ, ht, ih]

@[simp] theorem mixedIter_single (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (i : Fin m) (a : R) : mixedIter m D (Finsupp.single i 1) a = D i a := by
  induction m generalizing a with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← Finsupp.cons_zero_eq_single_zero]
      simp -congrConsts [op_mixedIter_succ, iter]
    · rw [← Finsupp.cons_zero_single_eq_single_succ]
      simp -congrConsts [op_mixedIter_succ, ih]

@[simp] theorem coeff_zero_taylorHomFin (m : ℕ) (D : Fin m → Derivation ℚ R R) (a : R) :
    MvPowerSeries.coeff 0 (taylorHomFin m D a) = a := by
  simp -congrConsts [coeff_taylorHomFin]

@[simp] theorem coeff_single_taylorHomFin (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (i : Fin m) (a : R) :
    MvPowerSeries.coeff (Finsupp.single i 1) (taylorHomFin m D a) = D i a := by
  rw [coeff_taylorHomFin, mixedIter_single]
  have h : (∏ j : Fin m, (1 / ((Finsupp.single i 1 j).factorial : ℚ))) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    by_cases he : i = j <;> simp -congrConsts [he]
  rw [h, one_smul]

def residueTaylorFin {K : Type*} [CommRing K]
    (m : ℕ) (D : Fin m → Derivation ℚ R R) (ρ : R →+* K) :
    R →+* MvPowerSeries (Fin m) K :=
  (MvPowerSeries.map ρ).comp (taylorHomFin m D)

theorem coeff_residueTaylorFin {K : Type*} [CommRing K] [Algebra ℚ K]
    (m : ℕ) (D : Fin m → Derivation ℚ R R) (ρ : R →+* K)
    (α : Fin m →₀ ℕ) (a : R) :
    MvPowerSeries.coeff α (residueTaylorFin m D ρ a) =
      (∏ i, (1 / ((α i).factorial : ℚ))) • ρ (mixedIter m D α a) := by
  simp -congrConsts [residueTaylorFin, coeff_taylorHomFin, map_rat_smul]

@[simp] theorem coeff_zero_residueTaylorFin {K : Type*} [CommRing K]
    (m : ℕ) (D : Fin m → Derivation ℚ R R) (ρ : R →+* K) (a : R) :
    MvPowerSeries.coeff 0 (residueTaylorFin m D ρ a) = ρ a := by
  simp -congrConsts [residueTaylorFin]

@[simp] theorem coeff_single_residueTaylorFin {K : Type*} [CommRing K]
    (m : ℕ) (D : Fin m → Derivation ℚ R R) (ρ : R →+* K) (i : Fin m) (a : R) :
    MvPowerSeries.coeff (Finsupp.single i 1) (residueTaylorFin m D ρ a) = ρ (D i a) := by
  simp -congrConsts [residueTaylorFin]

@[simp] theorem constantCoeff_residueTaylorFin {K : Type*} [CommRing K]
    (m : ℕ) (D : Fin m → Derivation ℚ R R) (ρ : R →+* K) (a : R) :
    MvPowerSeries.constantCoeff (residueTaylorFin m D ρ a) = ρ a := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_residueTaylorFin m D ρ a

theorem constantCoeff_comp_residueTaylorFin {K : Type*} [CommRing K]
    (m : ℕ) (D : Fin m → Derivation ℚ R R) (ρ : R →+* K) :
    MvPowerSeries.constantCoeff.comp (residueTaylorFin m D ρ) = ρ := by
  ext a
  exact constantCoeff_residueTaylorFin m D ρ a

theorem iter_commute (D E : Derivation ℚ R R)
    (h : Commute D.toLinearMap E.toLinearMap) (i j : ℕ) (a : R) :
    iter D i (iter E j a) = iter E j (iter D i a) := by
  exact LinearMap.congr_fun ((h.pow_left i).pow_right j).eq a

theorem mixedIter_commute (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (E : Derivation ℚ R R) (α : Fin m →₀ ℕ)
    (h : ∀ i, Commute (D i).toLinearMap E.toLinearMap) (a : R) :
    mixedIter m D α (E a) = E (mixedIter m D α a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp -congrConsts only [mixedIter, LinearMap.comp_apply]
    rw [show iter (D 0) (α 0) (E a) = E (iter (D 0) (α 0) a) from
      iter_commute (D 0) E (h 0) (α 0) 1 a]
    exact ih (fun i => D i.succ) α.tail (fun i => h i.succ) _

end PiExponent.CommutingTaylor

end

end OAI

end Source013_001

-- Source: OAI.NumberTheory.PiExponent.Jets.TaylorRectangular
section Source013_002


namespace OAI

noncomputable section
namespace PiExponent.TaylorRectangular

open scoped BigOperators
open CommutingTaylor
open PiExponentApprox

section General
variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K]

theorem residueTaylor_mem_rectangular (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (ρ : R →+* K) (n : Fin m → ℕ) (a : R)
    (ha : ∀ α : Fin m →₀ ℕ, (∀ i, α i < n i) → ρ (mixedIter m D α a) = 0) :
    residueTaylorFin m D ρ a ∈ TransverseMultiplicity.rectangularIdeal n := by
  intro α hα
  rw [coeff_residueTaylorFin, ha α hα]
  rw [Algebra.smul_def]
  exact mul_zero _

theorem residueTaylor_quotient_eq_zero (m : ℕ) (D : Fin m → Derivation ℚ R R)
    (ρ : R →+* K) (n : Fin m → ℕ) (a : R)
    (ha : ∀ α : Fin m →₀ ℕ, (∀ i, α i < n i) → ρ (mixedIter m D α a) = 0) :
    Ideal.Quotient.mk (TransverseMultiplicity.rectangularIdeal n)
      (residueTaylorFin m D ρ a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (residueTaylor_mem_rectangular m D ρ n a ha)

end General

def rationalFrame (m : ℕ) (i : Fin (m + 1)) :
    Derivation ℚ (FramePolynomial m) (FramePolynomial m) :=
  (polynomialFrame m i).restrictScalars ℚ

@[simp] theorem rationalFrame_apply (m : ℕ) (i : Fin (m + 1)) (a : FramePolynomial m) :
    rationalFrame m i a = polynomialFrame m i a := rfl

theorem rationalFrame_commute (m : ℕ) (i j : Fin (m + 1)) :
    Commute (rationalFrame m i).toLinearMap (rationalFrame m j).toLinearMap := by
  apply LinearMap.ext
  intro a
  exact polynomialFrame_commute m i j a

-- Explicit recursor for the local declaration rules.
noncomputable def derivativeWord {ι : Type*} : (k : ℕ) → (Fin k → ι) → (Fin k →₀ ℕ) → List ι :=
  Nat.rec (fun _ _ => [])
    (fun _ ih B α => ih (fun i => B i.succ) α.tail ++ List.replicate (α 0) (B 0))

theorem frameWord_append (m : ℕ) (u v : List (Fin (m + 1))) (a : FramePolynomial m) :
    polynomialFrameWord m (u ++ v) a = polynomialFrameWord m u (polynomialFrameWord m v a) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp -congrConsts [polynomialFrameWord_cons, ih]

theorem frameWord_replicate (m : ℕ) (i : Fin (m + 1)) (n : ℕ) (a : FramePolynomial m) :
    polynomialFrameWord m (List.replicate n i) a = iter (rationalFrame m i) n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp -congrConsts [List.replicate_succ, ih]

theorem mixedIter_eq_frameWord (m k : ℕ) (B : Fin k → Fin (m + 1))
    (α : Fin k →₀ ℕ) (a : FramePolynomial m) :
    mixedIter k (fun i => rationalFrame m (B i)) α a =
      polynomialFrameWord m (derivativeWord k B α) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp -congrConsts only [mixedIter, LinearMap.comp_apply, derivativeWord, frameWord_append,
      frameWord_replicate]
    exact ih (fun i => B i.succ) α.tail _

theorem derivativeWord_cost (m k : ℕ) (B : Fin k → Fin (m + 1))
    (α : Fin k →₀ ℕ) (cost : Fin (m + 1) → ℝ) :
    frameWordCost cost (derivativeWord k B α) = ∑ i, (α i : ℝ) * cost (B i) := by
  induction k with
  | zero => simp -congrConsts [derivativeWord, frameWordCost]
  | succ k ih =>
    simp -congrConsts only [derivativeWord, frameWordCost, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate]
    change frameWordCost cost (derivativeWord k (fun i => B i.succ) α.tail) +
      (α 0) • cost (B 0) = _
    rw [ih, Fin.sum_univ_succ]
    simp -congrConsts only [Finsupp.tail_apply, nsmul_eq_mul]
    ring

theorem derivativeWord_cost_le (m k : ℕ) (B : Fin k → Fin (m + 1))
    (α : Fin k →₀ ℕ) (cost : Fin (m + 1) → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (hα : ∀ i, α i < n i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ) :
    frameWordCost cost (derivativeWord k B α) ≤ δ := by
  rw [derivativeWord_cost]
  apply le_trans _ hn
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hcost _)
  exact_mod_cast (by have := hα i; omega : α i ≤ n i - 1)

theorem frame_residueTaylor_ideal_le {K : Type*} [Field K] [Algebra ℚ K]
    (m k : ℕ) (B : Fin k → Fin (m + 1)) (ρ : FramePolynomial m →+* K)
    (I : Ideal (FramePolynomial m)) (cost : Fin (m + 1) → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ δ →
      ρ (polynomialFrameWord m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal n).comap
      (residueTaylorFin k (fun i => rationalFrame m (B i)) ρ) := by
  intro a ha
  apply residueTaylor_mem_rectangular
  intro α hα
  rw [mixedIter_eq_frameWord]
  exact hvanish a ha _ (derivativeWord_cost_le m k B α cost n δ hcost hα hn)

def costRectangle (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ) (i : Fin k) : ℕ :=
  ⌊δ / ((k : ℝ) * cost (B i))⌋₊ + 1

@[simp] theorem costRectangle_pos (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ) (i : Fin k) :
    0 < costRectangle m k B cost δ i := Nat.zero_lt_succ _

theorem costRectangle_budget (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ)
    (hk : 0 < k) (hc : ∀ i, 0 < cost (B i)) (hδ : 0 ≤ δ) :
    ∑ i, ((costRectangle m k B cost δ i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hi (i : Fin k) :
      ((costRectangle m k B cost δ i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ / k := by
    simp -congrConsts only [costRectangle, Nat.add_sub_cancel]
    have hf := Nat.floor_le (div_nonneg hδ (mul_pos hkR (hc i)).le)
    have hmul := (le_div_iff₀ (mul_pos hkR (hc i))).mp hf
    apply (le_div_iff₀ hkR).2
    nlinarith
  calc
    _ ≤ ∑ _i : Fin k, δ / (k : ℝ) := Finset.sum_le_sum (fun i _ => hi i)
    _ = δ := by simp -congrConsts [Finset.sum_const, nsmul_eq_mul]; field_simp

theorem costRectangle_product_lower (m k : ℕ) (B : Fin k → Fin (m + 1))
    (cost : Fin (m + 1) → ℝ) (δ : ℝ)
    (hk : 0 < k) (hc : ∀ i, 0 < cost (B i)) (hδ : 0 ≤ δ) :
    δ ^ k / ((k : ℝ) ^ k * ∏ i, cost (B i)) ≤
      ((∏ i, costRectangle m k B cost δ i : ℕ) : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ = ∏ i : Fin k, δ / ((k : ℝ) * cost (B i)) := by
      simp -congrConsts [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ ≤ ∏ i : Fin k, (costRectangle m k B cost δ i : ℝ) := by
      apply Finset.prod_le_prod (fun i _ => div_nonneg hδ (mul_pos hkR (hc i)).le)
      intro i hi
      simpa -congrConsts [costRectangle] using
        (Nat.lt_floor_add_one (δ / ((k : ℝ) * cost (B i)))).le
    _ = _ := by simp -congrConsts

theorem frame_residueTaylor_costRectangle_ideal_le {K : Type*} [Field K] [Algebra ℚ K]
    (m k : ℕ) (B : Fin k → Fin (m + 1)) (ρ : FramePolynomial m →+* K)
    (I : Ideal (FramePolynomial m)) (cost : Fin (m + 1) → ℝ) (δ : ℝ)
    (hk : 0 < k) (hcost : ∀ i, 0 ≤ cost i) (hc : ∀ i, 0 < cost (B i)) (hδ : 0 ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin (m + 1)), frameWordCost cost word ≤ δ →
      ρ (polynomialFrameWord m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal (costRectangle m k B cost δ)).comap
      (residueTaylorFin k (fun i => rationalFrame m (B i)) ρ) :=
  frame_residueTaylor_ideal_le m k B ρ I cost _ δ hcost
    (costRectangle_budget m k B cost δ hk hc hδ) hvanish

end PiExponent.TaylorRectangular

end

end OAI

end Source013_002

-- Source: OAI.NumberTheory.PiExponent.Jets.OrdinaryTaylor
section Source013_003


namespace OAI

noncomputable section
namespace PiExponent.OrdinaryTaylor

open scoped BigOperators
open CommutingTaylor TaylorRectangular DerivativeIdeals
open PiExponentApprox

section General
variable {R K ι : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K]

theorem wordDerivative_append (D : ι → Derivation ℚ R R)
    (u v : List ι) (a : R) :
    wordDerivative D (u ++ v) a = wordDerivative D u (wordDerivative D v a) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp -congrConsts only [List.cons_append, wordDerivative_cons, ih]

theorem wordDerivative_replicate (D : ι → Derivation ℚ R R)
    (i : ι) (n : ℕ) (a : R) :
    wordDerivative D (List.replicate n i) a = iter (D i) n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp -congrConsts only [List.replicate_succ, wordDerivative_cons, ih, iter_succ]

theorem mixedIter_eq_wordDerivative (D : ι → Derivation ℚ R R)
    (k : ℕ) (B : Fin k → ι) (α : Fin k →₀ ℕ) (a : R) :
    mixedIter k (fun i => D (B i)) α a = wordDerivative D (derivativeWord k B α) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp -congrConsts only [mixedIter, LinearMap.comp_apply, derivativeWord,
      wordDerivative_append, wordDerivative_replicate]
    exact ih (fun i => B i.succ) α.tail _

theorem derivativeWord_wordCost (k : ℕ) (B : Fin k → ι)
    (α : Fin k →₀ ℕ) (cost : ι → ℝ) :
    wordCost cost (derivativeWord k B α) = ∑ i, (α i : ℝ) * cost (B i) := by
  induction k with
  | zero => simp -congrConsts [derivativeWord, wordCost]
  | succ k ih =>
    simp -congrConsts only [derivativeWord, wordCost, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate]
    change wordCost cost (derivativeWord k (fun i => B i.succ) α.tail) +
      (α 0) • cost (B 0) = _
    rw [ih, Fin.sum_univ_succ]
    simp -congrConsts only [Finsupp.tail_apply, nsmul_eq_mul]
    ring

theorem derivativeWord_wordCost_le (k : ℕ) (B : Fin k → ι)
    (α : Fin k →₀ ℕ) (cost : ι → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (hα : ∀ i, α i < n i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ) :
    wordCost cost (derivativeWord k B α) ≤ δ := by
  rw [derivativeWord_wordCost]
  apply le_trans _ hn
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hcost _)
  exact_mod_cast (by have := hα i; omega : α i ≤ n i - 1)

theorem residueTaylor_ideal_le (D : ι → Derivation ℚ R R)
    (k : ℕ) (B : Fin k → ι) (ρ : R →+* K) (I : Ideal R)
    (cost : ι → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List ι, wordCost cost word ≤ δ →
      ρ (wordDerivative D word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal n).comap
      (residueTaylorFin k (fun i => D (B i)) ρ) := by
  intro a ha
  apply residueTaylor_mem_rectangular
  intro α hα
  rw [mixedIter_eq_wordDerivative]
  exact hvanish a ha _ (derivativeWord_wordCost_le k B α cost n δ hcost hα hn)

theorem persistent_ideal_le (D : ι → Derivation ℚ R R)
    (k : ℕ) (B : Fin k → ι) (ρ : R →+* K) (Q : Ideal R)
    (cost : ι → ℝ) (bound δ : ℝ) (F : R) (n : Fin k → ℕ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hpersist : derivativeIdeal D cost (bound + δ) F ≤ Q)
    (hQ : Q ≤ RingHom.ker ρ) :
    derivativeIdeal D cost bound F ≤ (TransverseMultiplicity.rectangularIdeal n).comap
      (residueTaylorFin k (fun i => D (B i)) ρ) := by
  apply residueTaylor_ideal_le D k B ρ _ cost n δ hcost hn
  intro a ha word hw
  exact hQ (derivative_vanishes_on_persistent_ideal D cost hcost bound δ F a Q ha hpersist word hw)

end General

variable {K : Type*} [Field K] [Algebra ℚ K]

def ordinaryTaylor (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.op_ordinaryPolynomial m →+* K) :
    OrdinaryDerivatives.op_ordinaryPolynomial m →+* MvPowerSeries (Fin k) K :=
  residueTaylorFin k (fun i => OrdinaryDerivatives.partialFrame m (B i)) ρ

omit [Algebra ℚ K] in
@[simp] theorem ordinaryTaylor_constant (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.op_ordinaryPolynomial m →+* K) (a : OrdinaryDerivatives.op_ordinaryPolynomial m) :
    MvPowerSeries.constantCoeff (ordinaryTaylor m k B ρ a) = ρ a :=
  constantCoeff_residueTaylorFin _ _ _ _

omit [Algebra ℚ K] in
@[simp] theorem ordinaryTaylor_firstCoefficient (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.op_ordinaryPolynomial m →+* K) (i : Fin k)
    (a : OrdinaryDerivatives.op_ordinaryPolynomial m) :
    MvPowerSeries.coeff (Finsupp.single i 1) (ordinaryTaylor m k B ρ a) =
      ρ (MvPolynomial.pderiv (B i) a) :=
  coeff_single_residueTaylorFin _ _ _ _ _

theorem mixedIter_eq_ordinaryWord (m k : ℕ) (B : Fin k → Fin m)
    (α : Fin k →₀ ℕ) (a : OrdinaryDerivatives.op_ordinaryPolynomial m) :
    mixedIter k (fun i => OrdinaryDerivatives.partialFrame m (B i)) α a =
      OrdinaryDerivatives.word m (derivativeWord k B α) a :=
  mixedIter_eq_wordDerivative (OrdinaryDerivatives.partialFrame m) k B α a

theorem ordinaryTaylor_ideal_le (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.op_ordinaryPolynomial m →+* K) (I : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial m))
    (cost : Fin m → ℝ) (n : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin m), wordCost cost word ≤ δ →
      ρ (OrdinaryDerivatives.word m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal n).comap (ordinaryTaylor m k B ρ) :=
  residueTaylor_ideal_le (OrdinaryDerivatives.partialFrame m) k B ρ I cost n δ hcost hn hvanish

theorem ordinary_residueTaylor_ideal_le (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.op_ordinaryPolynomial m →+* K) (I : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial m))
    (cost : Fin m → ℝ) (box : Fin k → ℕ) (δ : ℝ)
    (hcost : ∀ i, 0 ≤ cost i)
    (hbudget : ∑ i, ((box i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hvanish : ∀ a ∈ I, ∀ word : List (Fin m), wordCost cost word ≤ δ →
      ρ (OrdinaryDerivatives.word m word a) = 0) :
    I ≤ (TransverseMultiplicity.rectangularIdeal box).comap
      (residueTaylorFin k (fun i => OrdinaryDerivatives.partialFrame m (B i)) ρ) :=
  ordinaryTaylor_ideal_le m k B ρ I cost box δ hcost hbudget hvanish

theorem ordinary_persistent_ideal_le (m k : ℕ) (B : Fin k → Fin m)
    (ρ : OrdinaryDerivatives.op_ordinaryPolynomial m →+* K) (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial m))
    (cost : Fin m → ℝ) (bound δ : ℝ) (F : OrdinaryDerivatives.op_ordinaryPolynomial m)
    (n : Fin k → ℕ) (hcost : ∀ i, 0 ≤ cost i)
    (hn : ∑ i, ((n i - 1 : ℕ) : ℝ) * cost (B i) ≤ δ)
    (hpersist : OrdinaryDerivatives.ideal m cost (bound + δ) F ≤ Q)
    (hQ : Q ≤ RingHom.ker ρ) :
    OrdinaryDerivatives.ideal m cost bound F ≤
      (TransverseMultiplicity.rectangularIdeal n).comap (ordinaryTaylor m k B ρ) :=
  persistent_ideal_le (OrdinaryDerivatives.partialFrame m) k B ρ Q cost bound δ F n
    hcost hn hpersist hQ

end PiExponent.OrdinaryTaylor
end

end OAI

end Source013_003

-- Source: OAI.NumberTheory.PiExponent.Jets.RectangularCotangent
section Source013_004


namespace OAI

noncomputable section

namespace PiExponentApprox.TransverseMultiplicity

open MvPowerSeries

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]

abbrev RectangularRing (n : σ → ℕ) :=
  MvPowerSeries σ K ⧸ rectangularIdeal (K := K) n

omit [Fintype σ] [DecidableEq σ] in
theorem rectangularPositive (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) : ∀ i, 0 < n i :=
  fun i => lt_of_lt_of_le (by norm_num) (hn i)

def rectangularAugmentationIdeal (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Ideal (RectangularRing (K := K) n) :=
  RingHom.ker (rectangularAugmentation (K := K) n (rectangularPositive n hn))

def unitRectIndex (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) (i : σ) : RectIndex n :=
  ⟨Finsupp.single i 1, by
    intro j
    by_cases h : j = i
    · subst j
      simpa -congrConsts using (show 1 < n i by have := hn i; omega)
    · simpa -congrConsts [Finsupp.single_eq_of_ne h] using rectangularPositive n hn j⟩

def rectangularFirstCoefficients (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    RectangularRing (K := K) n →ₗ[K] (σ → K) where
  toFun f i := rectangularQuotientCoefficients (K := K) n f (unitRectIndex n hn i)
  map_add' f g := by ext i; exact congrFun (map_add (rectangularQuotientCoefficients (K := K) n) f g) _
  map_smul' a f := by ext i; exact congrFun (map_smul (rectangularQuotientCoefficients (K := K) n) a f) _

omit [Fintype σ] in
@[simp] theorem rectangularFirstCoefficients_mk (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f : MvPowerSeries σ K) (i : σ) :
    rectangularFirstCoefficients (K := K) n hn (Ideal.Quotient.mk (rectangularIdeal (K := K) n) f) i =
      coeff (Finsupp.single i 1) f := rfl

omit [Fintype σ] [DecidableEq σ] in

theorem firstCoeff_mul (f g : MvPowerSeries σ K) (i : σ) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        constantCoeff g * coeff (Finsupp.single i 1) f := by
  have hh := congrArg (constantCoeff : MvPowerSeries σ K →+* K)
    ((MvPowerSeries.pderiv _ i).leibniz f g)
  simpa -congrConsts only [smul_eq_mul, map_add, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one] using hh

theorem rectangular_reconstruct (n : σ → ℕ) (f : RectangularRing (K := K) n) :
    f = ∑ d : RectIndex n,
      Ideal.Quotient.mk (rectangularIdeal (K := K) n)
        (monomial d.val (rectangularQuotientCoefficients (K := K) n f d)) := by
  apply (rectangularQuotientCoefficients_bijective (K := K) n).1
  rw [map_sum]
  funext e
  simp -congrConsts only [Finset.sum_apply, rectangularQuotientCoefficients_mk]
  change rectangularQuotientCoefficients (K := K) n f e =
    ∑ d : RectIndex n, coeff e.val
      (monomial d.val (rectangularQuotientCoefficients (K := K) n f d))
  symm
  rw [Finset.sum_eq_single e]
  · simp -congrConsts only [coeff_monomial_same]
  · intro d _ hde
    have hne : e.val ≠ d.val := by
      intro he
      exact hde (Subtype.ext he.symm)
    simp -congrConsts only [coeff_monomial, if_neg hne]
  · intro h
    exact (h (Finset.mem_univ e)).elim

theorem rectangular_monomial_mem_square (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (d : σ →₀ ℕ) (a : K) (hd : d ≠ 0)
    (hunit : ∀ i, d ≠ Finsupp.single i 1) :
    Ideal.Quotient.mk (rectangularIdeal (K := K) n) (monomial d a) ∈
      (rectangularAugmentationIdeal (K := K) n hn) ^ 2 := by
  have hex : ∃ i, d i ≠ 0 := by
    by_contra! hh
    exact hd (by ext i; exact hh i)
  obtain ⟨i, hi⟩ := hex
  let e : σ →₀ ℕ := d - Finsupp.single i 1
  have he : e + Finsupp.single i 1 = d := Finsupp.sub_add_single_one_cancel hi
  have he0 : e ≠ 0 := by
    intro h
    apply hunit i
    simpa -congrConsts [h] using he.symm
  have hleft : Ideal.Quotient.mk (rectangularIdeal (K := K) n) (monomial (Finsupp.single i 1) (1 : K)) ∈
      rectangularAugmentationIdeal (K := K) n hn := by
    change constantCoeff (monomial (Finsupp.single i 1) (1 : K)) = 0
    have hsingle : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have hh := congrArg (fun d : σ →₀ ℕ => d i) h
      simp -congrConsts at hh
    simp -congrConsts [← coeff_zero_eq_constantCoeff, coeff_monomial, hsingle]
  have hright : Ideal.Quotient.mk (rectangularIdeal (K := K) n) (monomial e a) ∈
      rectangularAugmentationIdeal (K := K) n hn := by
    change constantCoeff (monomial e a) = 0
    simp -congrConsts [← coeff_zero_eq_constantCoeff, coeff_monomial, Ne.symm he0]
  rw [pow_two]
  have hh := Ideal.mul_mem_mul hleft hright
  convert hh using 1
  rw [← map_mul, monomial_mul_monomial, one_mul, add_comm, he]

theorem rectangular_mem_square_of_first_zero (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f : RectangularRing (K := K) n)
    (hf : f ∈ rectangularAugmentationIdeal (K := K) n hn)
    (hfirst : rectangularFirstCoefficients (K := K) n hn f = 0) :
    f ∈ (rectangularAugmentationIdeal (K := K) n hn) ^ 2 := by
  rw [rectangular_reconstruct n f]
  apply Ideal.sum_mem
  intro d hd
  by_cases hd0 : d.val = 0
  · have hc : rectangularQuotientCoefficients (K := K) n f d = 0 := by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
      change coeff d.val F = 0
      rw [hd0]
      exact hf
    simp -congrConsts [hc]
  · by_cases hu : ∃ i, d.val = Finsupp.single i 1
    · obtain ⟨i, hi⟩ := hu
      have hc : rectangularQuotientCoefficients (K := K) n f d = 0 := by
        have hh := congrFun hfirst i
        change rectangularQuotientCoefficients (K := K) n f (unitRectIndex n hn i) = 0 at hh
        have he : d = unitRectIndex n hn i := Subtype.ext hi
        simpa -congrConsts only [he] using hh
      simp -congrConsts [hc]
    · exact rectangular_monomial_mem_square n hn d.val _ hd0 (by simpa -congrConsts using hu)

def rectangularIdealFirstCoefficients (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    rectangularAugmentationIdeal (K := K) n hn →ₗ[K] (σ → K) :=
  (rectangularFirstCoefficients (K := K) n hn).comp
    ((rectangularAugmentationIdeal (K := K) n hn).subtype.restrictScalars K)

omit [Fintype σ] in
theorem rectangularIdealFirstCoefficients_mul (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f g : rectangularAugmentationIdeal (K := K) n hn) :
    rectangularIdealFirstCoefficients (K := K) n hn (f * g) = 0 := by
  obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective f.val
  obtain ⟨G, hG⟩ := Ideal.Quotient.mk_surjective g.val
  have hFc : constantCoeff F = 0 := by
    have hf := f.property
    change rectangularAugmentation (K := K) n (rectangularPositive n hn) f.val = 0 at hf
    simpa -congrConsts only [← hF, rectangularAugmentation_mk] using hf
  have hGc : constantCoeff G = 0 := by
    have hg := g.property
    change rectangularAugmentation (K := K) n (rectangularPositive n hn) g.val = 0 at hg
    simpa -congrConsts only [← hG, rectangularAugmentation_mk] using hg
  ext i
  change rectangularFirstCoefficients (K := K) n hn (f.val * g.val) i = 0
  rw [← hF, ← hG, ← map_mul, rectangularFirstCoefficients_mk, firstCoeff_mul, hFc, hGc]
  simp -congrConsts

def rectangularCotangentFirstCoefficients (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    (rectangularAugmentationIdeal (K := K) n hn).Cotangent →ₗ[K] (σ → K) :=
  Ideal.Cotangent.lift (rectangularIdealFirstCoefficients (K := K) n hn)
    (rectangularIdealFirstCoefficients_mul n hn)

omit [Fintype σ] in
@[simp] theorem rectangularCotangentFirstCoefficients_toCotangent
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i)
    (f : rectangularAugmentationIdeal (K := K) n hn) :
    rectangularCotangentFirstCoefficients (K := K) n hn
      ((rectangularAugmentationIdeal (K := K) n hn).toCotangent f) =
        rectangularFirstCoefficients (K := K) n hn f.val := rfl

theorem rectangularCotangentFirstCoefficients_injective
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Function.Injective (rectangularCotangentFirstCoefficients (K := K) n hn) := by
  have hz : ∀ z, rectangularCotangentFirstCoefficients (K := K) n hn z = 0 → z = 0 := by
    intro z hz
    obtain ⟨f, rfl⟩ := (rectangularAugmentationIdeal (K := K) n hn).toCotangent_surjective z
    apply ((rectangularAugmentationIdeal (K := K) n hn).toCotangent_eq_zero f).mpr
    exact rectangular_mem_square_of_first_zero n hn f.val f.property hz
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, h, sub_self]

end PiExponentApprox.TransverseMultiplicity

end

end OAI

end Source013_004

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeNormalKernel
section Source013_005


namespace OAI

noncomputable section

namespace PiExponent

variable {C ι : Type*} [Field C] [Fintype ι]
variable (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]

theorem primeLocalDirectional_polynomial (v : ι → Q.ResidueField) (p : MvPolynomial ι C) :
    primeLocalDirectional Q v
      (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p) =
      ∑ i, v i * primeResidueMap Q (MvPolynomial.pderiv i p) := by
  calc
    _ = ∑ i, v i * primeLocalPartial Q i
        (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p) := by
      change (Derivation.coeFnAddMonoidHom (∑ i, v i • primeLocalPartial Q i)) _ = _
      rw [map_sum, Finset.sum_apply]
      rfl
    _ = _ := by simp -congrConsts only [primeLocalPartial_polynomial]; rfl

theorem primeLocalDirectional_maximalIdeal_eq_zero
    (v : ι → Q.ResidueField) (hv : v ∈ polynomialTangent (primeResidueMap Q) Q)
    (x : IsLocalRing.maximalIdeal (Localization.AtPrime Q)) :
    primeLocalDirectional Q v x = 0 := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj Q.primeCompl (x : Localization.AtPrime Q)
  have hamem : algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
    rw [← hs]
    exact Ideal.mul_mem_right _ _ x.2
  have haQ : a ∈ Q :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q a).mp hamem
  have hDa : primeLocalDirectional Q v
      (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) a) = 0 := by
    rw [primeLocalDirectional_polynomial]
    have hh := congrFun hv (⟨a, haQ⟩ : Q)
    simpa -congrConsts only [polynomialJacobian, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      mul_comm] using hh
  have hx0 : algebraMap (Localization.AtPrime Q) Q.ResidueField x = 0 := by
    change IsLocalRing.residue (Localization.AtPrime Q) x = 0
    exact (IsLocalRing.residue_eq_zero_iff (x : Localization.AtPrime Q)).mpr x.2
  have hs0 : algebraMap (MvPolynomial ι C) Q.ResidueField (s : MvPolynomial ι C) ≠ 0 := by
    intro hz
    exact s.2 (Ideal.algebraMap_residueField_eq_zero.mp hz)
  have hD := congrArg (primeLocalDirectional Q v) hs
  rw [Derivation.leibniz, hDa, Algebra.smul_def, Algebra.smul_def, hx0,
    zero_mul, zero_add, ← IsScalarTower.algebraMap_apply] at hD
  exact (mul_eq_zero.mp hD).resolve_left hs0

theorem primeNormalPairing_ker_eq_tangent :
    LinearMap.ker (primeNormalPairing Q) = polynomialTangent (primeResidueMap Q) Q := by
  apply le_antisymm (primeNormalPairing_ker_le_tangent Q)
  intro v hv
  change primeNormalPairing Q v = 0
  ext x
  obtain ⟨a, rfl⟩ := (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent_surjective x
  rw [primeNormalPairing_toCotangent]
  exact primeLocalDirectional_maximalIdeal_eq_zero Q v hv a

end PiExponent

end

end OAI

end Source013_005

-- Source: OAI.NumberTheory.PiExponent.Jets.PrimeTaylorCotangent
section Source013_006


namespace OAI

noncomputable section

namespace PiExponent

open PiExponentApprox.TransverseMultiplicity MvPowerSeries

variable {C ι σ : Type*} [Field C] [CharZero C] [Fintype ι]
variable [Fintype σ] [DecidableEq σ]
variable (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime]

omit [Fintype ι] [Fintype σ] in
theorem primeRectangular_maps_maximal
    (tau : Localization.AtPrime Q →+* MvPowerSeries σ Q.ResidueField)
    (hzero : ∀ x, constantCoeff (tau x) = algebraMap (Localization.AtPrime Q) Q.ResidueField x)
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    IsLocalRing.maximalIdeal (Localization.AtPrime Q) ≤
      (rectangularAugmentationIdeal (K := Q.ResidueField) n hn).comap
        (rectangularTaylorAlgHom n tau) := by
  apply rectangularTaylorAlgHom_maps_residueIdeal n (rectangularPositive n hn)
    tau (algebraMap (Localization.AtPrime Q) Q.ResidueField) hzero
  exact le_of_eq (IsLocalRing.ker_residue (R := Localization.AtPrime Q)).symm

theorem prime_rectangular_mapCotangent_surjective
    (tau : Localization.AtPrime Q →+* MvPowerSeries σ Q.ResidueField)
    (hzero : ∀ x, constantCoeff (tau x) = algebraMap (Localization.AtPrime Q) Q.ResidueField x)
    (v : σ → ι → Q.ResidueField)
    (hv : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ (v j)))
    (hfirst : ∀ j x, coeff (Finsupp.single j 1) (tau x) = primeLocalDirectional Q (v j) x)
    (n : σ → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Function.Surjective
      (Ideal.mapCotangent (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
        (rectangularAugmentationIdeal (K := Q.ResidueField) n hn)
        (rectangularTaylorAlgHom n tau) (primeRectangular_maps_maximal Q tau hzero n hn)) := by
  intro z
  obtain ⟨x, hx⟩ := prime_cotangent_evaluation_surjective Q v hv
    (rectangularCotangentFirstCoefficients n hn z)
  refine ⟨x, ?_⟩
  apply rectangularCotangentFirstCoefficients_injective n hn
  rw [← hx]
  obtain ⟨a, rfl⟩ :=
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).toCotangent_surjective x
  funext j
  rw [Ideal.mapCotangent_toCotangent, rectangularCotangentFirstCoefficients_toCotangent]
  change rectangularFirstCoefficients n hn
    (Ideal.Quotient.mk (rectangularIdeal (K := Q.ResidueField) n) (tau a.1)) j = _
  rw [rectangularFirstCoefficients_mk, hfirst]
  exact (primeNormalPairing_toCotangent Q (v j) a).symm

omit [CharZero C] [Fintype σ] [DecidableEq σ] in

theorem prime_localizedTaylor_firstCoefficient
    (tau : MvPolynomial ι C →+* MvPowerSeries σ Q.ResidueField)
    (hzero : ∀ p, constantCoeff (tau p) =
      algebraMap (Localization.AtPrime Q) Q.ResidueField
        (algebraMap (MvPolynomial ι C) (Localization.AtPrime Q) p))
    (v : σ → ι → Q.ResidueField)
    (hfirst : ∀ j p, coeff (Finsupp.single j 1) (tau p) =
      ∑ i, v j i * primeResidueMap Q (MvPolynomial.pderiv i p))
    (j : σ) (x : Localization.AtPrime Q) :
    coeff (Finsupp.single j 1)
      (localizedTaylorMap Q.primeCompl tau
        (algebraMap (Localization.AtPrime Q) Q.ResidueField) hzero x) =
      primeLocalDirectional Q (v j) x := by
  apply localizedTaylorMap_linearCoefficient Q.primeCompl tau
    (algebraMap (Localization.AtPrime Q) Q.ResidueField) hzero j
      (primeLocalDirectional Q (v j))
  · intro a b
    simp -congrConsts only [Derivation.leibniz, Algebra.smul_def]
  · intro p
    rw [hfirst, primeLocalDirectional_polynomial]

end PiExponent

end

end OAI

end Source013_006

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.OrdinaryMultiplicity
section Source013_007


namespace OAI

noncomputable section
namespace PiExponent.OrdinaryMultiplicity

open scoped BigOperators
open OrdinaryDerivatives DerivativeIdeals CommutingTaylor
open PiExponentApprox.TransverseMultiplicity

def polynomialTaylor (n k : ℕ) (B : Fin k → Fin n)
    (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime] :
    OrdinaryDerivatives.op_ordinaryPolynomial n →+* MvPowerSeries (Fin k) Q.ResidueField :=
  residueTaylorFin k (fun j => partialFrame n (B j))
    (algebraMap (OrdinaryDerivatives.op_ordinaryPolynomial n) Q.ResidueField)

@[simp] theorem polynomialTaylor_constant (n k : ℕ) (B : Fin k → Fin n)
    (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime] (p : OrdinaryDerivatives.op_ordinaryPolynomial n) :
    MvPowerSeries.constantCoeff (polynomialTaylor n k B Q p) =
      algebraMap (Localization.AtPrime Q) Q.ResidueField
        (algebraMap (OrdinaryDerivatives.op_ordinaryPolynomial n) (Localization.AtPrime Q) p) := by
  rw [← IsScalarTower.algebraMap_apply]
  exact constantCoeff_residueTaylorFin k _ _ p

def localTaylor (n k : ℕ) (B : Fin k → Fin n)
    (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime] :
    Localization.AtPrime Q →+* MvPowerSeries (Fin k) Q.ResidueField :=
  localizedTaylorMap Q.primeCompl (polynomialTaylor n k B Q)
    (algebraMap (Localization.AtPrime Q) Q.ResidueField) (polynomialTaylor_constant n k B Q)

@[simp] theorem localTaylor_constant (n k : ℕ) (B : Fin k → Fin n)
    (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime] (x : Localization.AtPrime Q) :
    MvPowerSeries.constantCoeff (localTaylor n k B Q x) =
      algebraMap (Localization.AtPrime Q) Q.ResidueField x :=
  RingHom.congr_fun (localizedTaylorMap_constant Q.primeCompl
    (polynomialTaylor n k B Q) (algebraMap (Localization.AtPrime Q) Q.ResidueField)
    (polynomialTaylor_constant n k B Q)) x

theorem localTaylor_firstCoefficient (n k : ℕ) (B : Fin k → Fin n)
    (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime] (j : Fin k) (x : Localization.AtPrime Q) :
    MvPowerSeries.coeff (Finsupp.single j 1) (localTaylor n k B Q x) =
      primeLocalDirectional Q (Pi.basisFun Q.ResidueField _ (B j)) x := by
  apply prime_localizedTaylor_firstCoefficient Q (polynomialTaylor n k B Q)
    (polynomialTaylor_constant n k B Q) (fun j => Pi.basisFun Q.ResidueField _ (B j))
  intro l p
  change MvPowerSeries.coeff (Finsupp.single l 1)
    (residueTaylorFin k (fun j => partialFrame n (B j))
      (algebraMap (OrdinaryDerivatives.op_ordinaryPolynomial n) Q.ResidueField) p) = _
  rw [coeff_single_residueTaylorFin]
  simp -congrConsts [Pi.basisFun_apply, Pi.single_apply, partialFrame_apply, primeResidueMap]

theorem prime_rectangular_length_lower (n k : ℕ)
    (Q : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) [Q.IsPrime] (B : Fin k → Fin n)
    (hB : LinearIndependent Q.ResidueField
      (fun j => (polynomialTangent (primeResidueMap Q) Q).mkQ
        (Pi.basisFun Q.ResidueField _ (B j))))
    (I : Ideal (OrdinaryDerivatives.op_ordinaryPolynomial n)) (cost : Fin n → ℝ) (box : Fin k → ℕ) (delta : ℝ)
    (hbox : ∀ i, 2 ≤ box i) (hcost : ∀ i, 0 ≤ cost i)
    (hbudget : ∑ i, ((box i - 1 : ℕ) : ℝ) * cost (B i) ≤ delta)
    (hvanish : ∀ p ∈ I, ∀ l : List (Fin n),
      wordCost cost l ≤ delta → OrdinaryDerivatives.word n l p ∈ Q) :
    (∏ i, box i : ℕ) ≤
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ I.map
          (algebraMap (OrdinaryDerivatives.op_ordinaryPolynomial n) (Localization.AtPrime Q))) := by
  have hCot := prime_rectangular_mapCotangent_surjective Q (localTaylor n k B Q)
    (localTaylor_constant n k B Q) (fun j => Pi.basisFun Q.ResidueField _ (B j)) hB
    (localTaylor_firstCoefficient n k B Q) box hbox
  have hP : IsLocalRing.maximalIdeal (Localization.AtPrime Q) ≤
      RingHom.ker (algebraMap (Localization.AtPrime Q) Q.ResidueField) := by
    rw [show RingHom.ker (algebraMap (Localization.AtPrime Q) Q.ResidueField) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) from IsLocalRing.ker_residue]
  apply rectangularTaylor_length_lower box (rectangularPositive box hbox)
    (localTaylor n k B Q) (algebraMap (Localization.AtPrime Q) Q.ResidueField)
    IsLocalRing.residue_surjective (localTaylor_constant n k B Q)
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) _ hP hCot
  apply localizedTaylorMap_ideal_le Q.primeCompl (polynomialTaylor n k B Q)
    (algebraMap (Localization.AtPrime Q) Q.ResidueField) (polynomialTaylor_constant n k B Q)
  apply OrdinaryTaylor.ordinary_residueTaylor_ideal_le n k B
    (algebraMap (OrdinaryDerivatives.op_ordinaryPolynomial n) Q.ResidueField) I cost box delta hcost hbudget
  intro p hp l hl
  exact Ideal.algebraMap_residueField_eq_zero.mpr (hvanish p hp l hl)

end PiExponent.OrdinaryMultiplicity
end

end OAI

end Source013_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientLengthEquivalence
section Source013_008


namespace OAI

namespace PiExponentJets.W22

theorem length_eq_of_semilinear_bijective
    {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N]
    (σ : R →+* S) [RingHomSurjective σ]
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

theorem quotient_length_eq_of_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (hIJ : J = I.map e.toRingHom) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ J) := by
  let eQ : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e hIJ
  let f : (R ⧸ I) →ₛₗ[e.toRingHom] (S ⧸ J) :=
    { toFun := eQ
      map_add' := eQ.map_add
      map_smul' := by
        intro r x
        change eQ ((Ideal.Quotient.mk I r) * x) =
          Ideal.Quotient.mk J (e r) * eQ x
        rw [map_mul]
        change Ideal.quotientEquiv I J e hIJ (Ideal.Quotient.mk I r) * eQ x = _
        rfl }
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  exact length_eq_of_semilinear_bijective e.toRingHom f eQ.bijective

end PiExponentJets.W22

end OAI

end Source013_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedLengthEquivalence
section Source013_009


namespace OAI

namespace PiExponentJets.W22

variable {R S : Type*} [CommRing R] [CommRing S]

theorem primeCompl_map_eq_of_comap
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) :
    P.primeCompl.map e.toMonoidHom = Q.primeCompl := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    change e r ∉ Q
    intro h
    apply hr
    rw [hPQ]
    exact h
  · intro hx
    change x ∉ Q at hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change e.symm x ∉ P
    rw [hPQ]
    change e (e.symm x) ∉ Q
    simpa -congrConsts only [e.apply_symm_apply] using hx

noncomputable def primeLocalizationEquiv
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) :
    Localization.AtPrime P ≃+* Localization.AtPrime Q :=
  IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime Q)
    e (primeCompl_map_eq_of_comap e P Q hPQ)

theorem primeLocalizationEquiv_map_ideal
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) (I : Ideal R) :
    (I.map (algebraMap R (Localization.AtPrime P))).map
      (primeLocalizationEquiv e P Q hPQ).toRingHom =
    (I.map e.toRingHom).map (algebraMap S (Localization.AtPrime Q)) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (primeCompl_map_eq_of_comap e P Q hPQ) r

theorem localized_quotient_length_eq_of_ringEquiv
    (e : R ≃+* S) (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hPQ : P = Q.comap e.toRingHom) (I : Ideal R) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) =
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ (I.map e.toRingHom).map
        (algebraMap S (Localization.AtPrime Q))) :=
  quotient_length_eq_of_ringEquiv (primeLocalizationEquiv e P Q hPQ)
    (I.map (algebraMap R (Localization.AtPrime P)))
    ((I.map e.toRingHom).map (algebraMap S (Localization.AtPrime Q)))
    (primeLocalizationEquiv_map_ideal e P Q hPQ I).symm

end PiExponentJets.W22

end OAI

end Source013_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizationQuotientParameters
section Source013_010


namespace OAI

noncomputable section
namespace PiExponentSiegel.W23

variable {A : Type*} [CommRing A]

def quotientParameterPrime (I m : Ideal A) (_hI : I ≤ m) : Ideal (A ⧸ I) :=
  m.map (Ideal.Quotient.mk I)

instance quotientParameterPrime_isPrime (I m : Ideal A) [m.IsPrime] (hI : I ≤ m) :
    (quotientParameterPrime I m hI).IsPrime :=
  Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk I) (I := m)
    Ideal.Quotient.mk_surjective
    (by simpa -congrConsts only [Ideal.mk_ker] using hI)

instance quotientParameterPrime_isMaximal (I m : Ideal A) [m.IsMaximal] (hI : I ≤ m) :
    (quotientParameterPrime I m hI).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le (f := Ideal.Quotient.mk I) (m := m)
    Ideal.Quotient.mk_surjective
    (by simpa -congrConsts only [Ideal.mk_ker] using hI)

@[simp] theorem mem_quotientParameterPrime_mk (I m : Ideal A) (hI : I ≤ m) (a : A) :
    Ideal.Quotient.mk I a ∈ quotientParameterPrime I m hI ↔ a ∈ m :=
  Ideal.mem_quotient_iff_mem hI

def parameterLocalizedIdeal (I m : Ideal A) [m.IsPrime] :
    Ideal (Localization.AtPrime m) :=
  I.map (algebraMap A (Localization.AtPrime m))

variable (I m : Ideal A) [m.IsPrime] (hI : I ≤ m)

def parameterLocalizationMap :
    Localization.AtPrime m →+* Localization.AtPrime (quotientParameterPrime I m hI) :=
  IsLocalization.map (Localization.AtPrime (quotientParameterPrime I m hI))
    (Ideal.Quotient.mk I) (M := m.primeCompl)
    (S := Localization.AtPrime m)
    (T := (quotientParameterPrime I m hI).primeCompl) (by
      intro a ha
      change Ideal.Quotient.mk I a ∉ quotientParameterPrime I m hI
      exact fun h => ha ((mem_quotientParameterPrime_mk I m hI a).mp h))

@[simp] theorem parameterLocalizationMap_algebraMap (a : A) :
    parameterLocalizationMap I m hI (algebraMap A (Localization.AtPrime m) a) =
      algebraMap (A ⧸ I) (Localization.AtPrime (quotientParameterPrime I m hI))
        (Ideal.Quotient.mk I a) :=
  IsLocalization.map_eq _ a

theorem parameterLocalizedIdeal_le_ker :
    parameterLocalizedIdeal I m ≤ RingHom.ker (parameterLocalizationMap I m hI) := by
  rw [parameterLocalizedIdeal, Ideal.map_le_iff_le_comap]
  intro a ha
  change parameterLocalizationMap I m hI (algebraMap A (Localization.AtPrime m) a) = 0
  rw [parameterLocalizationMap_algebraMap,
    (Ideal.Quotient.eq_zero_iff_mem).mpr ha, map_zero]

def parameterLocalQuotientForward :
    (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) →+*
      Localization.AtPrime (quotientParameterPrime I m hI) :=
  Ideal.Quotient.lift _ (parameterLocalizationMap I m hI)
    (fun x hx => (RingHom.mem_ker (f := parameterLocalizationMap I m hI) (r := x)).mp
      (parameterLocalizedIdeal_le_ker I m hI hx))

@[simp] theorem parameterLocalQuotientForward_mk (x : Localization.AtPrime m) :
    parameterLocalQuotientForward I m hI (Ideal.Quotient.mk _ x) =
      parameterLocalizationMap I m hI x := rfl

def parameterQuotientToLocalQuotient :
    (A ⧸ I) →+* (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :=
  Ideal.Quotient.lift I
    ((Ideal.Quotient.mk (parameterLocalizedIdeal I m)).comp
      (algebraMap A (Localization.AtPrime m)))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))

@[simp] theorem parameterQuotientToLocalQuotient_mk (a : A) :
    parameterQuotientToLocalQuotient I m (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (parameterLocalizedIdeal I m)
        (algebraMap A (Localization.AtPrime m) a) := rfl

theorem parameterQuotientToLocalQuotient_units
    (s : (quotientParameterPrime I m hI).primeCompl) :
    IsUnit (parameterQuotientToLocalQuotient I m (s : A ⧸ I)) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ I)
  have ham : a ∉ m := by
    intro ham
    apply s.property
    change (s : A ⧸ I) ∈ m.map (Ideal.Quotient.mk I)
    rw [← ha]
    exact Ideal.mem_map_of_mem _ ham
  rw [← ha, parameterQuotientToLocalQuotient_mk]
  exact (IsLocalization.map_units (Localization.AtPrime m) (⟨a, ham⟩ : m.primeCompl)).map
    (Ideal.Quotient.mk (parameterLocalizedIdeal I m))

def parameterLocalQuotientReverse :
    Localization.AtPrime (quotientParameterPrime I m hI) →+*
      (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :=
  IsLocalization.lift (M := (quotientParameterPrime I m hI).primeCompl)
    (S := Localization.AtPrime (quotientParameterPrime I m hI))
    (parameterQuotientToLocalQuotient_units I m hI)

@[simp] theorem parameterLocalQuotientReverse_algebraMap (x : A ⧸ I) :
    parameterLocalQuotientReverse I m hI
      (algebraMap (A ⧸ I) (Localization.AtPrime (quotientParameterPrime I m hI)) x) =
      parameterQuotientToLocalQuotient I m x :=
  IsLocalization.lift_eq _ x

theorem parameterLocalQuotient_reverse_forward :
    (parameterLocalQuotientReverse I m hI).comp (parameterLocalQuotientForward I m hI) =
      RingHom.id (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext m.primeCompl
  apply RingHom.ext
  intro a
  simp -congrConsts only [RingHom.comp_apply, RingHom.id_apply, parameterLocalQuotientForward_mk,
    parameterLocalizationMap_algebraMap, parameterLocalQuotientReverse_algebraMap,
    parameterQuotientToLocalQuotient_mk]

theorem parameterLocalQuotient_forward_reverse :
    (parameterLocalQuotientForward I m hI).comp (parameterLocalQuotientReverse I m hI) =
      RingHom.id (Localization.AtPrime (quotientParameterPrime I m hI)) := by
  apply IsLocalization.ringHom_ext (quotientParameterPrime I m hI).primeCompl
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  simp -congrConsts only [RingHom.comp_apply, RingHom.id_apply, parameterLocalQuotientReverse_algebraMap,
    parameterQuotientToLocalQuotient_mk, parameterLocalQuotientForward_mk,
    parameterLocalizationMap_algebraMap]

def localizationQuotientParametersEquiv :
    (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) ≃+*
      Localization.AtPrime (quotientParameterPrime I m hI) where
  toFun := parameterLocalQuotientForward I m hI
  invFun := parameterLocalQuotientReverse I m hI
  left_inv x := RingHom.congr_fun (parameterLocalQuotient_reverse_forward I m hI) x
  right_inv x := RingHom.congr_fun (parameterLocalQuotient_forward_reverse I m hI) x
  map_mul' := (parameterLocalQuotientForward I m hI).map_mul
  map_add' := (parameterLocalQuotientForward I m hI).map_add

@[simp] theorem localizationQuotientParametersEquiv_mk_algebraMap (a : A) :
    localizationQuotientParametersEquiv I m hI
      (Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime m) a)) =
    algebraMap (A ⧸ I) (Localization.AtPrime (quotientParameterPrime I m hI))
      (Ideal.Quotient.mk I a) :=
  parameterLocalizationMap_algebraMap I m hI a

include hI in

theorem parameterLocalQuotient_isLocalRing :
    IsLocalRing (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :=
  (localizationQuotientParametersEquiv I m hI).symm.isLocalRing

theorem localizationQuotientParametersEquiv_maximalIdeal :
    letI := parameterLocalQuotient_isLocalRing I m hI
    (IsLocalRing.maximalIdeal (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m)).map
      (localizationQuotientParametersEquiv I m hI).toRingHom =
      IsLocalRing.maximalIdeal (Localization.AtPrime (quotientParameterPrime I m hI)) := by
  let := parameterLocalQuotient_isLocalRing I m hI
  exact IsLocalRing.map_ringEquiv_maximalIdeal (localizationQuotientParametersEquiv I m hI)

def localizationQuotientParametersResidueEquiv :
    letI := parameterLocalQuotient_isLocalRing I m hI
    IsLocalRing.ResidueField (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime (quotientParameterPrime I m hI)) := by
  letI := parameterLocalQuotient_isLocalRing I m hI
  exact IsLocalRing.ResidueField.mapEquiv (localizationQuotientParametersEquiv I m hI)

theorem localizationQuotientParametersResidueEquiv_residue
    (x : Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) :
    letI := parameterLocalQuotient_isLocalRing I m hI
    localizationQuotientParametersResidueEquiv I m hI (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (localizationQuotientParametersEquiv I m hI x) := by
  let := parameterLocalQuotient_isLocalRing I m hI
  let : IsLocalHom (localizationQuotientParametersEquiv I m hI).toRingHom :=
    IsLocalHom.of_surjective (localizationQuotientParametersEquiv I m hI).toRingHom
      (localizationQuotientParametersEquiv I m hI).surjective
  exact IsLocalRing.ResidueField.map_residue
    (localizationQuotientParametersEquiv I m hI).toRingHom x

theorem parameterLocalizedIdeal_span_singleton (x : A) :
    parameterLocalizedIdeal (Ideal.span {x}) m =
      Ideal.span {algebraMap A (Localization.AtPrime m) x} := by
  simp -congrConsts only [parameterLocalizedIdeal, Ideal.map_span, Set.image_singleton]

variable {B : Type*} [CommRing B]

local instance parameterEquivImage_isPrime (e : A ≃+* B) (P : Ideal A) [P.IsPrime] :
    (P.map e.toRingHom).IsPrime :=
  Ideal.map_isPrime_of_equiv e

theorem atPrimeImage_comap (e : A ≃+* B) (P : Ideal A) :
    P = (P.map e.toRingHom).comap e.toRingHom := by
  ext a
  change a ∈ P ↔ e a ∈ P.map e.toRingHom
  exact Ideal.apply_mem_of_equiv_iff.symm

def atPrimeEquivOfRingEquiv (e : A ≃+* B) (P : Ideal A) [P.IsPrime] :
    Localization.AtPrime P ≃+* Localization.AtPrime (P.map e.toRingHom) :=
  PiExponentJets.W22.primeLocalizationEquiv e P (P.map e.toRingHom)
    (atPrimeImage_comap e P)

@[simp] theorem atPrimeEquivOfRingEquiv_algebraMap
    (e : A ≃+* B) (P : Ideal A) [P.IsPrime] (a : A) :
    atPrimeEquivOfRingEquiv e P (algebraMap A (Localization.AtPrime P) a) =
      algebraMap B (Localization.AtPrime (P.map e.toRingHom)) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (PiExponentJets.W22.primeCompl_map_eq_of_comap e P (P.map e.toRingHom)
      (atPrimeImage_comap e P)) a

def localizationQuotientParametersEquivTrans (e : (A ⧸ I) ≃+* B) :
    (Localization.AtPrime m ⧸ parameterLocalizedIdeal I m) ≃+*
      Localization.AtPrime ((quotientParameterPrime I m hI).map e.toRingHom) :=
  (localizationQuotientParametersEquiv I m hI).trans
    (atPrimeEquivOfRingEquiv e (quotientParameterPrime I m hI))

@[simp] theorem localizationQuotientParametersEquivTrans_mk_algebraMap
    (e : (A ⧸ I) ≃+* B) (a : A) :
    localizationQuotientParametersEquivTrans I m hI e
      (Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime m) a)) =
      algebraMap B
        (Localization.AtPrime ((quotientParameterPrime I m hI).map e.toRingHom))
        (e (Ideal.Quotient.mk I a)) := by
  simp -congrConsts only [localizationQuotientParametersEquivTrans, RingEquiv.trans_apply,
    localizationQuotientParametersEquiv_mk_algebraMap, atPrimeEquivOfRingEquiv_algebraMap]

end PiExponentSiegel.W23

end

end OAI

end Source013_010

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeResidueAlgebraEquiv
section Source013_011


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

variable {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
variable [Algebra K R] [Algebra K S]
variable (e : R ≃ₐ[K] S) (P : Ideal R) [P.IsPrime]

instance primeResidueImage_isPrime : (P.map e.toRingHom).IsPrime :=
  Ideal.map_isPrime_of_equiv e

def primeResidueRingEquiv : P.ResidueField ≃+* (P.map e.toRingHom).ResidueField :=
  IsLocalRing.ResidueField.mapEquiv
    (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv e.toRingEquiv P)

@[simp] theorem primeResidueRingEquiv_algebraMap (r : R) :
    primeResidueRingEquiv e P (algebraMap R P.ResidueField r) =
      algebraMap S (P.map e.toRingHom).ResidueField (e r) := by
  change IsLocalRing.residue (Localization.AtPrime (P.map e.toRingHom))
      (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv e.toRingEquiv P
        (algebraMap R (Localization.AtPrime P) r)) =
    IsLocalRing.residue (Localization.AtPrime (P.map e.toRingHom))
      (algebraMap S (Localization.AtPrime (P.map e.toRingHom)) (e r))
  exact congrArg (IsLocalRing.residue (Localization.AtPrime (P.map e.toRingHom)))
    (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv_algebraMap e.toRingEquiv P r)

def primeResidueAlgEquiv : P.ResidueField ≃ₐ[K] (P.map e.toRingHom).ResidueField where
  __ := primeResidueRingEquiv e P
  commutes' a := by
    change primeResidueRingEquiv e P (algebraMap K P.ResidueField a) = _
    rw [IsScalarTower.algebraMap_apply K R P.ResidueField,
      primeResidueRingEquiv_algebraMap, e.commutes]
    exact (IsScalarTower.algebraMap_apply K S (P.map e.toRingHom).ResidueField a).symm

@[simp] theorem primeResidueAlgEquiv_algebraMap (r : R) :
    primeResidueAlgEquiv e P (algebraMap R P.ResidueField r) =
      algebraMap S (P.map e.toRingHom).ResidueField (e r) :=
  primeResidueRingEquiv_algebraMap e P r

theorem primeResidueAlgEquiv_transcendenceBasis {ι : Type*} (x : ι → P.ResidueField)
    (hx : IsTranscendenceBasis K x) :
    IsTranscendenceBasis K (fun i => primeResidueAlgEquiv e P (x i)) :=
  (primeResidueAlgEquiv e P).isTranscendenceBasis hx

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source013_011

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateFiniteSlice
section Source014_000


namespace OAI

noncomputable section
namespace PiExponent.CoordinateFiniteSlice

open PiExponentJets.PolynomialLocalResidueResolution

variable {K ι : Type*} [Field K]

def coordinateEquiv (A : Finset ι) :
    Fin A.card ⊕ {i // i ∉ A} ≃ ι := by
  classical
  exact (Equiv.sumCongr A.equivFin.symm (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ A))

@[simp] theorem coordinateEquiv_inl (A : Finset ι) (i : Fin A.card) :
    coordinateEquiv A (Sum.inl i) = (A.equivFin.symm i).val := rfl

@[simp] theorem coordinateEquiv_inr (A : Finset ι) (i : {i // i ∉ A}) :
    coordinateEquiv A (Sum.inr i) = i.val := rfl

def coordinateRenaming (A : Finset ι) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K :=
  MvPolynomial.renameEquiv K (coordinateEquiv A).symm

@[simp] theorem coordinateRenaming_X_inl (A : Finset ι) (i : Fin A.card) :
    coordinateRenaming (K := K) A (MvPolynomial.X (A.equivFin.symm i).val) =
      MvPolynomial.X (Sum.inl i) := by
  change MvPolynomial.rename (coordinateEquiv A).symm
    (MvPolynomial.X (coordinateEquiv A (Sum.inl i))) = _
  rw [MvPolynomial.rename_X, Equiv.symm_apply_apply]

@[simp] theorem coordinateRenaming_X_inr (A : Finset ι) (i : {i // i ∉ A}) :
    coordinateRenaming (K := K) A (MvPolynomial.X i.val) =
      MvPolynomial.X (Sum.inr i) := by
  change MvPolynomial.rename (coordinateEquiv A).symm
    (MvPolynomial.X (coordinateEquiv A (Sum.inr i))) = _
  rw [MvPolynomial.rename_X, Equiv.symm_apply_apply]

abbrev splitPrime (Q : Ideal (MvPolynomial ι K)) (A : Finset ι) :
    Ideal (MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K) :=
  Q.map (coordinateRenaming (K := K) A).toRingHom

instance splitPrime_isPrime (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) :
    (splitPrime Q A).IsPrime := Ideal.map_isPrime_of_equiv (coordinateRenaming A)

def residueEquiv (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) :
    Q.ResidueField ≃ₐ[K] (splitPrime Q A).ResidueField :=
  primeResidueAlgEquiv (coordinateRenaming A) Q

@[simp] theorem residueEquiv_coordinate_inl
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) (i : Fin A.card) :
    residueEquiv Q A
      (algebraMap (MvPolynomial ι K) Q.ResidueField (MvPolynomial.X (A.equivFin.symm i).val)) =
    algebraMap (MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K) (splitPrime Q A).ResidueField (MvPolynomial.X (Sum.inl i)) := by
  simpa -congrConsts only [residueEquiv, splitPrime, coordinateRenaming_X_inl] using
    primeResidueAlgEquiv_algebraMap (coordinateRenaming (K := K) A) Q
      (MvPolynomial.X (A.equivFin.symm i).val)

@[simp] theorem residueEquiv_coordinate_inr
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) (i : {i // i ∉ A}) :
    residueEquiv Q A
      (algebraMap (MvPolynomial ι K) Q.ResidueField (MvPolynomial.X i.val)) =
    algebraMap (MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K) (splitPrime Q A).ResidueField (MvPolynomial.X (Sum.inr i)) := by
  simpa -congrConsts only [residueEquiv, splitPrime, coordinateRenaming_X_inr] using
    primeResidueAlgEquiv_algebraMap (coordinateRenaming (K := K) A) Q (MvPolynomial.X i.val)

theorem complementary_transcendenceBasis
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hB : IsTranscendenceBasis K (fun i : {i // i ∉ A} =>
      algebraMap (MvPolynomial ι K) Q.ResidueField (MvPolynomial.X i.val))) :
    IsTranscendenceBasis K (fun i : {i // i ∉ A} =>
      algebraMap (MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K) (splitPrime Q A).ResidueField (MvPolynomial.X (Sum.inr i))) := by
  simpa -congrConsts only [Function.comp_def, residueEquiv_coordinate_inr] using (residueEquiv Q A).isTranscendenceBasis hB

theorem splitPrime_mem_minimalPrimes
    (Q I : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hQ : Q ∈ I.minimalPrimes) :
    splitPrime Q A ∈ (I.map (coordinateRenaming (K := K) A).toRingHom).minimalPrimes := by
  rw [Ideal.minimalPrimes_map_of_surjective (f := (coordinateRenaming (K := K) A).toRingHom)
    (coordinateRenaming (K := K) A).surjective]
  have hk : RingHom.ker (coordinateRenaming (K := K) A).toRingHom = ⊥ := by
    ext p
    change coordinateRenaming (K := K) A p = 0 ↔ p = 0
    exact (coordinateRenaming (K := K) A).map_eq_zero_iff
  rw [hk, sup_bot_eq]
  exact ⟨Q, hQ, rfl⟩

def residueCoordinates (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (i : ι) : Q.ResidueField :=
  algebraMap (MvPolynomial ι K) Q.ResidueField (MvPolynomial.X i)

def slicePoint (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (i : Fin A.card) : Q.ResidueField := residueCoordinates Q (A.equivFin.symm i)

@[simp] theorem enumeratedSliceMap_X_inl
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) (i : Fin A.card) :
    WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)
      (MvPolynomial.X (A.equivFin.symm i).val) = MvPolynomial.X i := by
  simp -congrConsts [WeightedSliceDegree.enumeratedSliceMap,
    WeightedSliceDegree.sliceMap_X_mem (C := K) A (residueCoordinates Q)
      (A.equivFin.symm i).val (A.equivFin.symm i).property]

@[simp] theorem enumeratedSliceMap_X_inr
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) (i : {i // i ∉ A}) :
    WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)
      (MvPolynomial.X i.val) = MvPolynomial.C (residueCoordinates Q i.val) := by
  simp -congrConsts [WeightedSliceDegree.enumeratedSliceMap,
    WeightedSliceDegree.sliceMap_X_notMem (C := K) A (residueCoordinates Q) i.val i.property]

theorem residueEquiv_symm_coordinate_inl
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) (i : Fin A.card) :
    (residueEquiv Q A).symm
      (algebraMap (MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K) (splitPrime Q A).ResidueField (MvPolynomial.X (Sum.inl i))) =
      slicePoint Q A i := by
  apply (residueEquiv Q A).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (residueEquiv_coordinate_inl Q A i).symm

theorem residueEquiv_symm_coordinate_inr
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) (i : {i // i ∉ A}) :
    (residueEquiv Q A).symm
      (algebraMap (MvPolynomial (Fin A.card ⊕ {i // i ∉ A}) K) (splitPrime Q A).ResidueField (MvPolynomial.X (Sum.inr i))) =
      residueCoordinates Q i.val := by
  apply (residueEquiv Q A).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (residueEquiv_coordinate_inr Q A i).symm

end PiExponent.CoordinateFiniteSlice

end

end OAI

end Source014_000

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalLengthTransport
section Source014_001


namespace OAI

noncomputable section
namespace PiExponent.LocalLengthTransport

abbrev localLength {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (I : Ideal R) : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))

theorem localLength_congr {R : Type*} [CommRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime] (hPQ : P = Q) (I : Ideal R) :
    localLength P I = localLength Q I := by
  subst Q
  rfl

variable {R S : Type*} [CommRing R] [CommRing S]
variable (P : Ideal R) (Q : Ideal S) [P.IsPrime] [Q.IsPrime]

theorem localizedIdeal_map_eq
    (f : R →+* S) (e : Localization.AtPrime P ≃+* Localization.AtPrime Q)
    (he : ∀ r : R, e (algebraMap R (Localization.AtPrime P) r) =
      algebraMap S (Localization.AtPrime Q) (f r))
    (I : Ideal R) :
    (I.map (algebraMap R (Localization.AtPrime P))).map e.toRingHom =
      (I.map f).map (algebraMap S (Localization.AtPrime Q)) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext he

theorem localLength_eq_map
    (f : R →+* S) (e : Localization.AtPrime P ≃+* Localization.AtPrime Q)
    (he : ∀ r : R, e (algebraMap R (Localization.AtPrime P) r) =
      algebraMap S (Localization.AtPrime Q) (f r))
    (I : Ideal R) :
    localLength P I = localLength Q (I.map f) :=
  PiExponentJets.W22.quotient_length_eq_of_ringEquiv e _ _
    (localizedIdeal_map_eq P Q f e he I).symm

theorem localLength_eq_of_localizedIdeal_map
    (e : Localization.AtPrime P ≃+* Localization.AtPrime Q)
    (I : Ideal R) (J : Ideal S)
    (hIJ : (I.map (algebraMap R (Localization.AtPrime P))).map e.toRingHom =
      J.map (algebraMap S (Localization.AtPrime Q))) :
    localLength P I = localLength Q J :=
  PiExponentJets.W22.quotient_length_eq_of_ringEquiv e _ _ hIJ.symm

end PiExponent.LocalLengthTransport

end

end OAI

end Source014_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedBezout
section Source014_002


namespace OAI

namespace PiExponent.WeightedBezout

open scoped BigOperators

variable {k σ τ : Type*} [Field k]

noncomputable def translatedPowerSubstitution (w : σ → ℕ) (a : σ → k) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i ^ w i)

@[simp] theorem translatedPowerSubstitution_X (w : σ → ℕ) (a : σ → k) (i : σ) :
    translatedPowerSubstitution w a (MvPolynomial.X i) =
      MvPolynomial.C (a i) + MvPolynomial.X i ^ w i := by
  simp -congrConsts [translatedPowerSubstitution]

@[simp] theorem translatedPowerSubstitution_C (w : σ → ℕ) (a : σ → k) (c : k) :
    translatedPowerSubstitution w a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp -congrConsts [translatedPowerSubstitution]

theorem totalDegree_aeval_monomial_le (w : σ → ℕ) (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (d : σ →₀ ℕ) (c : k) :
    (MvPolynomial.aeval g (MvPolynomial.monomial d c)).totalDegree ≤
      Finsupp.weight w d := by
  classical
  rw [MvPolynomial.aeval_monomial]
  calc
    _ ≤ (MvPolynomial.C c).totalDegree +
        (d.prod fun i e => g i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i ∈ d.support, d i * w i := by
      simp -congrConsts only [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      exact Finset.sum_le_sum (fun i hi => (MvPolynomial.totalDegree_pow (g i) (d i)).trans
        (Nat.mul_le_mul_left (d i) (hg i)))
    _ = _ := by simp -congrConsts [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

theorem totalDegree_aeval_le_weighted (w : σ → ℕ) (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (p : MvPolynomial σ k) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.weightedTotalDegree w := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  exact (totalDegree_aeval_monomial_le w g hg d (p.coeff d)).trans
    (MvPolynomial.le_weightedTotalDegree w hd)

theorem translatedPowerSubstitution_totalDegree (w : σ → ℕ) (a : σ → k)
    (p : MvPolynomial σ k) :
    (translatedPowerSubstitution w a p).totalDegree ≤ p.weightedTotalDegree w := by
  apply totalDegree_aeval_le_weighted
  intro i
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp -congrConsts)

noncomputable def translation (a : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)

theorem translatedPowerSubstitution_factor (w : σ → ℕ) (a : σ → k) :
    translatedPowerSubstitution w a =
      (MvPolynomial.aeval (fun i => MvPolynomial.X i ^ w i)).comp (translation a) := by
  ext i
  simp -congrConsts [translatedPowerSubstitution, translation]

noncomputable def translationEquiv (a : σ → k) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (translation a) (translation (-a))
    (by ext i; simp -congrConsts [translation])
    (by ext i; simp -congrConsts [translation])

noncomputable def pointIdeal (a : σ → k) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (MvPolynomial.aeval a).toRingHom

instance pointIdeal_isMaximal (a : σ → k) : (pointIdeal a).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨MvPolynomial.C c, by simp -congrConsts⟩

@[simp] theorem mem_pointIdeal (a : σ → k) (p : MvPolynomial σ k) :
    p ∈ pointIdeal a ↔ MvPolynomial.aeval a p = 0 := Iff.rfl

theorem pointIdeal_eq_span (a : σ → k) :
    pointIdeal a = Ideal.span (Set.range (fun i =>
      MvPolynomial.X i - MvPolynomial.C (a i))) := by
  let J : Ideal (MvPolynomial σ k) := Ideal.span (Set.range (fun i =>
    MvPolynomial.X i - MvPolynomial.C (a i)))
  have hJ : J ≤ pointIdeal a := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    simp -congrConsts
  apply le_antisymm _ hJ
  have heval : Ideal.Quotient.mk J =
      ((Ideal.Quotient.mk J).comp MvPolynomial.C).comp (MvPolynomial.aeval a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp -congrConsts
    · intro i
      simp -congrConsts only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, rfl⟩
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [heval]
  simp -congrConsts only [RingHom.comp_apply]
  change (Ideal.Quotient.mk J) (MvPolynomial.C (MvPolynomial.aeval a p)) = 0
  rw [(mem_pointIdeal a p).mp hp, map_zero, map_zero]

theorem translatedPowerSubstitution_eval_origin (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    (MvPolynomial.aeval (0 : σ → k)).comp (translatedPowerSubstitution w a) =
      MvPolynomial.aeval a := by
  ext i
  simp -congrConsts [translatedPowerSubstitution, zero_pow (hw i).ne']

theorem translatedPowerSubstitution_comap_origin (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    (pointIdeal (0 : σ → k)).comap (translatedPowerSubstitution w a).toRingHom =
      pointIdeal a := by
  ext p
  change MvPolynomial.aeval (0 : σ → k) (translatedPowerSubstitution w a p) = 0 ↔ _
  have h := congrArg (fun f : MvPolynomial σ k →ₐ[k] k => f p)
    (translatedPowerSubstitution_eval_origin w a hw)
  change MvPolynomial.aeval (0 : σ → k) (translatedPowerSubstitution w a p) =
    MvPolynomial.aeval a p at h
  rw [h]
  rfl

theorem prime_over_pointIdeal_eq_origin (w : σ → ℕ) (a : σ → k)
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQ : pointIdeal a ≤ Q.comap (translatedPowerSubstitution w a).toRingHom) :
    Q = pointIdeal (0 : σ → k) := by
  have hle : pointIdeal (0 : σ → k) ≤ Q := by
    rw [pointIdeal_eq_span]
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    have hi : MvPolynomial.X i - MvPolynomial.C (a i) ∈ pointIdeal a := by simp -congrConsts
    have hp := hQ hi
    change translatedPowerSubstitution w a (MvPolynomial.X i - MvPolynomial.C (a i)) ∈ Q at hp
    have hpow : MvPolynomial.X i ^ w i ∈ Q := by
      simpa -congrConsts only [map_sub, translatedPowerSubstitution_X, translatedPowerSubstitution_C,
        add_sub_cancel_left] using hp
    change MvPolynomial.X i - MvPolynomial.C (0 : k) ∈ Q
    rw [MvPolynomial.C_0, sub_zero]
    exact (inferInstance : Q.IsPrime).mem_of_pow_mem (w i) hpow
  exact ((inferInstance : (pointIdeal (0 : σ → k)).IsMaximal).eq_of_le
    (inferInstance : Q.IsPrime).ne_top hle).symm

theorem pointIdeal_map_translatedPowerSubstitution (w : σ → ℕ) (a : σ → k) :
    (pointIdeal a).map (translatedPowerSubstitution w a).toRingHom =
      Ideal.span (Set.range (fun i => (MvPolynomial.X i : MvPolynomial σ k) ^ w i)) := by
  rw [pointIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  change translatedPowerSubstitution w a (MvPolynomial.X i - MvPolynomial.C (a i)) = _
  simp -congrConsts

theorem translatedPowerSubstitution_totalDegree_real (w : σ → ℕ) (a : σ → k)
    (ρ : σ → ℝ) (M N : ℝ) (hM : 0 ≤ M) (hMN : 0 ≤ M * N)
    (hw : ∀ i, (w i : ℝ) = M * ρ i) (p : MvPolynomial σ k)
    (hp : ∀ d ∈ p.support, (∑ i ∈ d.support, (d i : ℝ) * ρ i) ≤ N) :
    ((translatedPowerSubstitution w a p).totalDegree : ℝ) ≤ M * N := by
  have hb : p.weightedTotalDegree w ≤ ⌊M * N⌋₊ := by
    apply Finset.sup_le
    intro d hd
    apply (Nat.le_floor_iff hMN).mpr
    calc
      (Finsupp.weight w d : ℝ) = M * ∑ i ∈ d.support, (d i : ℝ) * ρ i := by
        rw [Finsupp.weight_apply]
        simp -congrConsts only [Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
        simp_rw [hw]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ M * N := mul_le_mul_of_nonneg_left (hp d hd) hM
  have hd := (translatedPowerSubstitution_totalDegree w a p).trans hb
  exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hMN)

theorem origin_minimalPrimes_map (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial σ k))
    (hI : pointIdeal a ∈ I.minimalPrimes) :
    pointIdeal (0 : σ → k) ∈
      (I.map (translatedPowerSubstitution w a).toRingHom).minimalPrimes := by
  let φ := (translatedPowerSubstitution w a).toRingHom
  have hc : (pointIdeal (0 : σ → k)).comap φ = pointIdeal a :=
    translatedPowerSubstitution_comap_origin w a hw
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    rw [hc]
    exact hI.1.2
  · intro Q hQ hQle
    let : Q.IsPrime := hQ.1
    have hIQ : I ≤ Q.comap φ := Ideal.map_le_iff_le_comap.mp hQ.2
    have hQP : Q.comap φ ≤ pointIdeal a := by
      rw [← hc]
      exact Ideal.comap_mono hQle
    have hPQ : pointIdeal a ≤ Q.comap φ := hI.2 ⟨inferInstance, hIQ⟩ hQP
    have heq := prime_over_pointIdeal_eq_origin w a Q hPQ
    exact heq.symm.le

end PiExponent.WeightedBezout

end OAI

end Source014_002

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.SeparablePointLength
section Source014_003


namespace OAI

namespace PiExponent.SeparablePointLength

open IsLocalRing TensorProduct

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable def coefficientBaseChangeEquiv :
    (MvPolynomial ι K) ⊗[K] E ≃ₐ[MvPolynomial ι K] MvPolynomial ι E :=
  Algebra.IsPushout.equiv K (MvPolynomial ι K) E (MvPolynomial ι E)

theorem coefficientExtension_flat :
    Module.Flat (MvPolynomial ι K) (MvPolynomial ι E) :=
  Module.Flat.of_linearEquiv (coefficientBaseChangeEquiv (K := K) (E := E) (ι := ι)).symm.toLinearEquiv

theorem coefficientExtension_finite [Module.Finite K E] :
    Module.Finite (MvPolynomial ι K) (MvPolynomial ι E) :=
  Module.Finite.equiv (coefficientBaseChangeEquiv (K := K) (E := E) (ι := ι)).toLinearEquiv

theorem coefficientExtension_unramified [Algebra.IsSeparable K E] :
    Algebra.FormallyUnramified (MvPolynomial ι K) (MvPolynomial ι E) := by
  let : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_isSeparable K E
  exact Algebra.FormallyUnramified.of_equiv (coefficientBaseChangeEquiv (K := K) (E := E) (ι := ι))

theorem length_quotient_map_of_unramified
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    (I : Ideal A) :
    Module.length B (B ⧸ I.map (algebraMap A B)) = Module.length A (A ⧸ I) := by
  rw [(Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange, Algebra.FormallyUnramified.map_maximalIdeal]
  let : IsSimpleModule B (B ⧸ maximalIdeal B) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  rw [Module.length_eq_one B (B ⧸ maximalIdeal B), mul_one]

noncomputable def contractedPoint (b : ι → E) : Ideal (MvPolynomial ι K) :=
  (WeightedBezout.pointIdeal b).comap (algebraMap (MvPolynomial ι K) (MvPolynomial ι E))

instance contractedPoint_isPrime (b : ι → E) : (contractedPoint (K := K) b).IsPrime := by
  unfold contractedPoint
  infer_instance

instance point_liesOver (b : ι → E) :
    (WeightedBezout.pointIdeal b).LiesOver (contractedPoint (K := K) b) := ⟨rfl⟩

theorem contractedPoint_eq_ker (b : ι → E) :
    contractedPoint (K := K) b = RingHom.ker (MvPolynomial.aeval b).toRingHom := by
  ext p
  change MvPolynomial.aeval b (MvPolynomial.map (algebraMap K E) p) = 0 ↔
    MvPolynomial.aeval b p = 0
  simp -congrConsts [MvPolynomial.aeval_def]

noncomputable def pointLocalMap (b : ι → E) :
    Localization.AtPrime (contractedPoint (K := K) b) →+*
      Localization.AtPrime (WeightedBezout.pointIdeal b) :=
  Localization.localRingHom (contractedPoint (K := K) b) (WeightedBezout.pointIdeal b)
    (algebraMap (MvPolynomial ι K) (MvPolynomial ι E)) rfl

@[instance_reducible] noncomputable def pointLocalAlgebra (b : ι → E) :
    Algebra (Localization.AtPrime (contractedPoint (K := K) b))
      (Localization.AtPrime (WeightedBezout.pointIdeal b)) :=
  Localization.AtPrime.algebraOfLiesOver (contractedPoint (K := K) b) (WeightedBezout.pointIdeal b)

theorem pointLocal_flat (b : ι → E) :
    letI := pointLocalAlgebra (K := K) b
    Module.Flat (Localization.AtPrime (contractedPoint (K := K) b))
      (Localization.AtPrime (WeightedBezout.pointIdeal b)) := by
  let := pointLocalAlgebra (K := K) b
  let : Module.Flat (MvPolynomial ι K) (MvPolynomial ι E) := coefficientExtension_flat
  infer_instance

theorem pointLocal_unramified [Algebra.IsSeparable K E] (b : ι → E) :
    letI := pointLocalAlgebra (K := K) b
    Algebra.FormallyUnramified (Localization.AtPrime (contractedPoint (K := K) b))
      (Localization.AtPrime (WeightedBezout.pointIdeal b)) := by
  let := pointLocalAlgebra (K := K) b
  let : Algebra.FormallyUnramified (MvPolynomial ι K) (MvPolynomial ι E) :=
    coefficientExtension_unramified
  exact Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial ι K) _ _

theorem pointLocal_essFiniteType [Module.Finite K E] (b : ι → E) :
    letI := pointLocalAlgebra (K := K) b
    Algebra.EssFiniteType (Localization.AtPrime (contractedPoint (K := K) b))
      (Localization.AtPrime (WeightedBezout.pointIdeal b)) := by
  let := pointLocalAlgebra (K := K) b
  let : Module.Finite (MvPolynomial ι K) (MvPolynomial ι E) := coefficientExtension_finite
  exact Algebra.EssFiniteType.of_comp (MvPolynomial ι K) _ _

@[simp] theorem pointLocalMap_algebraMap (b : ι → E) (p : MvPolynomial ι K) :
    pointLocalMap (K := K) b (algebraMap _ (Localization.AtPrime (contractedPoint (K := K) b)) p) =
      algebraMap _ (Localization.AtPrime (WeightedBezout.pointIdeal b))
        (MvPolynomial.map (algebraMap K E) p) :=
  Localization.localRingHom_to_map _ _ _ rfl p

instance pointLocalMap_isLocalHom (b : ι → E) :
    IsLocalHom (pointLocalMap (K := K) b) :=
  Localization.isLocalHom_localRingHom _ _ _ rfl

theorem pointLocalMap_ideal_map (b : ι → E) (I : Ideal (MvPolynomial ι K)) :
    (I.map (algebraMap _ (Localization.AtPrime (contractedPoint (K := K) b)))).map
        (pointLocalMap (K := K) b) =
      (I.map (MvPolynomial.map (algebraMap K E))).map
        (algebraMap _ (Localization.AtPrime (WeightedBezout.pointIdeal b))) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  exact pointLocalMap_algebraMap b p

theorem pointLocal_quotient_length [Module.Finite K E] [Algebra.IsSeparable K E]
    (b : ι → E) (I : Ideal (MvPolynomial ι K)) :
    Module.length (Localization.AtPrime (WeightedBezout.pointIdeal b))
      (Localization.AtPrime (WeightedBezout.pointIdeal b) ⧸
        (I.map (MvPolynomial.map (algebraMap K E))).map
          (algebraMap _ (Localization.AtPrime (WeightedBezout.pointIdeal b)))) =
    Module.length (Localization.AtPrime (contractedPoint (K := K) b))
      (Localization.AtPrime (contractedPoint (K := K) b) ⧸
        I.map (algebraMap _ (Localization.AtPrime (contractedPoint (K := K) b)))) := by
  let A := Localization.AtPrime (contractedPoint (K := K) b)
  let B := Localization.AtPrime (WeightedBezout.pointIdeal b)
  let := pointLocalAlgebra (K := K) b
  let : IsLocalHom (algebraMap A B) := pointLocalMap_isLocalHom b
  let : Module.Flat A B := pointLocal_flat b
  let : Algebra.EssFiniteType A B := pointLocal_essFiniteType b
  let : Algebra.FormallyUnramified A B := pointLocal_unramified b
  have h := length_quotient_map_of_unramified (B := B) (I.map (algebraMap _ A))
  change Module.length B (B ⧸ (I.map (algebraMap _ A)).map (pointLocalMap (K := K) b)) = _ at h
  rw [pointLocalMap_ideal_map] at h
  exact h

theorem point_mem_minimalPrimes_map [Module.Finite K E]
    (b : ι → E) (I : Ideal (MvPolynomial ι K))
    (hminimal : contractedPoint (K := K) b ∈ I.minimalPrimes) :
    WeightedBezout.pointIdeal b ∈
      (I.map (MvPolynomial.map (algebraMap K E))).minimalPrimes := by
  let : Module.Finite (MvPolynomial ι K) (MvPolynomial ι E) := coefficientExtension_finite
  change WeightedBezout.pointIdeal b ∈
    (I.map (algebraMap (MvPolynomial ι K) (MvPolynomial ι E))).minimalPrimes
  refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.mpr hminimal.1.2⟩, ?_⟩
  intro Q hQ hQP
  let : Q.IsPrime := hQ.1
  have hunder : Q.under (MvPolynomial ι K) ≤ contractedPoint (K := K) b :=
    Ideal.comap_mono hQP
  have hcont : contractedPoint (K := K) b ≤ Q.under (MvPolynomial ι K) :=
    hminimal.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.mp hQ.2⟩ hunder
  exact (Ideal.IsIntegral.mem_minimalPrimes_map_under
    (R := MvPolynomial ι K) (WeightedBezout.pointIdeal b)).2
      ⟨hQ.1, Ideal.map_le_iff_le_comap.mpr hcont⟩ hQP

end PiExponent.SeparablePointLength

end OAI

end Source014_003

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalResidueResolution
section Source014_004


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

section LocalCoefficientField
variable {K R ι : Type*} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]

def residueAlgHom : R →ₐ[K] IsLocalRing.ResidueField R :=
  { IsLocalRing.residue R with commutes' := fun _ => rfl }

theorem isUnit_aeval_of_residue_independent (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i)))
    (f : MvPolynomial ι K) (hf : f ≠ 0) : IsUnit (MvPolynomial.aeval x f) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit (MvPolynomial.aeval x f)).mp
  intro hz
  apply hf
  apply hx.eq_zero_of_aeval_eq_zero
  have he := MvPolynomial.comp_aeval_apply (f := x) (residueAlgHom (K := K) (R := R)) f
  exact he.symm.trans hz

def rationalCoefficientMap (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i))) :
    FractionRing (MvPolynomial ι K) →+* R :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K))
    (S := FractionRing (MvPolynomial ι K)) (g := (MvPolynomial.aeval x).toRingHom)
    (fun f => isUnit_aeval_of_residue_independent x hx f (nonZeroDivisors.coe_ne_zero f))

@[simp] theorem rationalCoefficientMap_polynomial (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i)))
    (f : MvPolynomial ι K) :
    rationalCoefficientMap x hx
      (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) f) =
        MvPolynomial.aeval x f :=
  IsLocalization.lift_eq _ _

theorem rationalCoefficientMap_injective (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i))) :
    Function.Injective (rationalCoefficientMap x hx) :=
  (rationalCoefficientMap x hx).injective

theorem residue_rationalCoefficientMap_injective (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i))) :
    Function.Injective ((IsLocalRing.residue R).comp (rationalCoefficientMap x hx)) :=
  ((IsLocalRing.residue R).comp (rationalCoefficientMap x hx)).injective

end LocalCoefficientField

variable (K : Type*) [Field K] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]

abbrev LocalPolynomialRing := Localization.AtPrime Q
abbrev LocalPolynomialResidue := Q.ResidueField

theorem actual_residue_field : LocalPolynomialResidue K n Q =
    IsLocalRing.ResidueField (LocalPolynomialRing K n Q) := rfl

def residueCoordinate (i : Fin n) : LocalPolynomialResidue K n Q :=
  algebraMap (MvPolynomial (Fin n) K) (LocalPolynomialResidue K n Q) (MvPolynomial.X i)

theorem localPolynomial_essFiniteType :
    Algebra.EssFiniteType K (LocalPolynomialRing K n Q) := by infer_instance

theorem localResidue_essFiniteType :
    Algebra.EssFiniteType K (LocalPolynomialResidue K n Q) := by
  exact Algebra.EssFiniteType.comp K (MvPolynomial (Fin n) K) _

theorem exists_separating_residue_basis [PerfectField K] :
    ∃ s : Finset (LocalPolynomialResidue K n Q),
      IsTranscendenceBasis K ((↑) : s → LocalPolynomialResidue K n Q) ∧
      Algebra.IsSeparable (IntermediateField.adjoin K (s : Set (LocalPolynomialResidue K n Q)))
        (LocalPolynomialResidue K n Q) := by
  let := localResidue_essFiniteType K n Q
  exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField K _

theorem exists_local_lifts (s : Finset (LocalPolynomialResidue K n Q)) :
    ∃ x : s → LocalPolynomialRing K n Q,
      ∀ i, IsLocalRing.residue (LocalPolynomialRing K n Q) (x i) = (i : LocalPolynomialResidue K n Q) := by
  classical
  choose x hx using fun i : s =>
    IsLocalRing.residue_surjective (R := LocalPolynomialRing K n Q) (i : LocalPolynomialResidue K n Q)
  exact ⟨x, hx⟩

theorem residue_coordinate_equations
    (s : Finset (LocalPolynomialResidue K n Q))
    [Algebra.IsSeparable
      (IntermediateField.adjoin K (s : Set (LocalPolynomialResidue K n Q)))
      (LocalPolynomialResidue K n Q)] (i : Fin n) :
    let F := IntermediateField.adjoin K (s : Set (LocalPolynomialResidue K n Q))
    let a := residueCoordinate K n Q i
    (minpoly F a).Monic ∧ Polynomial.aeval a (minpoly F a) = 0 ∧
      Polynomial.aeval a (Polynomial.derivative (minpoly F a)) ≠ 0 := by
  dsimp only
  refine ⟨minpoly.monic (Algebra.IsSeparable.isIntegral _ _), minpoly.aeval _ _, ?_⟩
  exact (Algebra.IsSeparable.isSeparable _ _).aeval_derivative_ne_zero (minpoly.aeval _ _)

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_004

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateTranscendenceLocalization
section Source014_005


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

variable (K : Type*) [Field K] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]

lemma residueCoordinate_aeval (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (residueCoordinate K n Q) f =
      algebraMap (MvPolynomial (Fin n) K) (LocalPolynomialResidue K n Q) f := by
  have he : MvPolynomial.aeval (residueCoordinate K n Q) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (LocalPolynomialResidue K n Q) := by
    ext i
    simp -congrConsts only [MvPolynomial.aeval_X]
    rfl
  exact AlgHom.congr_fun he f

theorem residueCoordinate_adjoin_top :
    IntermediateField.adjoin K (Set.range (residueCoordinate K n Q)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a, b, hb, hz⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin n) K ⧸ Q) z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply (IntermediateField.mem_adjoin_range_iff K (residueCoordinate K n Q) z).mpr
  refine ⟨f, g, ?_⟩
  simpa -congrConsts only [residueCoordinate_aeval,
    Ideal.algebraMap_quotient_residueField_mk] using hz.symm

theorem exists_coordinate_residue_basis :
    ∃ t : Set (LocalPolynomialResidue K n Q),
      t.Finite ∧ t ⊆ Set.range (residueCoordinate K n Q) ∧
      IsTranscendenceBasis K ((↑) : t → LocalPolynomialResidue K n Q) := by
  have htop := residueCoordinate_adjoin_top K n Q
  let : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range (residueCoordinate K n Q)))
      (LocalPolynomialResidue K n Q) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, ht, htb⟩ :=
    exists_isTranscendenceBasis_subset (R := K) (Set.range (residueCoordinate K n Q))
  exact ⟨t, (Set.finite_range _).subset ht, ht, htb⟩

theorem exists_coordinate_basis_indices :
    ∃ (t : Set (LocalPolynomialResidue K n Q)) (j : t → Fin n),
      t.Finite ∧ Function.Injective j ∧
      (∀ a, residueCoordinate K n Q (j a) = (a : LocalPolynomialResidue K n Q)) ∧
      IsTranscendenceBasis K ((↑) : t → LocalPolynomialResidue K n Q) := by
  classical
  obtain ⟨t, hfin, ht, htb⟩ := exists_coordinate_residue_basis K n Q
  choose j hj using fun a : t => ht a.property
  refine ⟨t, j, hfin, ?_, hj, htb⟩
  intro a b hab
  apply Subtype.ext
  exact (hj a).symm.trans ((congrArg (residueCoordinate K n Q) hab).trans (hj b))

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_005

-- Source: OAI.NumberTheory.PiExponent.Polynomials.CoefficientLocalizationMaximal
section Source014_006


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

section MaximalKernel
variable {F A L : Type*} [Field F] [CommRing A] [Field L]
variable [Algebra F A] [Algebra F L] [Algebra.IsAlgebraic F L]

theorem algebraic_field_kernel_isMaximal (f : A →ₐ[F] L) :
    (RingHom.ker f.toRingHom).IsMaximal := by
  apply Ideal.Quotient.maximal_of_isField
  exact MulEquiv.isField (Subalgebra.isField_of_algebraic f.range)
    (Ideal.quotientKerEquivRange f).toRingEquiv.toMulEquiv

end MaximalKernel

variable {R A L : Type*} [CommRing R] [CommRing A] [CommRing L]
variable (M : Submonoid R) [Algebra R A] [IsLocalization M A]

include M in

theorem extended_kernel_eq (f : R →+* L) (g : A →+* L)
    (h : g.comp (algebraMap R A) = f) :
    (RingHom.ker f).map (algebraMap R A) = RingHom.ker g := by
  have hk : (RingHom.ker g).comap (algebraMap R A) = RingHom.ker f := by
    ext x
    change g (algebraMap R A x) = 0 ↔ f x = 0
    have he := RingHom.congr_fun h x
    change g (algebraMap R A x) = f x at he
    rw [he]
  rw [← hk]
  exact IsLocalization.map_under M A (RingHom.ker g)

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_006

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialCoefficientLocalization
section Source014_007


namespace OAI

noncomputable section
namespace PiExponentSiegelAux.W09

variable (K : Type*) [Field K] (α β : Type*)

abbrev SplitPolynomial := MvPolynomial (α ⊕ β) K
abbrev CoefficientPolynomial := MvPolynomial β K
abbrev CoefficientFractionField := FractionRing (CoefficientPolynomial K β)
abbrev FractionCoefficientPolynomial := MvPolynomial α (CoefficientFractionField K β)

def coefficientDenominators : Submonoid (SplitPolynomial K α β) :=
  (nonZeroDivisors (CoefficientPolynomial K β)).map
    (MvPolynomial.rename (Sum.inr : β → α ⊕ β)).toRingHom

abbrev PolynomialCoefficientLocalization := Localization (coefficientDenominators K α β)

theorem coefficientRename_injective :
    Function.Injective (MvPolynomial.rename (Sum.inr : β → α ⊕ β) :
      CoefficientPolynomial K β → SplitPolynomial K α β) :=
  MvPolynomial.rename_injective _ Sum.inr_injective

@[simp] theorem mem_coefficientDenominators (p : SplitPolynomial K α β) :
    p ∈ coefficientDenominators K α β ↔
      ∃ f : CoefficientPolynomial K β, f ≠ 0 ∧ MvPolynomial.rename Sum.inr f = p := by
  simp -congrConsts [coefficientDenominators, Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]

@[simp] theorem sumAlgEquiv_coefficientRename (f : CoefficientPolynomial K β) :
    MvPolynomial.sumAlgEquiv K α β (MvPolynomial.rename Sum.inr f) = MvPolynomial.C f := by
  exact congrArg (fun g : CoefficientPolynomial K β →ₐ[K]
      MvPolynomial α (CoefficientPolynomial K β) => g f)
    (MvPolynomial.sumAlgEquiv_comp_rename_inr K α β)

theorem sumAlgEquiv_coefficientDenominators :
    (coefficientDenominators K α β).map (MvPolynomial.sumAlgEquiv K α β) =
      (nonZeroDivisors (CoefficientPolynomial K β)).map (MvPolynomial.C (σ := α)) := by
  ext y
  constructor
  · rintro ⟨x, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, (sumAlgEquiv_coefficientRename K α β f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨MvPolynomial.rename Sum.inr f, ⟨f, hf, rfl⟩,
      sumAlgEquiv_coefficientRename K α β f⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

local instance coefficientPolynomial_scalarTower :
    IsScalarTower K (MvPolynomial α (CoefficientPolynomial K β))
      (FractionCoefficientPolynomial K α β) :=
  IsScalarTower.of_algebraMap_eq (fun c => by
    change MvPolynomial.C (algebraMap K (CoefficientFractionField K β) c) =
      MvPolynomial.map
        (algebraMap (CoefficientPolynomial K β) (CoefficientFractionField K β))
        (MvPolynomial.C (MvPolynomial.C c))
    rw [MvPolynomial.map_C]
    exact congrArg (MvPolynomial.C (σ := α))
      (IsScalarTower.algebraMap_apply K (CoefficientPolynomial K β)
        (CoefficientFractionField K β) c))

def polynomialCoefficientLocalizationEquiv :
    PolynomialCoefficientLocalization K α β ≃ₐ[K] FractionCoefficientPolynomial K α β :=
  IsLocalization.algEquivOfAlgEquiv
    (PolynomialCoefficientLocalization K α β) (FractionCoefficientPolynomial K α β)
    (MvPolynomial.sumAlgEquiv K α β) (sumAlgEquiv_coefficientDenominators K α β)

@[simp] theorem polynomialCoefficientLocalizationEquiv_algebraMap
    (p : SplitPolynomial K α β) :
    polynomialCoefficientLocalizationEquiv K α β
      (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β) p) =
      MvPolynomial.map
        (algebraMap (CoefficientPolynomial K β) (CoefficientFractionField K β))
        (MvPolynomial.sumAlgEquiv K α β p) :=
  IsLocalization.algEquivOfAlgEquiv_eq (sumAlgEquiv_coefficientDenominators K α β) p

@[simp] theorem polynomialCoefficientLocalizationEquiv_X_inl (i : α) :
    polynomialCoefficientLocalizationEquiv K α β
      (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β)
        (MvPolynomial.X (Sum.inl i))) = MvPolynomial.X i := by
  rw [polynomialCoefficientLocalizationEquiv_algebraMap]
  rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]

@[simp] theorem polynomialCoefficientLocalizationEquiv_X_inr (j : β) :
    polynomialCoefficientLocalizationEquiv K α β
      (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β)
        (MvPolynomial.X (Sum.inr j))) =
      MvPolynomial.C (algebraMap (CoefficientPolynomial K β) (CoefficientFractionField K β)
        (MvPolynomial.X j)) := by
  rw [polynomialCoefficientLocalizationEquiv_algebraMap]
  rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C]

@[simp] theorem polynomialCoefficientLocalizationEquiv_coefficient
    (f : CoefficientPolynomial K β) :
    polynomialCoefficientLocalizationEquiv K α β
      (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β)
        (MvPolynomial.rename Sum.inr f)) =
      MvPolynomial.C (algebraMap (CoefficientPolynomial K β) (CoefficientFractionField K β) f) := by
  rw [polynomialCoefficientLocalizationEquiv_algebraMap,
    sumAlgEquiv_coefficientRename, MvPolynomial.map_C]

theorem polynomialCoefficientLocalizationEquiv_mk'
    (p : SplitPolynomial K α β) (s : coefficientDenominators K α β) :
    polynomialCoefficientLocalizationEquiv K α β
      (IsLocalization.mk' (PolynomialCoefficientLocalization K α β) p s) =
      IsLocalization.mk' (FractionCoefficientPolynomial K α β)
        (MvPolynomial.sumAlgEquiv K α β p)
        ⟨MvPolynomial.sumAlgEquiv K α β s,
          (sumAlgEquiv_coefficientDenominators K α β) ▸
            Submonoid.mem_map_of_mem (MvPolynomial.sumAlgEquiv K α β) s.property⟩ :=
  IsLocalization.algEquivOfAlgEquiv_mk' (sumAlgEquiv_coefficientDenominators K α β) p s

theorem coefficientDenominator_isUnit (f : CoefficientPolynomial K β) (hf : f ≠ 0) :
    IsUnit (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β)
      (MvPolynomial.rename Sum.inr f)) := by
  exact IsLocalization.map_units (PolynomialCoefficientLocalization K α β)
    ⟨MvPolynomial.rename Sum.inr f, (mem_coefficientDenominators K α β _).mpr ⟨f, hf, rfl⟩⟩

end PiExponentSiegelAux.W09

end

end OAI

end Source014_007

-- Source: OAI.NumberTheory.PiExponent.Polynomials.RationalResidueCoefficientField
section Source014_008


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K R ι : Type*} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]
variable (x : ι → R)
variable (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i)))

def rationalResidueEquiv : FractionRing (MvPolynomial ι K) ≃ₐ[K]
    IntermediateField.adjoin K (Set.range (fun i => IsLocalRing.residue R (x i))) :=
  IsFractionRing.algEquivOfAlgEquiv hx.aevalEquiv

@[simp] theorem rationalResidueEquiv_polynomial (f : MvPolynomial ι K) :
    ((rationalResidueEquiv x hx
      (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) f)) :
        IsLocalRing.ResidueField R) =
      MvPolynomial.aeval (fun i => IsLocalRing.residue R (x i)) f := by
  rw [rationalResidueEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  rfl

def residueCoefficientSection :
    IntermediateField.adjoin K (Set.range (fun i => IsLocalRing.residue R (x i))) →+* R :=
  (rationalCoefficientMap x hx).comp (rationalResidueEquiv x hx).symm.toRingHom

theorem residueCoefficientSection_residue :
    (IsLocalRing.residue R).comp (residueCoefficientSection x hx) =
      (IntermediateField.adjoin K
        (Set.range (fun i => IsLocalRing.residue R (x i)))).val.toRingHom := by
  have h : (IsLocalRing.residue R).comp (rationalCoefficientMap x hx) =
      ((IntermediateField.adjoin K
        (Set.range (fun i => IsLocalRing.residue R (x i)))).val.toRingHom).comp
          (rationalResidueEquiv x hx).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι K))
    apply RingHom.ext
    intro f
    change IsLocalRing.residue R
      (rationalCoefficientMap x hx (algebraMap _ (FractionRing (MvPolynomial ι K)) f)) =
      ((rationalResidueEquiv x hx (algebraMap _ (FractionRing (MvPolynomial ι K)) f)) :
        IsLocalRing.ResidueField R)
    rw [rationalCoefficientMap_polynomial, rationalResidueEquiv_polynomial]
    exact MvPolynomial.comp_aeval_apply (f := x) (residueAlgHom (K := K) (R := R)) f
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun h ((rationalResidueEquiv x hx).symm a)
  change IsLocalRing.residue R
    (rationalCoefficientMap x hx ((rationalResidueEquiv x hx).symm a)) = (a : IsLocalRing.ResidueField R)
  change IsLocalRing.residue R
    (rationalCoefficientMap x hx ((rationalResidueEquiv x hx).symm a)) =
      ((rationalResidueEquiv x hx ((rationalResidueEquiv x hx).symm a)) :
        IsLocalRing.ResidueField R) at ha
  rw [AlgEquiv.apply_symm_apply] at ha
  exact ha

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.SplitCoordinateClosedPoint
section Source014_009


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
open scoped IntermediateField

variable (K α β : Type*) [Field K]
variable (Q : Ideal (MvPolynomial (α ⊕ β) K)) [Q.IsPrime]

abbrev SplitLocalRing := Localization.AtPrime Q
abbrev SplitResidue := Q.ResidueField
abbrev SplitCoefficientField := FractionRing (MvPolynomial β K)

def splitLocalBeta (j : β) : SplitLocalRing K α β Q :=
  algebraMap (MvPolynomial (α ⊕ β) K) (SplitLocalRing K α β Q) (MvPolynomial.X (Sum.inr j))

def splitResidueBeta (j : β) : SplitResidue K α β Q :=
  IsLocalRing.residue (SplitLocalRing K α β Q) (splitLocalBeta K α β Q j)

variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))

@[reducible] def splitCoefficientResidueAlgebra :
    Algebra (SplitCoefficientField K β) (SplitResidue K α β Q) :=
  (((IntermediateField.adjoin K (Set.range (splitResidueBeta K α β Q))).val.toRingHom).comp
    (rationalResidueEquiv (splitLocalBeta K α β Q) hB.1).toRingHom).toAlgebra

theorem splitResidue_algebraic :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    Algebra.IsAlgebraic (SplitCoefficientField K β) (SplitResidue K α β Q) := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  have h := hB.isAlgebraic_field
  exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq
    (rationalResidueEquiv (splitLocalBeta K α β Q) hB.1)
    (RingEquiv.refl (SplitResidue K α β Q)) (by rfl)).mp h

def closedPointEvaluation :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    MvPolynomial α (SplitCoefficientField K β) →ₐ[SplitCoefficientField K β]
      SplitResidue K α β Q :=
  letI := splitCoefficientResidueAlgebra K α β Q hB
  MvPolynomial.aeval (fun i =>
    algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) (MvPolynomial.X (Sum.inl i)))

abbrev closedPointEvaluationRingHom :
    MvPolynomial α (SplitCoefficientField K β) →+* SplitResidue K α β Q :=
  letI := splitCoefficientResidueAlgebra K α β Q hB
  (closedPointEvaluation K α β Q hB).toRingHom

theorem closedPointEvaluation_kernel_maximal :
    (RingHom.ker (closedPointEvaluationRingHom K α β Q hB)).IsMaximal := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  let := splitResidue_algebraic K α β Q hB
  exact algebraic_field_kernel_isMaximal (closedPointEvaluation K α β Q hB)

theorem closedPointEvaluation_coefficient (f : MvPolynomial β K) :
    closedPointEvaluation K α β Q hB
      (MvPolynomial.C (algebraMap (MvPolynomial β K) (SplitCoefficientField K β) f)) =
      MvPolynomial.aeval (splitResidueBeta K α β Q) f := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  rw [closedPointEvaluation, MvPolynomial.aeval_C]
  change ((rationalResidueEquiv (splitLocalBeta K α β Q) hB.1
    (algebraMap (MvPolynomial β K) (SplitCoefficientField K β) f)) :
      SplitResidue K α β Q) = _
  exact rationalResidueEquiv_polynomial (splitLocalBeta K α β Q) hB.1 f

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.SplitClosedPointCompatibility
section Source014_010


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

variable (K α β : Type*) [Field K]
variable (Q : Ideal (MvPolynomial (α ⊕ β) K)) [Q.IsPrime]
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))

theorem closedPointEvaluation_original :
    ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom).comp
      (algebraMap (MvPolynomial (α ⊕ β) K)
        (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)) =
      algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change closedPointEvaluation K α β Q hB
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
        (algebraMap (MvPolynomial (α ⊕ β) K)
          (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
          (MvPolynomial.C a))) = _
    have h := closedPointEvaluation_coefficient K α β Q hB (MvPolynomial.C a)
    rw [← PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_coefficient] at h
    simpa -congrConsts only [RingHom.comp_apply, MvPolynomial.rename_C, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply K (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q),
      MvPolynomial.algebraMap_eq] using h
  · intro i
    cases i with
    | inl i =>
      let := splitCoefficientResidueAlgebra K α β Q hB
      change closedPointEvaluation K α β Q hB
        (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
          (algebraMap (MvPolynomial (α ⊕ β) K)
            (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
            (MvPolynomial.X (Sum.inl i)))) = _
      rw [PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_X_inl,
        closedPointEvaluation, MvPolynomial.aeval_X]
    | inr j =>
      let := splitCoefficientResidueAlgebra K α β Q hB
      change closedPointEvaluation K α β Q hB
        (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
          (algebraMap (MvPolynomial (α ⊕ β) K)
            (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
            (MvPolynomial.X (Sum.inr j)))) = _
      rw [PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_X_inr,
        closedPointEvaluation_coefficient, MvPolynomial.aeval_X]
      rfl

include hB in

theorem coefficientLocalization_extendedPrime_maximal :
    (Q.map (algebraMap (MvPolynomial (α ⊕ β) K)
      (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β))).IsMaximal := by
  have hker := extended_kernel_eq
    (PiExponentSiegelAux.W09.coefficientDenominators K α β)
    (algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q))
    ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom)
    (closedPointEvaluation_original K α β Q hB)
  rw [Ideal.ker_algebraMap_residueField] at hker
  rw [hker]
  change ((RingHom.ker (closedPointEvaluationRingHom K α β Q hB)).comap
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom).IsMaximal
  let := closedPointEvaluation_kernel_maximal K α β Q hB
  exact Ideal.comap_isMaximal_of_surjective _
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).surjective

theorem coefficientClosedPoint_comap :
    (RingHom.ker ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom)).comap
      (algebraMap (MvPolynomial (α ⊕ β) K)
        (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)) = Q := by
  ext f
  change closedPointEvaluation K α β Q hB
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
      (algebraMap _ (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β) f)) = 0 ↔ f ∈ Q
  have h := RingHom.congr_fun (closedPointEvaluation_original K α β Q hB) f
  change closedPointEvaluation K α β Q hB
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
      (algebraMap _ (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β) f)) =
        algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) f at h
  rw [h]
  exact Ideal.algebraMap_residueField_eq_zero

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_010

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialPrimeClosedPointEquiv
section Source014_011


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

variable (K α β : Type*) [Field K]
variable (Q : Ideal (MvPolynomial (α ⊕ β) K)) [Q.IsPrime]
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))

def coefficientClosedPoint :
    Ideal (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β) :=
  RingHom.ker ((closedPointEvaluationRingHom K α β Q hB).comp
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom)

instance coefficientClosedPoint_isMaximal :
    (coefficientClosedPoint K α β Q hB).IsMaximal := by
  change ((RingHom.ker (closedPointEvaluationRingHom K α β Q hB)).comap
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom).IsMaximal
  let := closedPointEvaluation_kernel_maximal K α β Q hB
  exact Ideal.comap_isMaximal_of_surjective _
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).surjective

abbrev CoefficientClosedLocal := Localization.AtPrime (coefficientClosedPoint K α β Q hB)

theorem closedLocal_isLocalizationAtOriginal :
    IsLocalization.AtPrime (CoefficientClosedLocal K α β Q hB) Q := by
  have h : IsLocalization.AtPrime (CoefficientClosedLocal K α β Q hB)
      ((coefficientClosedPoint K α β Q hB).comap
        (algebraMap (MvPolynomial (α ⊕ β) K)
          (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β))) := by
    infer_instance
  have hQ : (coefficientClosedPoint K α β Q hB).comap
      (algebraMap (MvPolynomial (α ⊕ β) K)
        (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)) = Q :=
    coefficientClosedPoint_comap K α β Q hB
  have transport (J : Ideal (MvPolynomial (α ⊕ β) K)) [J.IsPrime]
      (he : J = Q) :
      IsLocalization.AtPrime (CoefficientClosedLocal K α β Q hB) J →
        IsLocalization.AtPrime (CoefficientClosedLocal K α β Q hB) Q := by
    subst J
    exact id
  exact transport _ hQ h

def originalLocalCoefficientLocalEquiv :
    Localization.AtPrime Q ≃+* CoefficientClosedLocal K α β Q hB := by
  letI := closedLocal_isLocalizationAtOriginal K α β Q hB
  exact (IsLocalization.algEquiv Q.primeCompl
    (Localization.AtPrime Q) (CoefficientClosedLocal K α β Q hB)).toRingEquiv

def closedPolynomialIdeal : Ideal (MvPolynomial α (SplitCoefficientField K β)) :=
  (coefficientClosedPoint K α β Q hB).map
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom

instance closedPolynomialIdeal_isMaximal :
    (closedPolynomialIdeal K α β Q hB).IsMaximal := by
  exact (inferInstance : (coefficientClosedPoint K α β Q hB).IsMaximal).map_bijective
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).bijective

def polynomialPrimeClosedPointEquiv :
    Localization.AtPrime Q ≃+*
      Localization.AtPrime (closedPolynomialIdeal K α β Q hB) :=
  (originalLocalCoefficientLocalEquiv K α β Q hB).trans
    (PiExponentSiegel.W23.atPrimeEquivOfRingEquiv
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
      (coefficientClosedPoint K α β Q hB))

def polynomialPrimeClosedPointResidueEquiv :
    Q.ResidueField ≃+* (closedPolynomialIdeal K α β Q hB).ResidueField :=
  IsLocalRing.ResidueField.mapEquiv (polynomialPrimeClosedPointEquiv K α β Q hB)

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source014_011

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateSliceLength
section Source014_012


namespace OAI

noncomputable section

namespace PiExponent.CoordinateSliceLength

open PiExponentJets.PolynomialLocalResidueResolution

abbrev localizedLength {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (I : Ideal R) : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))

theorem localizedLength_congr {R : Type*} [CommRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime] (h : P = Q) (I : Ideal R) :
    localizedLength P I = localizedLength Q I := by
  subst Q
  rfl

variable (K α β : Type*) [Field K]
variable (Q : Ideal (MvPolynomial (α ⊕ β) K)) [Q.IsPrime]
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))

def rationalizePolynomial :
    MvPolynomial (α ⊕ β) K →+* MvPolynomial α (SplitCoefficientField K β) :=
  (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom.comp
    (algebraMap (MvPolynomial (α ⊕ β) K)
      (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β))

@[simp] theorem rationalizePolynomial_X_inl (i : α) :
    rationalizePolynomial K α β (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i :=
  PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_X_inl K α β i

@[simp] theorem rationalizePolynomial_X_inr (i : β) :
    rationalizePolynomial K α β (MvPolynomial.X (Sum.inr i)) =
      MvPolynomial.C (algebraMap (MvPolynomial β K) (SplitCoefficientField K β)
        (MvPolynomial.X i)) :=
  PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv_X_inr K α β i

theorem closedPolynomialIdeal_eq_ker :
    closedPolynomialIdeal K α β Q hB =
      RingHom.ker (closedPointEvaluationRingHom K α β Q hB) := by
  unfold closedPolynomialIdeal coefficientClosedPoint
  change ((RingHom.ker (closedPointEvaluationRingHom K α β Q hB)).comap
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom).map
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom = _
  exact Ideal.map_comap_of_surjective _
    (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).surjective _

theorem map_prime_eq_closedPolynomialIdeal :
    Q.map (rationalizePolynomial K α β) = closedPolynomialIdeal K α β Q hB := by
  have h := extended_kernel_eq
    (PiExponentSiegelAux.W09.coefficientDenominators K α β)
    (algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q))
    ((closedPointEvaluationRingHom K α β Q hB).comp
      (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).toRingHom)
    (closedPointEvaluation_original K α β Q hB)
  rw [Ideal.ker_algebraMap_residueField] at h
  unfold closedPolynomialIdeal coefficientClosedPoint
  rw [← h, Ideal.map_map]
  rfl

theorem closedPolynomialIdeal_comap :
    (closedPolynomialIdeal K α β Q hB).comap (rationalizePolynomial K α β) = Q := by
  rw [closedPolynomialIdeal_eq_ker]
  change RingHom.ker ((closedPointEvaluationRingHom K α β Q hB).comp
    (rationalizePolynomial K α β)) = Q
  rw [show (closedPointEvaluationRingHom K α β Q hB).comp
      (rationalizePolynomial K α β) =
      algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q) from
    closedPointEvaluation_original K α β Q hB]
  exact Ideal.ker_algebraMap_residueField Q

theorem closedPolynomialIdeal_mem_minimalPrimes
    (I : Ideal (MvPolynomial (α ⊕ β) K)) (hQ : Q ∈ I.minimalPrimes) :
    closedPolynomialIdeal K α β Q hB ∈
      (I.map (rationalizePolynomial K α β)).minimalPrimes := by
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [← map_prime_eq_closedPolynomialIdeal]
    exact Ideal.map_mono hQ.1.2
  · intro J hJ hJP
    let : J.IsPrime := hJ.1
    have hcont : Q ≤ J.comap (rationalizePolynomial K α β) := by
      apply hQ.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.mp hJ.2⟩
      rw [← closedPolynomialIdeal_comap K α β Q hB]
      exact Ideal.comap_mono hJP
    rw [← map_prime_eq_closedPolynomialIdeal]
    exact Ideal.map_le_iff_le_comap.mpr hcont

theorem polynomialPrimeClosedPointEquiv_algebraMap
    (p : MvPolynomial (α ⊕ β) K) :
    polynomialPrimeClosedPointEquiv K α β Q hB
      (algebraMap _ (Localization.AtPrime Q) p) =
    algebraMap (MvPolynomial α (SplitCoefficientField K β)) (Localization.AtPrime (closedPolynomialIdeal K α β Q hB))
      (rationalizePolynomial K α β p) := by
  let := closedLocal_isLocalizationAtOriginal K α β Q hB
  change PiExponentSiegel.W23.atPrimeEquivOfRingEquiv _ _
    ((IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
      (CoefficientClosedLocal K α β Q hB))
      (algebraMap _ (Localization.AtPrime Q) p)) = _
  rw [AlgEquiv.commutes]
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (α ⊕ β) K)
    (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β)
    (CoefficientClosedLocal K α β Q hB)]
  exact PiExponentSiegel.W23.atPrimeEquivOfRingEquiv_algebraMap _ _ _

theorem polynomialPrimeClosedPointEquiv_map_ideal (I : Ideal (MvPolynomial (α ⊕ β) K)) :
    (I.map (algebraMap _ (Localization.AtPrime Q))).map
      (polynomialPrimeClosedPointEquiv K α β Q hB).toRingHom =
    (I.map (rationalizePolynomial K α β)).map
      (algebraMap (MvPolynomial α (SplitCoefficientField K β)) (Localization.AtPrime (closedPolynomialIdeal K α β Q hB))) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  exact polynomialPrimeClosedPointEquiv_algebraMap K α β Q hB p

include hB in

theorem length_eq_rationalized (I : Ideal (MvPolynomial (α ⊕ β) K)) :
    localizedLength Q I =
      localizedLength (closedPolynomialIdeal K α β Q hB)
        (I.map (rationalizePolynomial K α β)) :=
  LocalLengthTransport.localLength_eq_of_localizedIdeal_map Q
    (closedPolynomialIdeal K α β Q hB) (polynomialPrimeClosedPointEquiv K α β Q hB)
    I (I.map (rationalizePolynomial K α β))
    (polynomialPrimeClosedPointEquiv_map_ideal K α β Q hB I)

theorem splitCoefficientResidue_isScalarTower :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    IsScalarTower K (SplitCoefficientField K β) (SplitResidue K α β Q) := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change algebraMap K (SplitResidue K α β Q) a =
    ((rationalResidueEquiv (splitLocalBeta K α β Q) hB.1
      (algebraMap K (SplitCoefficientField K β) a)) : SplitResidue K α β Q)
  rw [AlgEquiv.commutes]
  rfl

theorem splitResidue_finite [Finite α] [Finite β] :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    Module.Finite (SplitCoefficientField K β) (SplitResidue K α β Q) := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  let := splitCoefficientResidue_isScalarTower K α β Q hB
  let : Algebra.EssFiniteType K (SplitResidue K α β Q) :=
    Algebra.EssFiniteType.comp K (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q)
  let := Algebra.EssFiniteType.of_comp K (SplitCoefficientField K β)
    (SplitResidue K α β Q)
  let := splitResidue_algebraic K α β Q hB
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

def slicePoint (i : α) : SplitResidue K α β Q :=
  algebraMap (MvPolynomial (α ⊕ β) K) (SplitResidue K α β Q)
    (MvPolynomial.X (Sum.inl i))

def residueSlice :
    MvPolynomial (α ⊕ β) K →+* MvPolynomial α (SplitResidue K α β Q) :=
  (MvPolynomial.aeval (fun i : α ⊕ β => match i with
    | Sum.inl i => MvPolynomial.X i
    | Sum.inr j => MvPolynomial.C (splitResidueBeta K α β Q j))).toRingHom

theorem map_rationalize_eq_residueSlice :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    (MvPolynomial.map (algebraMap (SplitCoefficientField K β) (SplitResidue K α β Q))).comp
      (rationalizePolynomial K α β) = residueSlice K α β Q := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  let := splitCoefficientResidue_isScalarTower K α β Q hB
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map _ (rationalizePolynomial K α β (MvPolynomial.C a)) = _
    have hr : rationalizePolynomial K α β (MvPolynomial.C a) =
        MvPolynomial.C (algebraMap K (SplitCoefficientField K β) a) := by
      change PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β
        (algebraMap K (PiExponentSiegelAux.W09.PolynomialCoefficientLocalization K α β) a) = _
      exact (PiExponentSiegelAux.W09.polynomialCoefficientLocalizationEquiv K α β).commutes a
    rw [hr, MvPolynomial.map_C]
    change MvPolynomial.C _ = MvPolynomial.aeval _ (MvPolynomial.C a)
    rw [MvPolynomial.aeval_C]
    exact congrArg MvPolynomial.C
      (IsScalarTower.algebraMap_apply K (SplitCoefficientField K β) (SplitResidue K α β Q) a).symm
  · intro i
    cases i with
    | inl i => simp -congrConsts [residueSlice]
    | inr i =>
      have hc := closedPointEvaluation_coefficient K α β Q hB (MvPolynomial.X i)
      simp -congrConsts only [closedPointEvaluation, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at hc
      simpa -congrConsts [residueSlice] using congrArg (MvPolynomial.C (σ := α)) hc

theorem closedPolynomialIdeal_eq_contractedPoint :
    letI := splitCoefficientResidueAlgebra K α β Q hB
    closedPolynomialIdeal K α β Q hB =
      SeparablePointLength.contractedPoint (K := SplitCoefficientField K β)
        (slicePoint K α β Q) := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  rw [closedPolynomialIdeal_eq_ker, SeparablePointLength.contractedPoint_eq_ker]
  rfl

include hB in

theorem length_eq_residueSlice [Finite α] [Finite β] [CharZero K]
    (I : Ideal (MvPolynomial (α ⊕ β) K)) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap _ (Localization.AtPrime Q))) =
    Module.length (Localization.AtPrime (WeightedBezout.pointIdeal (slicePoint K α β Q)))
      (Localization.AtPrime (WeightedBezout.pointIdeal (slicePoint K α β Q)) ⧸
        (I.map (residueSlice K α β Q)).map (algebraMap _
          (Localization.AtPrime (WeightedBezout.pointIdeal (slicePoint K α β Q))))) := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  let := splitResidue_finite K α β Q hB
  have hc := closedPolynomialIdeal_eq_contractedPoint K α β Q hB
  have h := length_eq_rationalized K α β Q hB I
  have hcongr := localizedLength_congr
    (closedPolynomialIdeal K α β Q hB)
    (SeparablePointLength.contractedPoint (K := SplitCoefficientField K β) (slicePoint K α β Q))
    hc (I.map (rationalizePolynomial K α β))
  have he := SeparablePointLength.pointLocal_quotient_length
    (K := SplitCoefficientField K β) (slicePoint K α β Q)
    (I.map (rationalizePolynomial K α β))
  have hi : (I.map (rationalizePolynomial K α β)).map
      (MvPolynomial.map (algebraMap (SplitCoefficientField K β) (SplitResidue K α β Q))) =
      I.map (residueSlice K α β Q) := by
    rw [Ideal.map_map, map_rationalize_eq_residueSlice K α β Q hB]
  rw [hi] at he
  exact h.trans (hcongr.trans he.symm)

include hB in

theorem slicePoint_mem_minimalPrimes [Finite α] [Finite β]
    (I : Ideal (MvPolynomial (α ⊕ β) K)) (hQ : Q ∈ I.minimalPrimes) :
    WeightedBezout.pointIdeal (slicePoint K α β Q) ∈
      (I.map (residueSlice K α β Q)).minimalPrimes := by
  let := splitCoefficientResidueAlgebra K α β Q hB
  let := splitResidue_finite K α β Q hB
  have h := closedPolynomialIdeal_mem_minimalPrimes K α β Q hB I hQ
  rw [closedPolynomialIdeal_eq_contractedPoint K α β Q hB] at h
  have he := SeparablePointLength.point_mem_minimalPrimes_map
    (K := SplitCoefficientField K β) (slicePoint K α β Q)
    (I.map (rationalizePolynomial K α β)) h
  rw [Ideal.map_map, map_rationalize_eq_residueSlice K α β Q hB] at he
  exact he

end PiExponent.CoordinateSliceLength

end

end OAI

end Source014_012

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateTranscendenceBasis
section Source015_000


namespace OAI

noncomputable section
namespace PiExponent
open MvPolynomial
open NormalBasisRigidity

section Linear
variable {K ι : Type*} [Field K] [Fintype ι]

theorem normalBasis_complement_surjective (T : Submodule K (ι → K))
    (A : Finset ι)
    (hA : IsNormalBasis (K := K) (fun i => T.mkQ (Pi.basisFun K ι i)) A) :
    Function.Surjective (fun t : T => fun i : {i // i ∉ A} => t.val i.val) := by
  classical
  have hli : LinearIndependent K (fun i : A => T.mkQ (Pi.basisFun K ι i)) := hA.1
  let b : Module.Basis A K ((ι → K) ⧸ T) := Module.Basis.mk hli (by
    have hr : Set.range (fun i : A => T.mkQ (Pi.basisFun K ι i)) =
        (fun i => T.mkQ (Pi.basisFun K ι i)) '' (A : Set ι) := by ext; simp -congrConsts
    change ⊤ ≤ Submodule.span K (Set.range (fun i : A => T.mkQ (Pi.basisFun K ι i)))
    rw [hr, hA.2])
  intro g
  let u : ι → K := fun i => if hi : i ∈ A then 0 else g ⟨i, hi⟩
  let w : ι → K := ∑ i : A, b.repr (T.mkQ u) i • Pi.basisFun K ι i.val
  have hw : T.mkQ w = T.mkQ u := by
    change T.mkQ (∑ i : A, _) = _
    simp -congrConsts only [map_sum, map_smul]
    simpa -congrConsts only [b, Module.Basis.mk_apply] using b.sum_repr (T.mkQ u)
  have ht : u - w ∈ T := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change T.mkQ (u - w) = 0
    rw [map_sub, hw, sub_self]
  refine ⟨⟨u - w, ht⟩, ?_⟩
  funext i
  have hw0 : w i.val = 0 := by
    dsimp [w]
    simp -congrConsts only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro a _
    have hn : a.val ≠ i.val := fun he => i.property (he ▸ a.property)
    simp -congrConsts [Pi.basisFun_apply, Ne.symm hn]
  change u i.val - w i.val = g i
  simp -congrConsts [u, i.property, hw0]

theorem normalBasis_complement_injective (T : Submodule K (ι → K))
    (A : Finset ι)
    (hA : IsNormalBasis (K := K) (fun i => T.mkQ (Pi.basisFun K ι i)) A) :
    Function.Injective (fun t : T => fun i : {i // i ∉ A} => t.val i.val) := by
  classical
  suffices hz : ∀ t : T, (∀ i, i ∉ A → t.val i = 0) → t = 0 by
    intro t u h
    have hd : t - u = 0 := hz (t - u) (by
      intro i hi
      exact sub_eq_zero.mpr (congrFun h ⟨i,hi⟩))
    exact sub_eq_zero.mp hd
  intro t ht
  have he : (∑ a : A, t.val a.val • Pi.basisFun K ι a.val) = t.val := by
    ext i
    simp -congrConsts only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply]
    by_cases hi : i ∈ A
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : A)]
      · simp -congrConsts
      · intro a _ hn
        have hn' : a.val ≠ i := fun h => hn (Subtype.ext h)
        simp -congrConsts [Ne.symm hn']
      · simp -congrConsts
    · simp -congrConsts [ht i hi, show ∀ a : A, a.val ≠ i from fun a h => hi (h ▸ a.property)]
  have hs : (∑ a : A, t.val a.val • T.mkQ (Pi.basisFun K ι a.val)) = 0 := by
    calc
      _ = T.mkQ (∑ a : A, t.val a.val • Pi.basisFun K ι a.val) := by simp -congrConsts only [map_sum, map_smul]
      _ = 0 := by rw [he]; exact (Submodule.Quotient.mk_eq_zero T).mpr t.property
  have hall := (Fintype.linearIndependent_iff.mp hA.1) _ hs
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ A
  · exact hall ⟨i,hi⟩
  · exact ht i hi

end Linear

section PolynomialChain
variable {C E ι κ : Type*} [Field C] [Field E] [Algebra C E] [Fintype ι] [Fintype κ]

theorem polynomialGradient_mul (φ : MvPolynomial ι C →ₐ[C] E) (t : ι → E)
    (p q : MvPolynomial ι C) :
    (∑ i, φ (pderiv i (p*q)) * t i) =
      φ p * (∑ i, φ (pderiv i q) * t i) +
      φ q * (∑ i, φ (pderiv i p) * t i) := by
  simp -congrConsts only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  simp -congrConsts only [Finset.mul_sum]
  conv_lhs => rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem polynomialGradient_rename (φ : MvPolynomial ι C →ₐ[C] E) (t : ι → E)
    (f : κ → ι) (p : MvPolynomial κ C) :
    (∑ i, φ (pderiv i (rename f p)) * t i) =
      ∑ j, φ (rename f (pderiv j p)) * t (f j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp -congrConsts
  | add p q hp hq => simp -congrConsts [hp,hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, polynomialGradient_mul, hp]
    have hgrad : (∑ i, φ (pderiv i (rename f (X j))) * t i) = t (f j) := by
      simp -congrConsts [Pi.single_apply]
    rw [hgrad]
    let ψ : MvPolynomial κ C →ₐ[C] E := φ.comp (rename f)
    have hR := polynomialGradient_mul ψ (t ∘ f) p (X j)
    change _ = ∑ i, ψ (pderiv i (p * X j)) * (t ∘ f) i
    rw [hR]
    simp -congrConsts [ψ, Pi.single_apply]

end PolynomialChain

section KernelCriterion
variable {C E ι : Type*} [Field C] [CharZero C] [Field E] [Algebra C E] [Fintype ι]

omit [CharZero C] in
theorem pderiv_totalDegree_lt_of_pos (p : MvPolynomial ι C) (hp : 0 < p.totalDegree)
    (i : ι) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  apply lt_of_le_of_lt (show (pderiv i p).totalDegree ≤ p.totalDegree - 1 from ?_)
    (Nat.sub_lt hp (by omega))
  apply Finset.sup_le
  intro m hm
  have hcoeff : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    have hh := (mem_support_iff.mp hm)
    rw [coeff_pderiv] at hh
    exact (mul_ne_zero_iff.mp hh).1
  have hb := le_totalDegree (mem_support_iff.mpr hcoeff)
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
      m.sum (fun _ e => e) + 1 := by
    simp -congrConsts [Finsupp.sum_fintype, Finset.sum_add_distrib]
  rw [hsum] at hb
  omega

theorem eq_C_of_pderiv_eq_zero (p : MvPolynomial ι C)
    (hp : ∀ i, pderiv i p = 0) : p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m; simp -congrConsts
  · rw [coeff_C, if_neg (Ne.symm hm)]
    have hex : ∃ i, m i ≠ 0 := by
      by_contra! h
      apply hm
      ext i
      exact h i
    obtain ⟨i, hi'⟩ := hex
    have hc := congrArg (fun p : MvPolynomial ι C => p.coeff (m - Finsupp.single i 1)) (hp i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi'] at hc
    have hpos : 0 < ((m - Finsupp.single i 1 : ι →₀ ℕ) i) + 1 := by omega
    have hn : ((((m - Finsupp.single i 1 : ι →₀ ℕ) i) : C) + 1) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hpos)
    rw [MvPolynomial.coeff_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_right hn

theorem algebraicIndependent_of_pderiv_kernel (x : ι → E)
    (hker : ∀ p : MvPolynomial ι C, aeval x p = 0 →
      ∀ i, aeval x (pderiv i p) = 0) : AlgebraicIndependent C x := by
  apply algebraicIndependent_iff.mpr
  intro p
  induction hp : p.totalDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro hz
    by_cases hn : n = 0
    · have he := totalDegree_eq_zero_iff_eq_C.mp (hp.trans hn)
      rw [he, aeval_C] at hz
      have hconstant : p.coeff 0 = 0 := (algebraMap C E).injective (by simpa -congrConsts using hz)
      rw [he, hconstant, map_zero]
    · have hpartials : ∀ i, pderiv i p = 0 := by
        intro i
        exact ih _ (hp ▸ pderiv_totalDegree_lt_of_pos p (by omega) i)
          _ rfl (hker p hz i)
      have he := eq_C_of_pderiv_eq_zero p hpartials
      rw [he, aeval_C] at hz
      have hconstant : p.coeff 0 = 0 := (algebraMap C E).injective (by simpa -congrConsts using hz)
      rw [he, hconstant, map_zero]


theorem normalBasis_complement_algebraicIndependent
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hker : ∀ p, φ p = 0 → p ∈ Q)
    (A : Finset ι)
    (hA : IsNormalBasis (K := E)
      (fun i => (polynomialTangent φ Q).mkQ (Pi.basisFun E ι i)) A) :
    AlgebraicIndependent C (fun i : {i // i ∉ A} => φ (X i.val)) := by
  classical
  let x : {i // i ∉ A} → E := fun i => φ (X i.val)
  have hφ (p : MvPolynomial {i // i ∉ A} C) : φ (rename Subtype.val p) = aeval x p := by
    have he : φ.comp (rename Subtype.val) = aeval x := by ext i; simp -congrConsts [x]
    exact AlgHom.congr_fun he p
  apply algebraicIndependent_of_pderiv_kernel
  intro p hp j
  obtain ⟨t,ht⟩ := normalBasis_complement_surjective (polynomialTangent φ Q) A hA
    (Pi.single j 1)
  have hmem : rename Subtype.val p ∈ Q := hker _ ((hφ p).trans hp)
  have heq : (∑ i, φ (pderiv i (rename Subtype.val p)) * t.val i) = 0 := by
    exact congrFun t.property ⟨rename Subtype.val p,hmem⟩
  rw [polynomialGradient_rename] at heq
  have hv : ∀ i : {i // i ∉ A}, t.val i.val = (Pi.single j (1 : E) : {i // i ∉ A} → E) i := by
    intro i
    exact congrFun ht i
  simpa -congrConsts [hv, hφ, Pi.single_apply, x] using heq

end KernelCriterion

section Algebraicity
open KaehlerDifferential
variable {C E ι : Type*} [Field C] [CharZero C] [Field E] [Algebra C E] [Fintype ι]

omit [CharZero C] [Fintype ι] in
theorem derivation_eq_zero_of_field_generators
    (x : ι → E) (hgen : IntermediateField.adjoin C (Set.range x) = ⊤)
    (d : Derivation C E E) (hd : ∀ i, d (x i) = 0) : d = 0 := by
  have hp : ∀ a ∈ Algebra.adjoin C (Set.range x), d a = 0 := by
    exact Derivation.eqOn_adjoin (D1 := d) (D2 := 0) (by rintro _ ⟨i,rfl⟩; exact hd i)
  apply Derivation.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin C (Set.range x) := by rw [hgen]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  change d (a / b) = 0
  rw [d.leibniz_div, hp a ha, hp b hb, smul_zero, smul_zero, sub_self, smul_zero]

theorem normalBasis_complement_isAlgebraic
    [Algebra.EssFiniteType C E]
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hQ : ∀ p ∈ Q, φ p = 0)
    (hgen : IntermediateField.adjoin C (Set.range (fun i => φ (X i))) = ⊤)
    (A : Finset ι)
    (hA : IsNormalBasis (K := E)
      (fun i => (polynomialTangent (φ) Q).mkQ
        (Pi.basisFun (E) ι i)) A) :
    Algebra.IsAlgebraic
      (IntermediateField.adjoin C
        (Set.range (fun i : {i // i ∉ A} => φ (X i.val))))
      (E) := by
  classical
  let K := IntermediateField.adjoin C
    (Set.range (fun i : {i // i ∉ A} => φ (X i.val)))
  have hdzero (d : Derivation K E E) : d = 0 := by
    let dC := d.restrictScalars C
    let t : polynomialTangent (φ) Q :=
      ⟨(fun i => dC (φ (X i))),
        derivation_mem_polynomialTangent _ _ hQ dC⟩
    have ht : t = 0 := normalBasis_complement_injective _ A hA (by
      funext i
      change d (φ (X i.val)) = 0
      let k : K := ⟨φ (X i.val),
        IntermediateField.subset_adjoin C _ (Set.mem_range_self i)⟩
      exact d.map_algebraMap k)
    have hc : ∀ i, dC (φ (X i)) = 0 := by
      intro i
      exact congrFun (congrArg Subtype.val ht) i
    have hh := derivation_eq_zero_of_field_generators (fun i => φ (X i)) hgen dC hc
    ext z
    exact DFunLike.congr_fun hh z
  let : Algebra.EssFiniteType K E := Algebra.EssFiniteType.of_comp C K E
  constructor
  intro z
  have hz : D K E z = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff E _).mp
    intro l
    let d : Derivation K E E := l.compDer (D K E)
    exact DFunLike.congr_fun (hdzero d) z
  exact isAlgebraic_of_logarithmic_differential (C := K) (0 : E) z (by rw [map_zero, hz, smul_zero])

end Algebraicity

section TranscendenceBasis
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C E ι : Type*} [Field C] [CharZero C] [Field E] [Algebra C E] [Fintype ι]

theorem normalBasis_complement_isTranscendenceBasis
    [Algebra.EssFiniteType C E]
    (φ : MvPolynomial ι C →ₐ[C] E) (Q : Ideal (MvPolynomial ι C))
    (hQ : ∀ p, φ p = 0 ↔ p ∈ Q)
    (hgen : IntermediateField.adjoin C (Set.range (fun i => φ (X i))) = ⊤)
    (A : Finset ι)
    (hA : IsNormalBasis (K := E)
      (fun i => (polynomialTangent φ Q).mkQ (Pi.basisFun E ι i)) A) :
    IsTranscendenceBasis C (fun i : {i // i ∉ A} => φ (X i.val)) := by
  have hind := normalBasis_complement_algebraicIndependent φ Q
    (fun p => (hQ p).mp) A hA
  apply hind.isTranscendenceBasis_iff_isAlgebraic.mpr
  let K := IntermediateField.adjoin C
    (Set.range (fun i : {i // i ∉ A} => φ (X i.val)))
  let : Algebra.IsAlgebraic K E := normalBasis_complement_isAlgebraic φ Q
    (fun p => (hQ p).mpr) hgen A hA
  exact Algebra.IsAlgebraic.trans _ K E

end TranscendenceBasis

variable {C ι : Type*} [Field C] [Fintype ι]

omit [Fintype ι] in

theorem polynomialResidueMap_field_generation
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] :
    IntermediateField.adjoin C (Set.range (fun i => polynomialResidueMap Q (X i))) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective (MvPolynomial ι C ⧸ Q) z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : aeval (fun i => polynomialResidueMap Q (X i)) = polynomialResidueMap Q := by
    ext i
    simp -congrConsts
  apply (IntermediateField.mem_adjoin_range_iff C _ z).mpr
  refine ⟨a,b,?_⟩
  rw [he]
  exact hz.symm

theorem primeNormalBasis_complement_isTranscendenceBasis
    [CharZero C] (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] (A : Finset ι)
    (hA : IsNormalBasis (K := PolynomialResidueField Q)
      (fun i => (polynomialTangent (polynomialResidueMap Q) Q).mkQ
        (Pi.basisFun (PolynomialResidueField Q) ι i)) A) :
    IsTranscendenceBasis C
      (fun i : {i // i ∉ A} => polynomialResidueMap Q (X i.val)) :=
  normalBasis_complement_isTranscendenceBasis (polynomialResidueMap Q) Q
    (polynomialResidueMap_eq_zero_iff Q) (polynomialResidueMap_field_generation Q) A hA


omit [Fintype ι] in

theorem idealResidueMap_field_generation
    (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] :
    IntermediateField.adjoin C
      (Set.range (fun i => algebraMap (MvPolynomial ι C) Q.ResidueField (X i))) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective (MvPolynomial ι C ⧸ Q) z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : aeval (fun i => algebraMap (MvPolynomial ι C) Q.ResidueField (X i)) =
      IsScalarTower.toAlgHom C (MvPolynomial ι C) Q.ResidueField := by
    ext i
    simp -congrConsts
  apply (IntermediateField.mem_adjoin_range_iff C _ z).mpr
  refine ⟨a,b,?_⟩
  rw [he]
  simpa -congrConsts only [IsScalarTower.coe_toAlgHom', Ideal.algebraMap_quotient_residueField_mk] using hz.symm

theorem idealResidueNormalBasis_complement_isTranscendenceBasis
    [CharZero C] (Q : Ideal (MvPolynomial ι C)) [Q.IsPrime] (A : Finset ι)
    (hA : IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent
        (IsScalarTower.toAlgHom C (MvPolynomial ι C) Q.ResidueField) Q).mkQ
          (Pi.basisFun Q.ResidueField ι i)) A) :
    IsTranscendenceBasis C
      (fun i : {i // i ∉ A} => algebraMap (MvPolynomial ι C) Q.ResidueField (X i.val)) := by
  let : Algebra.EssFiniteType C Q.ResidueField :=
    .comp C (MvPolynomial ι C) Q.ResidueField
  exact normalBasis_complement_isTranscendenceBasis
    (IsScalarTower.toAlgHom C (MvPolynomial ι C) Q.ResidueField) Q
    (fun _ => Ideal.algebraMap_residueField_eq_zero)
    (idealResidueMap_field_generation Q) A hA

end PiExponent

end

end OAI

end Source015_000

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PointLengthEquiv
section Source015_001


namespace OAI

namespace PiExponent.PointLengthEquiv

open PiExponent.WeightedBezout

variable {E F ι : Type*} [Field E] [Field F]

theorem evaluation_map (e : E ≃+* F) (b : ι → E) (p : MvPolynomial ι E) :
    MvPolynomial.aeval (fun i => e (b i)) (MvPolynomial.map e.toRingHom p) =
      e (MvPolynomial.aeval b p) := by
  simpa -congrConsts [MvPolynomial.aeval_def] using
    ((MvPolynomial.eval_map e.toRingHom (fun i => e (b i)) p).trans
      (MvPolynomial.eval₂_comp e.toRingHom b p).symm)

theorem pointIdeal_comap (e : E ≃+* F) (b : ι → E) :
    pointIdeal b = (pointIdeal (fun i => e (b i))).comap
      (MvPolynomial.mapEquiv ι e).toRingHom := by
  ext p
  change MvPolynomial.aeval b p = 0 ↔
    MvPolynomial.aeval (fun i => e (b i)) (MvPolynomial.map e.toRingHom p) = 0
  rw [evaluation_map]
  exact e.map_eq_zero_iff.symm

theorem pointIdeal_map (e : E ≃+* F) (b : ι → E) :
    (pointIdeal b).map (MvPolynomial.mapEquiv ι e).toRingHom =
      pointIdeal (fun i => e (b i)) := by
  rw [pointIdeal_comap e b]
  exact Ideal.map_comap_of_surjective (MvPolynomial.mapEquiv ι e).toRingHom
    (MvPolynomial.mapEquiv ι e).surjective _

theorem pointLocal_quotient_length (e : E ≃+* F) (b : ι → E)
    (I : Ideal (MvPolynomial ι E)) :
    Module.length (Localization.AtPrime (pointIdeal b))
      (Localization.AtPrime (pointIdeal b) ⧸
        I.map (algebraMap _ (Localization.AtPrime (pointIdeal b)))) =
    Module.length (Localization.AtPrime (pointIdeal (fun i => e (b i))))
      (Localization.AtPrime (pointIdeal (fun i => e (b i))) ⧸
        (I.map (MvPolynomial.map e.toRingHom)).map
          (algebraMap _ (Localization.AtPrime (pointIdeal (fun i => e (b i)))))) := by
  exact PiExponentJets.W22.localized_quotient_length_eq_of_ringEquiv
    (MvPolynomial.mapEquiv ι e) (pointIdeal b) (pointIdeal (fun i => e (b i)))
    (pointIdeal_comap e b) I

theorem point_mem_minimalPrimes_map (e : E ≃+* F) (b : ι → E)
    (I : Ideal (MvPolynomial ι E)) (hI : pointIdeal b ∈ I.minimalPrimes) :
    pointIdeal (fun i => e (b i)) ∈ (I.map (MvPolynomial.map e.toRingHom)).minimalPrimes := by
  let φ := MvPolynomial.mapEquiv ι e
  change pointIdeal (fun i => e (b i)) ∈ (I.map φ.toRingHom).minimalPrimes
  have hker : RingHom.ker φ.toRingHom = ⊥ := by
    ext p
    change φ p = 0 ↔ p = 0
    exact φ.map_eq_zero_iff
  rw [Ideal.minimalPrimes_map_of_surjective (f := φ.toRingHom) φ.surjective, hker, sup_bot_eq]
  exact ⟨pointIdeal b, hI, pointIdeal_map e b⟩

end PiExponent.PointLengthEquiv

end OAI

end Source015_001

-- Source: OAI.NumberTheory.PiExponent.Approximation.CoordinateSliceComparison
section Source015_002


namespace OAI

noncomputable section
namespace PiExponent.CoordinateSliceComparison

open PiExponentJets.PolynomialLocalResidueResolution
open CoordinateFiniteSlice

variable {K ι : Type*} [Field K] [Fintype ι]

abbrev primeLength {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime] (I : Ideal R) : ℕ∞ :=
  Module.length (Localization.AtPrime Q)
    (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q)))

omit [Fintype ι] in
theorem splitBasis (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hB : IsTranscendenceBasis K (fun i : {i // i ∉ A} => residueCoordinates Q i.val)) :
    IsTranscendenceBasis K
      (splitResidueBeta K (Fin A.card) {i // i ∉ A} (splitPrime Q A)) :=
  complementary_transcendenceBasis Q A hB

omit [Fintype ι] in
theorem map_residueSlice_eq_enumeratedSliceMap
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) :
    (MvPolynomial.map (residueEquiv Q A).symm.toRingHom).comp
      ((CoordinateSliceLength.residueSlice K (Fin A.card) {i // i ∉ A} (splitPrime Q A)).comp
        (coordinateRenaming (K := K) A).toRingHom) =
      (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp -congrConsts [CoordinateSliceLength.residueSlice, coordinateRenaming,
      WeightedSliceDegree.enumeratedSliceMap, WeightedSliceDegree.sliceMap,
      MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  · intro i
    obtain ⟨j, rfl⟩ := (coordinateEquiv A).surjective i
    cases j with
    | inl j =>
      simp -congrConsts [RingHom.comp_apply, CoordinateSliceLength.residueSlice]
    | inr j =>
      change MvPolynomial.map (residueEquiv Q A).symm.toRingHom
        (CoordinateSliceLength.residueSlice K (Fin A.card) {i // i ∉ A} (splitPrime Q A)
          (coordinateRenaming (K := K) A (MvPolynomial.X j.val))) =
        WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q) (MvPolynomial.X j.val)
      rw [coordinateRenaming_X_inr]
      rw [show CoordinateSliceLength.residueSlice K (Fin A.card) {i // i ∉ A} (splitPrime Q A)
          (MvPolynomial.X (Sum.inr j)) =
          MvPolynomial.C (splitResidueBeta K (Fin A.card) {i // i ∉ A} (splitPrime Q A) j) by
        simp -congrConsts [CoordinateSliceLength.residueSlice]]
      rw [MvPolynomial.map_C, enumeratedSliceMap_X_inr]
      exact congrArg MvPolynomial.C (residueEquiv_symm_coordinate_inr Q A j)

omit [Fintype ι] in
theorem map_splitPoint_eq (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) :
    (fun i => (residueEquiv Q A).symm.toRingEquiv
      (CoordinateSliceLength.slicePoint K (Fin A.card) {i // i ∉ A} (splitPrime Q A) i)) =
      slicePoint Q A := by
  funext i
  exact residueEquiv_symm_coordinate_inl Q A i

omit [Fintype ι] in
theorem map_slice_ideal (Q I : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι) :
    ((I.map (coordinateRenaming (K := K) A).toRingHom).map
      (CoordinateSliceLength.residueSlice K (Fin A.card) {i // i ∉ A} (splitPrime Q A))).map
      (MvPolynomial.map (residueEquiv Q A).symm.toRingHom) =
    I.map (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact map_residueSlice_eq_enumeratedSliceMap Q A

theorem length_eq_enumeratedSlice [CharZero K]
    (Q I : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hB : IsTranscendenceBasis K (fun i : {i // i ∉ A} => residueCoordinates Q i.val)) :
    primeLength Q I = primeLength (WeightedBezout.pointIdeal (slicePoint Q A))
      (I.map (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom) := by
  have h₁ := PiExponentJets.W22.localized_quotient_length_eq_of_ringEquiv
    (coordinateRenaming (K := K) A).toRingEquiv Q (splitPrime Q A)
    (PiExponentSiegel.W23.atPrimeImage_comap (coordinateRenaming (K := K) A).toRingEquiv Q) I
  have h₂ := CoordinateSliceLength.length_eq_residueSlice K (Fin A.card) {i // i ∉ A}
    (splitPrime Q A) (splitBasis Q A hB) (I.map (coordinateRenaming (K := K) A).toRingHom)
  have h₃ := PointLengthEquiv.pointLocal_quotient_length (residueEquiv Q A).symm.toRingEquiv
    (CoordinateSliceLength.slicePoint K (Fin A.card) {i // i ∉ A} (splitPrime Q A))
    ((I.map (coordinateRenaming (K := K) A).toRingHom).map
      (CoordinateSliceLength.residueSlice K (Fin A.card) {i // i ∉ A} (splitPrime Q A)))
  rw [map_slice_ideal, map_splitPoint_eq] at h₃
  exact h₁.trans (h₂.trans h₃)

theorem slicePoint_mem_minimalPrimes
    (Q I : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hB : IsTranscendenceBasis K (fun i : {i // i ∉ A} => residueCoordinates Q i.val))
    (hQ : Q ∈ I.minimalPrimes) :
    WeightedBezout.pointIdeal (slicePoint Q A) ∈
      (I.map (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom).minimalPrimes := by
  have h₁ := splitPrime_mem_minimalPrimes Q I A hQ
  have h₂ := CoordinateSliceLength.slicePoint_mem_minimalPrimes K (Fin A.card) {i // i ∉ A}
    (splitPrime Q A) (splitBasis Q A hB) (I.map (coordinateRenaming (K := K) A).toRingHom) h₁
  have h₃ := PointLengthEquiv.point_mem_minimalPrimes_map (residueEquiv Q A).symm.toRingEquiv
    (CoordinateSliceLength.slicePoint K (Fin A.card) {i // i ∉ A} (splitPrime Q A))
    ((I.map (coordinateRenaming (K := K) A).toRingHom).map
      (CoordinateSliceLength.residueSlice K (Fin A.card) {i // i ∉ A} (splitPrime Q A))) h₂
  rw [map_slice_ideal, map_splitPoint_eq] at h₃
  exact h₃

theorem length_eq_enumeratedSlice_of_normalBasis [CharZero K]
    (Q I : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hA : NormalBasisRigidity.IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent
        (IsScalarTower.toAlgHom K (MvPolynomial ι K) Q.ResidueField) Q).mkQ
        (Pi.basisFun Q.ResidueField ι i)) A) :
    primeLength Q I = primeLength (WeightedBezout.pointIdeal (slicePoint Q A))
      (I.map (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom) :=
  length_eq_enumeratedSlice Q I A
    (idealResidueNormalBasis_complement_isTranscendenceBasis Q A hA)

theorem slicePoint_mem_minimalPrimes_of_normalBasis [CharZero K]
    (Q I : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hA : NormalBasisRigidity.IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent
        (IsScalarTower.toAlgHom K (MvPolynomial ι K) Q.ResidueField) Q).mkQ
        (Pi.basisFun Q.ResidueField ι i)) A)
    (hQ : Q ∈ I.minimalPrimes) :
    WeightedBezout.pointIdeal (slicePoint Q A) ∈
      (I.map (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom).minimalPrimes :=
  slicePoint_mem_minimalPrimes Q I A
    (idealResidueNormalBasis_complement_isTranscendenceBasis Q A hA) hQ

omit [Fintype ι] in
theorem map_span_sliceFamily
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    {J : Type*} (f : J → MvPolynomial ι K) :
    (Ideal.span (Set.range f)).map
      (WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q)).toRingHom =
    Ideal.span (Set.range (fun j =>
      WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q) (f j))) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

theorem length_eq_sliceFamily_of_normalBasis [CharZero K]
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hA : NormalBasisRigidity.IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent
        (IsScalarTower.toAlgHom K (MvPolynomial ι K) Q.ResidueField) Q).mkQ
        (Pi.basisFun Q.ResidueField ι i)) A)
    {J : Type*} (f : J → MvPolynomial ι K) :
    primeLength Q (Ideal.span (Set.range f)) =
      primeLength (WeightedBezout.pointIdeal (slicePoint Q A))
        (Ideal.span (Set.range (fun j =>
          WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q) (f j)))) := by
  have h := length_eq_enumeratedSlice_of_normalBasis Q (Ideal.span (Set.range f)) A hA
  rw [map_span_sliceFamily] at h
  exact h

theorem sliceFamily_mem_minimalPrimes_of_normalBasis [CharZero K]
    (Q : Ideal (MvPolynomial ι K)) [Q.IsPrime] (A : Finset ι)
    (hA : NormalBasisRigidity.IsNormalBasis (K := Q.ResidueField)
      (fun i => (polynomialTangent
        (IsScalarTower.toAlgHom K (MvPolynomial ι K) Q.ResidueField) Q).mkQ
        (Pi.basisFun Q.ResidueField ι i)) A)
    {J : Type*} (f : J → MvPolynomial ι K)
    (hQ : Q ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    WeightedBezout.pointIdeal (slicePoint Q A) ∈
      (Ideal.span (Set.range (fun j =>
        WeightedSliceDegree.enumeratedSliceMap (C := K) A (residueCoordinates Q) (f j)))).minimalPrimes := by
  have h := slicePoint_mem_minimalPrimes_of_normalBasis Q (Ideal.span (Set.range f)) A hA hQ
  rw [map_span_sliceFamily] at h
  exact h

end PiExponent.CoordinateSliceComparison

end

end OAI

end Source015_002

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.FlatLocalLength
section Source015_003


namespace OAI

noncomputable section
namespace PiExponentJets.W25

open TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsLocalRing A] [IsLocalRing B]

theorem simple_baseChange_of_map_maximalIdeal
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B)
    {M : Type*} [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    IsSimpleModule B (B ⊗[A] M) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ :=
    (isSimpleModule_iff_quot_maximal (R := A) (M := M)).mp inferInstance
  have hJmax : J = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hJ
  subst J
  have : IsSimpleModule B (B ⧸ IsLocalRing.maximalIdeal B) :=
    isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp (inferInstance : (IsLocalRing.maximalIdeal B).IsMaximal))
  let eB : (B ⊗[A] M) ≃ₗ[B] (B ⧸ IsLocalRing.maximalIdeal B) :=
    (e.baseChange A B M (A ⧸ IsLocalRing.maximalIdeal A)).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
        (IsLocalRing.maximalIdeal A)).toLinearEquiv.symm.trans
        (Submodule.quotEquivOfEq _ _ hmax))
  exact IsSimpleModule.congr eB

theorem length_baseChange_of_flat_local [Module.Flat A B]
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B)
    {M : Type*} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) :
    Module.length B (B ⊗[A] M) = Module.length A M := by
  induction hM with
  | of_subsingleton =>
    simp -congrConsts only [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N hsimple hN ih =>
    have : IsSimpleModule B (B ⊗[A] (M ⧸ N)) :=
      simple_baseChange_of_map_maximalIdeal hmax
    have hexact : Function.Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
    have hinj : Function.Injective (N.subtype.baseChange B) :=
      Module.Flat.lTensor_preserves_injective_linearMap N.subtype
        (Submodule.subtype_injective N)
    have hsurj : Function.Surjective (N.mkQ.baseChange B) :=
      LinearMap.lTensor_surjective B (Submodule.mkQ_surjective N)
    have hbaseexact : Function.Exact (N.subtype.baseChange B) (N.mkQ.baseChange B) :=
      Module.Flat.lTensor_exact B hexact
    have hA := Module.length_eq_add_of_exact N.subtype N.mkQ
      (Submodule.subtype_injective N) (Submodule.mkQ_surjective N) hexact
    have hB := Module.length_eq_add_of_exact (N.subtype.baseChange B)
      (N.mkQ.baseChange B) hinj hsurj hbaseexact
    calc
      Module.length B (B ⊗[A] M) =
          Module.length B (B ⊗[A] N) + Module.length B (B ⊗[A] (M ⧸ N)) := hB
      _ = Module.length A N + Module.length A (M ⧸ N) := by
        rw [ih, Module.length_eq_one B (B ⊗[A] (M ⧸ N)),
          Module.length_eq_one A (M ⧸ N)]
      _ = Module.length A M := hA.symm

theorem finiteLength_baseChange_of_flat_local [Module.Flat A B]
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B)
    {M : Type*} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) :
    IsFiniteLength B (B ⊗[A] M) := by
  apply Module.length_ne_top_iff.mp
  rw [length_baseChange_of_flat_local hmax hM]
  exact Module.length_ne_top_iff.mpr hM

theorem length_quotient_map_of_flat_local [Module.Flat A B]
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B)
    (I : Ideal A) (hI : IsFiniteLength A (A ⧸ I)) :
    Module.length B (B ⧸ I.map (algebraMap A B)) = Module.length A (A ⧸ I) := by
  calc
    Module.length B (B ⧸ I.map (algebraMap A B)) =
        Module.length B (B ⊗[A] (A ⧸ I)) :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.length_eq
    _ = Module.length A (A ⧸ I) := length_baseChange_of_flat_local hmax hI

end PiExponentJets.W25

end

end OAI

end Source015_003

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ConeLocalLength
section Source015_004


namespace OAI

noncomputable section

namespace PiExponentSiegel.W17.ConeLocalLength

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

section ExtendedPrime

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P]

theorem localized_maximalIdeal_map_eq (hQ : Q = P.map (algebraMap A B)) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) =
    IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
    Ideal.map_map, ← IsScalarTower.algebraMap_eq A (Localization.AtPrime P)
      (Localization.AtPrime Q),
    IsScalarTower.algebraMap_eq A B (Localization.AtPrime Q), ← Ideal.map_map, ← hQ]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)

theorem localized_flat [Module.Flat A B] :
    Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) := inferInstance

end ExtendedPrime

section PolynomialExtension

variable (A : Type*) [CommRing A] (P : Ideal A) [P.IsPrime]

abbrev polynomialPrime : Ideal (Polynomial A) := P.map Polynomial.C

omit [P.IsPrime] in
theorem polynomialPrime_comap :
    (polynomialPrime A P).comap (algebraMap A (Polynomial A)) = P := by
  ext a
  change Polynomial.C a ∈ P.map Polynomial.C ↔ a ∈ P
  rw [Ideal.mem_map_C_iff]
  constructor
  · intro h
    simpa -congrConsts using h 0
  · intro ha n
    by_cases hn : n = 0
    · subst n
      simpa -congrConsts using ha
    · simp -congrConsts [Polynomial.coeff_C, hn]

instance polynomialPrime_liesOver : (polynomialPrime A P).LiesOver P :=
  (Ideal.liesOver_iff _ _).mpr (polynomialPrime_comap A P).symm

theorem polynomialLocal_flat :
    Module.Flat (Localization.AtPrime P)
      (Localization.AtPrime (polynomialPrime A P)) := inferInstance

theorem polynomialLocal_maximalIdeal_map_eq :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P)
        (Localization.AtPrime (polynomialPrime A P))) =
    IsLocalRing.maximalIdeal (Localization.AtPrime (polynomialPrime A P)) :=
  localized_maximalIdeal_map_eq P (polynomialPrime A P) rfl

end PolynomialExtension

section LaurentExtension

variable (A : Type*) [CommRing A] (P : Ideal A) [P.IsPrime]

abbrev laurentPrime : Ideal (LaurentPolynomial A) := P.map LaurentPolynomial.C

instance laurent_polynomial_tower : IsScalarTower A (Polynomial A) (LaurentPolynomial A) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    simp -congrConsts [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
      ← LaurentPolynomial.C_eq_algebraMap])

theorem polynomialPrime_disjoint_powers_X :
    Disjoint (Submonoid.powers (Polynomial.X : Polynomial A) : Set (Polynomial A))
      (polynomialPrime A P : Set (Polynomial A)) := by
  apply Set.disjoint_left.mpr
  rintro f ⟨n, rfl⟩ hf
  have hc := (Ideal.mem_map_C_iff.mp hf) n
  exact P.one_notMem (by simpa -congrConsts using hc)

omit [P.IsPrime] in
theorem laurentPrime_eq_map_polynomialPrime :
    laurentPrime A P = (polynomialPrime A P).map
      (algebraMap (Polynomial A) (LaurentPolynomial A)) := by
  have hc : (algebraMap (Polynomial A) (LaurentPolynomial A)).comp
      (Polynomial.C : A →+* Polynomial A) = LaurentPolynomial.C := by
    apply RingHom.ext
    intro a
    exact Polynomial.toLaurent_C a
  change P.map LaurentPolynomial.C =
    (P.map Polynomial.C).map (algebraMap (Polynomial A) (LaurentPolynomial A))
  rw [Ideal.map_map, hc]

instance laurentPrime_isPrime : (laurentPrime A P).IsPrime := by
  rw [laurentPrime_eq_map_polynomialPrime]
  exact IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers (Polynomial.X : Polynomial A)) (LaurentPolynomial A)
    (polynomialPrime A P) inferInstance (polynomialPrime_disjoint_powers_X A P)

theorem laurentPrime_comap :
    (laurentPrime A P).comap (algebraMap A (LaurentPolynomial A)) = P := by
  rw [IsScalarTower.algebraMap_eq A (Polynomial A) (LaurentPolynomial A),
    ← Ideal.comap_comap, laurentPrime_eq_map_polynomialPrime,
    show Ideal.comap (algebraMap (Polynomial A) (LaurentPolynomial A))
        ((polynomialPrime A P).map (algebraMap (Polynomial A) (LaurentPolynomial A))) =
        polynomialPrime A P from
      IsLocalization.under_map_of_isPrime_disjoint
        (Submonoid.powers (Polynomial.X : Polynomial A)) (LaurentPolynomial A)
        (show (polynomialPrime A P).IsPrime from inferInstance)
        (polynomialPrime_disjoint_powers_X A P)]
  exact polynomialPrime_comap A P

instance laurentPrime_liesOver : (laurentPrime A P).LiesOver P :=
  (Ideal.liesOver_iff _ _).mpr (laurentPrime_comap A P).symm

instance laurent_flat : Module.Flat A (LaurentPolynomial A) := by
  let : Module.Flat (Polynomial A) (LaurentPolynomial A) :=
    IsLocalization.flat (LaurentPolynomial A) (Submonoid.powers (Polynomial.X : Polynomial A))
  exact Module.Flat.trans A (Polynomial A) (LaurentPolynomial A)

theorem laurentLocal_flat :
    Module.Flat (Localization.AtPrime P)
      (Localization.AtPrime (laurentPrime A P)) := inferInstance

theorem laurentLocal_maximalIdeal_map_eq :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P)
        (Localization.AtPrime (laurentPrime A P))) =
    IsLocalRing.maximalIdeal (Localization.AtPrime (laurentPrime A P)) :=
  localized_maximalIdeal_map_eq P (laurentPrime A P) rfl

theorem laurentLocal_quotient_length
    (I : Ideal (Localization.AtPrime P))
    (hI : IsFiniteLength (Localization.AtPrime P) (Localization.AtPrime P ⧸ I)) :
    Module.length (Localization.AtPrime (laurentPrime A P))
      (Localization.AtPrime (laurentPrime A P) ⧸ I.map
        (algebraMap (Localization.AtPrime P)
          (Localization.AtPrime (laurentPrime A P)))) =
    Module.length (Localization.AtPrime P) (Localization.AtPrime P ⧸ I) :=
  PiExponentJets.W25.length_quotient_map_of_flat_local
    (laurentLocal_maximalIdeal_map_eq A P) I hI

end LaurentExtension

variable (k σ : Type*) [CommRing k]

abbrev AffineRing := MvPolynomial σ k
abbrev ConeRing := MvPolynomial (Option σ) k
abbrev ConeAway := Localization.Away (MvPolynomial.X none : ConeRing k σ)
abbrev LaurentChart := LaurentPolynomial (AffineRing k σ)

def coneHomogenizingUnit : (ConeAway k σ)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := ConeAway k σ) (MvPolynomial.X none : ConeRing k σ)).unit

@[simp] theorem coneHomogenizingUnit_val :
    (coneHomogenizingUnit k σ : ConeAway k σ) =
      algebraMap (ConeRing k σ) (ConeAway k σ) (MvPolynomial.X none) :=
  IsUnit.unit_spec _

@[simp] theorem coneHomogenizingUnit_inv_mul :
    (↑(coneHomogenizingUnit k σ)⁻¹ : ConeAway k σ) *
      algebraMap (ConeRing k σ) (ConeAway k σ) (MvPolynomial.X none) = 1 := by
  rw [← coneHomogenizingUnit_val]
  exact Units.inv_mul (coneHomogenizingUnit k σ)

def affineToConeAway : AffineRing k σ →+* ConeAway k σ :=
  MvPolynomial.eval₂Hom
    ((algebraMap (ConeRing k σ) (ConeAway k σ)).comp MvPolynomial.C)
    (fun i => algebraMap (ConeRing k σ) (ConeAway k σ) (MvPolynomial.X (some i)) *
      ↑(coneHomogenizingUnit k σ)⁻¹)

@[simp] theorem affineToConeAway_C (a : k) :
    affineToConeAway k σ (MvPolynomial.C a) =
      algebraMap (ConeRing k σ) (ConeAway k σ) (MvPolynomial.C a) := by
  simp -congrConsts [affineToConeAway]

@[simp] theorem affineToConeAway_X (i : σ) :
    affineToConeAway k σ (MvPolynomial.X i) =
      algebraMap (ConeRing k σ) (ConeAway k σ) (MvPolynomial.X (some i)) *
        ↑(coneHomogenizingUnit k σ)⁻¹ := by
  simp -congrConsts [affineToConeAway]

def coneToLaurent : ConeRing k σ →+* LaurentChart k σ :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C)
    (fun i => i.elim (LaurentPolynomial.T 1)
      (fun j => LaurentPolynomial.C (MvPolynomial.X j) * LaurentPolynomial.T 1))

@[simp] theorem coneToLaurent_C (a : k) :
    coneToLaurent k σ (MvPolynomial.C a) =
      LaurentPolynomial.C (MvPolynomial.C a) := by simp -congrConsts [coneToLaurent]

@[simp] theorem coneToLaurent_X_none :
    coneToLaurent k σ (MvPolynomial.X none) = LaurentPolynomial.T 1 := by
  simp -congrConsts [coneToLaurent]

@[simp] theorem coneToLaurent_X_some (i : σ) :
    coneToLaurent k σ (MvPolynomial.X (some i)) =
      LaurentPolynomial.C (MvPolynomial.X i) * LaurentPolynomial.T 1 := by
  simp -congrConsts [coneToLaurent]

def coneAwayToLaurent : ConeAway k σ →+* LaurentChart k σ :=
  IsLocalization.Away.lift (MvPolynomial.X none : ConeRing k σ)
    (g := coneToLaurent k σ) (by simpa -congrConsts using LaurentPolynomial.isUnit_T (R := AffineRing k σ) 1)

@[simp] theorem coneAwayToLaurent_algebraMap (p : ConeRing k σ) :
    coneAwayToLaurent k σ (algebraMap (ConeRing k σ) (ConeAway k σ) p) =
      coneToLaurent k σ p := by simp -congrConsts [coneAwayToLaurent]

def laurentToConeAway : LaurentChart k σ →+* ConeAway k σ :=
  LaurentPolynomial.eval₂ (affineToConeAway k σ) (coneHomogenizingUnit k σ)

@[simp] theorem laurentToConeAway_C (p : AffineRing k σ) :
    laurentToConeAway k σ (LaurentPolynomial.C p) = affineToConeAway k σ p := by
  simp -congrConsts [laurentToConeAway]

@[simp] theorem laurentToConeAway_T :
    laurentToConeAway k σ (LaurentPolynomial.T 1) = coneHomogenizingUnit k σ := by
  simp -congrConsts [laurentToConeAway]

theorem laurentToConeAway_comp_coneToLaurent :
    (laurentToConeAway k σ).comp (coneToLaurent k σ) =
      algebraMap (ConeRing k σ) (ConeAway k σ) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp -congrConsts
  · intro i
    cases i with
    | none => simp -congrConsts
    | some i => simp -congrConsts [mul_assoc]

theorem laurentToConeAway_comp_coneAwayToLaurent :
    (laurentToConeAway k σ).comp (coneAwayToLaurent k σ) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (MvPolynomial.X none : ConeRing k σ))
  apply RingHom.ext
  intro p
  change laurentToConeAway k σ
    (coneAwayToLaurent k σ (algebraMap _ _ p)) = algebraMap _ _ p
  rw [coneAwayToLaurent_algebraMap]
  exact RingHom.congr_fun (laurentToConeAway_comp_coneToLaurent k σ) p

theorem coneAwayToLaurent_comp_affineToConeAway :
    (coneAwayToLaurent k σ).comp (affineToConeAway k σ) = LaurentPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp -congrConsts
  · intro i
    change coneAwayToLaurent k σ (affineToConeAway k σ (MvPolynomial.X i)) =
      LaurentPolynomial.C (MvPolynomial.X i)
    apply (LaurentPolynomial.isUnit_T (R := AffineRing k σ) 1).mul_left_inj.mp
    have hu : coneAwayToLaurent k σ (coneHomogenizingUnit k σ) =
        LaurentPolynomial.T 1 := by simp -congrConsts
    calc
      coneAwayToLaurent k σ (affineToConeAway k σ (MvPolynomial.X i)) *
          LaurentPolynomial.T 1 =
          coneAwayToLaurent k σ
            (affineToConeAway k σ (MvPolynomial.X i) * coneHomogenizingUnit k σ) := by
        rw [map_mul, hu]
      _ = LaurentPolynomial.C (MvPolynomial.X i) * LaurentPolynomial.T 1 := by
        simp -congrConsts [mul_assoc]

theorem coneAwayToLaurent_comp_laurentToConeAway :
    (coneAwayToLaurent k σ).comp (laurentToConeAway k σ) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial (AffineRing k σ)))
  apply Polynomial.ringHom_ext
  · intro a
    change coneAwayToLaurent k σ
      (laurentToConeAway k σ (algebraMap _ _ (Polynomial.C a))) =
        algebraMap _ _ (Polynomial.C a)
    simp -congrConsts only [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      laurentToConeAway_C]
    exact RingHom.congr_fun (coneAwayToLaurent_comp_affineToConeAway k σ) a
  · change coneAwayToLaurent k σ
      (laurentToConeAway k σ (algebraMap _ _ Polynomial.X)) =
        algebraMap _ _ Polynomial.X
    simp -congrConsts [LaurentPolynomial.algebraMap_eq_toLaurent]

def coneLaurentEquiv : ConeAway k σ ≃+* LaurentChart k σ :=
  RingEquiv.ofRingHom (coneAwayToLaurent k σ) (laurentToConeAway k σ)
    (coneAwayToLaurent_comp_laurentToConeAway k σ)
    (laurentToConeAway_comp_coneAwayToLaurent k σ)

end PiExponentSiegel.W17.ConeLocalLength

end

end OAI

end Source015_004

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ConePrimeLocalization
section Source015_005


namespace OAI

noncomputable section

namespace PiExponentSiegel.W17.ConeLocalLength

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

variable (k σ : Type*) [CommRing k]
variable (P : Ideal (AffineRing k σ)) [P.IsPrime]

def awayChartPrime : Ideal (ConeAway k σ) :=
  (laurentPrime (AffineRing k σ) P).comap (coneLaurentEquiv k σ).toRingHom

instance awayChartPrime_isPrime : (awayChartPrime k σ P).IsPrime := by
  unfold awayChartPrime
  infer_instance

def conePrime : Ideal (ConeRing k σ) :=
  (awayChartPrime k σ P).comap (algebraMap (ConeRing k σ) (ConeAway k σ))

instance conePrime_isPrime : (conePrime k σ P).IsPrime := by
  unfold conePrime
  infer_instance

theorem homogenizing_coordinate_not_mem_conePrime :
    (MvPolynomial.X none : ConeRing k σ) ∉ conePrime k σ P := by
  intro h
  change algebraMap (ConeRing k σ) (ConeAway k σ) (MvPolynomial.X none) ∈
    awayChartPrime k σ P at h
  exact (show (awayChartPrime k σ P).IsPrime from inferInstance).ne_top
    ((awayChartPrime k σ P).eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit (S := ConeAway k σ)
        (MvPolynomial.X none : ConeRing k σ)))

def conePrimeLocalizationEquiv :
    Localization.AtPrime (conePrime k σ P) ≃+*
      Localization.AtPrime (laurentPrime (AffineRing k σ) P) :=
  (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers (MvPolynomial.X none : ConeRing k σ))
    (awayChartPrime k σ P)).toRingEquiv.trans
      (PiExponentJets.W22.primeLocalizationEquiv (coneLaurentEquiv k σ)
        (awayChartPrime k σ P) (laurentPrime (AffineRing k σ) P) rfl)

def affineLocalToConeLocal : Localization.AtPrime P →+*
    Localization.AtPrime (conePrime k σ P) :=
  (conePrimeLocalizationEquiv k σ P).symm.toRingHom.comp
    (algebraMap (Localization.AtPrime P)
      (Localization.AtPrime (laurentPrime (AffineRing k σ) P)))

@[instance_reducible] def affineLocalConeAlgebra :
    Algebra (Localization.AtPrime P) (Localization.AtPrime (conePrime k σ P)) :=
  (affineLocalToConeLocal k σ P).toAlgebra

theorem affineLocalToConeLocal_map_maximalIdeal :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (affineLocalToConeLocal k σ P) =
    IsLocalRing.maximalIdeal (Localization.AtPrime (conePrime k σ P)) := by
  rw [affineLocalToConeLocal, ← Ideal.map_map,
    laurentLocal_maximalIdeal_map_eq (AffineRing k σ) P]
  exact IsLocalRing.map_maximalIdeal_of_surjective
    (conePrimeLocalizationEquiv k σ P).symm.toRingHom
    (conePrimeLocalizationEquiv k σ P).symm.surjective

theorem affineLocalToConeLocal_flat :
    letI := affineLocalConeAlgebra k σ P
    Module.Flat (Localization.AtPrime P) (Localization.AtPrime (conePrime k σ P)) := by
  let := affineLocalConeAlgebra k σ P
  let e : Localization.AtPrime (conePrime k σ P) ≃ₐ[Localization.AtPrime P]
      Localization.AtPrime (laurentPrime (AffineRing k σ) P) :=
    { conePrimeLocalizationEquiv k σ P with
      commutes' := by
        intro a
        change conePrimeLocalizationEquiv k σ P
          ((conePrimeLocalizationEquiv k σ P).symm (algebraMap _ _ a)) = _
        exact (conePrimeLocalizationEquiv k σ P).apply_symm_apply _ }
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

theorem coneLocal_quotient_length
    (I : Ideal (Localization.AtPrime P))
    (hI : IsFiniteLength (Localization.AtPrime P) (Localization.AtPrime P ⧸ I)) :
    Module.length (Localization.AtPrime (conePrime k σ P))
      (Localization.AtPrime (conePrime k σ P) ⧸ I.map (affineLocalToConeLocal k σ P)) =
    Module.length (Localization.AtPrime P) (Localization.AtPrime P ⧸ I) := by
  let := affineLocalConeAlgebra k σ P
  let := affineLocalToConeLocal_flat k σ P
  exact PiExponentJets.W25.length_quotient_map_of_flat_local
    (affineLocalToConeLocal_map_maximalIdeal k σ P) I hI

end PiExponentSiegel.W17.ConeLocalLength

end

end OAI

end Source015_005

-- Source: OAI.NumberTheory.PiExponent.Polynomials.Homogenization
section Source015_006


namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators
open MvPolynomial

variable {k σ : Type*} [CommRing k]

noncomputable def dehomogenize : MvPolynomial (Option σ) k →+* MvPolynomial σ k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun o : Option σ => o.elim 1 MvPolynomial.X)

@[simp] theorem dehomogenize_X_none :
    dehomogenize (MvPolynomial.X none : MvPolynomial (Option σ) k) = 1 := by
  simp -congrConsts [dehomogenize]

@[simp] theorem dehomogenize_rename (p : MvPolynomial σ k) :
    dehomogenize (MvPolynomial.rename some p) = p := by
  change MvPolynomial.eval₂Hom MvPolynomial.C
    (fun o : Option σ => o.elim 1 MvPolynomial.X) (MvPolynomial.rename some p) = p
  rw [MvPolynomial.eval₂Hom_rename]
  change MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X p = p
  exact MvPolynomial.eval₂_eta p

noncomputable def homogenize (p : MvPolynomial σ k) : MvPolynomial (Option σ) k :=
  ∑ i ∈ Finset.range (p.totalDegree + 1),
    MvPolynomial.rename some (MvPolynomial.homogeneousComponent i p) *
      MvPolynomial.X none ^ (p.totalDegree - i)

@[simp] theorem dehomogenize_homogenize (p : MvPolynomial σ k) :
    dehomogenize (homogenize p) = p := by
  simp -congrConsts only [homogenize, map_sum, map_mul, map_pow, dehomogenize_rename,
    dehomogenize_X_none, one_pow, mul_one]
  exact MvPolynomial.sum_homogeneousComponent p

theorem homogenize_isHomogeneous (p : MvPolynomial σ k) :
    (homogenize p).IsHomogeneous p.totalDegree := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcomponent :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i p).rename_isHomogeneous
      (f := (some : σ → Option σ))
  simpa -congrConsts only [Nat.add_sub_of_le hi'] using
    hcomponent.mul (MvPolynomial.isHomogeneous_X_pow (none : Option σ) (p.totalDegree - i))

theorem homogenize_totalDegree_le (p : MvPolynomial σ k) :
    (homogenize p).totalDegree ≤ p.totalDegree :=
  (homogenize_isHomogeneous p).totalDegree_le

theorem homogenize_ne_zero {p : MvPolynomial σ k} (hp : p ≠ 0) : homogenize p ≠ 0 := by
  intro h
  apply hp
  have := congrArg dehomogenize h
  simpa -congrConsts using this

theorem map_span_homogenize {ι : Type*} (f : ι → MvPolynomial σ k) :
    Ideal.map dehomogenize (Ideal.span (Set.range (fun i => homogenize (f i)))) =
      Ideal.span (Set.range f) := by
  rw [Ideal.map_span]
  congr 1
  ext p
  simp -congrConsts only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, hp⟩
    exact ⟨i, (dehomogenize_homogenize (f i)).symm.trans hp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨homogenize (f i), ⟨i, rfl⟩, dehomogenize_homogenize (f i)⟩

end PiExponentJets.W22

end OAI

end Source015_006

-- Source: OAI.NumberTheory.PiExponent.Polynomials.ConeHomogeneousEquations
section Source015_007


namespace OAI

noncomputable section
open scoped BigOperators

namespace PiExponentSiegel.W17.ConeLocalLength

section Scaling

variable {k B σ : Type*} [CommRing k] [CommRing B]

theorem eval₂_scale_of_isHomogeneous (F : MvPolynomial σ k) (d : ℕ)
    (hF : F.IsHomogeneous d) (c : k →+* B) (x : σ → B) (t : B) :
    MvPolynomial.eval₂ c (fun i => x i * t) F =
      MvPolynomial.eval₂ c x F * t ^ d := by
  classical
  simp -congrConsts only [MvPolynomial.eval₂_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  simp -congrConsts only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hF.degree_eq_sum_deg_support hm, mul_assoc]

end Scaling

variable (k σ : Type*) [CommRing k]

private theorem opPacked_Source015_007_coneToLaurent_scaled_eval (F : ConeRing k σ) :
    coneToLaurent k σ F =
      MvPolynomial.eval₂ (LaurentPolynomial.C.comp MvPolynomial.C)
        (fun i : Option σ =>
          LaurentPolynomial.C (i.elim 1 MvPolynomial.X) *
            (LaurentPolynomial.T 1 : LaurentChart k σ)) F := by
  have hv : (fun i : Option σ => i.elim (LaurentPolynomial.T 1 : LaurentChart k σ)
      (fun j => LaurentPolynomial.C (MvPolynomial.X j) * LaurentPolynomial.T 1)) =
      (fun i : Option σ => LaurentPolynomial.C (i.elim 1 MvPolynomial.X) *
        (LaurentPolynomial.T 1 : LaurentChart k σ)) := by
    funext i
    cases i <;> simp -congrConsts only [Option.elim_none, Option.elim_some, map_one, one_mul]
  change MvPolynomial.eval₂ (LaurentPolynomial.C.comp MvPolynomial.C)
    (fun i : Option σ => i.elim (LaurentPolynomial.T 1)
      (fun j => LaurentPolynomial.C (MvPolynomial.X j) * LaurentPolynomial.T 1)) F = _
  rw [hv]

private theorem opPacked_Source015_007_laurent_eval_dehomogenize (F : ConeRing k σ) :
    MvPolynomial.eval₂ (LaurentPolynomial.C.comp MvPolynomial.C)
      (fun i : Option σ => LaurentPolynomial.C (i.elim 1 MvPolynomial.X)) F =
      (LaurentPolynomial.C (PiExponentJets.W22.dehomogenize F) : LaurentChart k σ) :=
  (MvPolynomial.map_eval₂Hom MvPolynomial.C
    (fun i : Option σ => i.elim 1 MvPolynomial.X) LaurentPolynomial.C F).symm

theorem coneToLaurent_homogeneous (F : ConeRing k σ) (d : ℕ)
    (hF : F.IsHomogeneous d) :
    coneToLaurent k σ F =
      LaurentPolynomial.C (PiExponentJets.W22.dehomogenize F) *
        (LaurentPolynomial.T 1 : LaurentChart k σ) ^ d := by
  rw [opPacked_Source015_007_coneToLaurent_scaled_eval]
  rw [eval₂_scale_of_isHomogeneous F d hF, opPacked_Source015_007_laurent_eval_dehomogenize]

theorem coneToLaurent_homogenize (f : AffineRing k σ) :
    coneToLaurent k σ (PiExponentJets.W22.homogenize f) =
      LaurentPolynomial.C f * (LaurentPolynomial.T 1 : LaurentChart k σ) ^ f.totalDegree := by
  simpa -congrConsts using coneToLaurent_homogeneous k σ (PiExponentJets.W22.homogenize f)
    f.totalDegree (PiExponentJets.W22.homogenize_isHomogeneous f)

theorem map_homogenized_span_eq_laurent_span {ι : Type*} (f : ι → AffineRing k σ) :
    (Ideal.span (Set.range (fun i => PiExponentJets.W22.homogenize (f i)))).map
      (coneToLaurent k σ) =
    (Ideal.span (Set.range f)).map (LaurentPolynomial.C : AffineRing k σ →+* LaurentChart k σ) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change coneToLaurent k σ (PiExponentJets.W22.homogenize (f i)) ∈
      (Ideal.span (Set.range f)).map
        (LaurentPolynomial.C : AffineRing k σ →+* LaurentChart k σ)
    rw [coneToLaurent_homogenize]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (Ideal.subset_span (Set.mem_range_self i)))
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (LaurentPolynomial.C (f i) : LaurentChart k σ) ∈
      (Ideal.span (Set.range (fun j => PiExponentJets.W22.homogenize (f j)))).map
        (coneToLaurent k σ)
    apply (Ideal.mul_unit_mem_iff_mem _
      ((LaurentPolynomial.isUnit_T (R := AffineRing k σ) 1).pow (f i).totalDegree)).mp
    rw [← coneToLaurent_homogenize]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))

variable (P : Ideal (AffineRing k σ)) [P.IsPrime]

theorem homogeneous_mem_conePrime_iff (F : ConeRing k σ) (d : ℕ)
    (hF : F.IsHomogeneous d) :
    F ∈ conePrime k σ P ↔ PiExponentJets.W22.dehomogenize F ∈ P := by
  change coneAwayToLaurent k σ (algebraMap (ConeRing k σ) (ConeAway k σ) F) ∈
    laurentPrime (AffineRing k σ) P ↔ _
  rw [coneAwayToLaurent_algebraMap, coneToLaurent_homogeneous k σ F d hF,
    Ideal.mul_unit_mem_iff_mem _ ((LaurentPolynomial.isUnit_T 1).pow d)]
  change PiExponentJets.W22.dehomogenize F ∈
    (laurentPrime (AffineRing k σ) P).comap (algebraMap (AffineRing k σ) (LaurentChart k σ)) ↔ _
  rw [laurentPrime_comap]

theorem homogenize_mem_conePrime_iff (f : AffineRing k σ) :
    PiExponentJets.W22.homogenize f ∈ conePrime k σ P ↔ f ∈ P := by
  simpa -congrConsts using homogeneous_mem_conePrime_iff k σ P
    (PiExponentJets.W22.homogenize f) f.totalDegree
    (PiExponentJets.W22.homogenize_isHomogeneous f)

end PiExponentSiegel.W17.ConeLocalLength

end

end OAI

end Source015_007

-- Source: OAI.NumberTheory.PiExponent.Geometry.ConePrimeProperties
section Source015_008


namespace OAI

noncomputable section

namespace PiExponentSiegel.W17.ConeLocalLength

attribute [local instance] MvPolynomial.gradedAlgebra

section General

variable {A B : Type*} [CommRing A] [CommRing B]

theorem mapped_minimalPrime_of_prime_extension
    (f : A →+* B) {I P : Ideal A} (hP : P ∈ I.minimalPrimes)
    (hprime : (P.map f).IsPrime) (hcontract : (P.map f).comap f = P) :
    P.map f ∈ (I.map f).minimalPrimes := by
  refine ⟨⟨hprime, Ideal.map_mono hP.1.2⟩, ?_⟩
  intro Q hQ hQP
  apply Ideal.map_le_iff_le_comap.mpr
  apply hP.2 ⟨hQ.1.comap f, Ideal.map_le_iff_le_comap.mp hQ.2⟩
  exact (Ideal.comap_mono hQP).trans hcontract.le

theorem minimalPrime_isHomogeneous {k σ : Type*} [CommRing k]
    (I Q : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) :
    Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  let := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  let C := Q.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)
  have hIC : I ≤ C.toIdeal := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono _ hQ.1.2
  have hCQ : C.toIdeal ≤ Q := Ideal.toIdeal_homogeneousCore_le _ _
  have hQC : Q ≤ C.toIdeal := hQ.2 ⟨hQ.1.1.homogeneousCore, hIC⟩ hCQ
  have heq : C.toIdeal = Q := le_antisymm hCQ hQC
  exact heq ▸ C.isHomogeneous

end General

variable (k σ : Type*) [CommRing k]
variable (P : Ideal (AffineRing k σ)) [P.IsPrime]

theorem conePrime_minimal_over_homogenized {ι : Type*} (f : ι → AffineRing k σ)
    (hP : P ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    conePrime k σ P ∈
      (Ideal.span (Set.range (fun i => PiExponentJets.W22.homogenize (f i)))).minimalPrimes := by
  let H := Ideal.span (Set.range (fun i => PiExponentJets.W22.homogenize (f i)))
  have hLP : laurentPrime (AffineRing k σ) P ∈ (H.map (coneToLaurent k σ)).minimalPrimes := by
    rw [map_homogenized_span_eq_laurent_span k σ f]
    exact mapped_minimalPrime_of_prime_extension LaurentPolynomial.C hP inferInstance
      (laurentPrime_comap (AffineRing k σ) P)
  have hcomp : coneToLaurent k σ = (coneLaurentEquiv k σ).toRingHom.comp
      (algebraMap (ConeRing k σ) (ConeAway k σ)) := by
    apply RingHom.ext
    intro F
    exact (coneAwayToLaurent_algebraMap k σ F).symm
  have hI : (H.map (coneToLaurent k σ)).comap (coneLaurentEquiv k σ).toRingHom =
      H.map (algebraMap (ConeRing k σ) (ConeAway k σ)) := by
    rw [hcomp, ← Ideal.map_map]
    simp -congrConsts only [RingEquiv.toRingHom_eq_coe]
    rw [Ideal.map_comap_of_equiv]
    apply Ideal.ext
    intro z
    change (coneLaurentEquiv k σ).symm ((coneLaurentEquiv k σ) z) ∈
      H.map (algebraMap (ConeRing k σ) (ConeAway k σ)) ↔ z ∈
      H.map (algebraMap (ConeRing k σ) (ConeAway k σ))
    rw [RingEquiv.symm_apply_apply]
  have hchart := Ideal.minimalPrimes_comap_of_surjective
    (coneLaurentEquiv k σ).surjective hLP
  change awayChartPrime k σ P ∈
    ((H.map (coneToLaurent k σ)).comap (coneLaurentEquiv k σ).toRingHom).minimalPrimes at hchart
  rw [hI, IsLocalization.minimalPrimes_map
    (Submonoid.powers (MvPolynomial.X none : ConeRing k σ)) (ConeAway k σ)] at hchart
  exact hchart

theorem homogenized_span_isHomogeneous {ι : Type*} (f : ι → AffineRing k σ) :
    (Ideal.span (Set.range (fun i => PiExponentJets.W22.homogenize (f i)))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Option σ) k) := by
  let := MvPolynomial.gradedAlgebra (σ := Option σ) (R := k)
  apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Option σ) k)
  rintro F ⟨i, rfl⟩
  exact ⟨(f i).totalDegree, PiExponentJets.W22.homogenize_isHomogeneous (f i)⟩

theorem conePrime_isHomogeneous_of_minimal {ι : Type*} (f : ι → AffineRing k σ)
    (hP : P ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    (conePrime k σ P).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option σ) k) :=
  minimalPrime_isHomogeneous _ _ (homogenized_span_isHomogeneous k σ f)
    (conePrime_minimal_over_homogenized k σ P f hP)

variable [IsNoetherianRing (AffineRing k σ)]

theorem laurentPrime_height_eq :
    (laurentPrime (AffineRing k σ) P).height = P.height := by
  let : IsNoetherianRing (LaurentChart k σ) :=
    IsLocalization.isNoetherianRing
      (Submonoid.powers (Polynomial.X : Polynomial (AffineRing k σ)))
      (LaurentChart k σ) inferInstance
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    P (laurentPrime (AffineRing k σ) P)
  change (laurentPrime (AffineRing k σ) P).height = P.height +
    ((laurentPrime (AffineRing k σ) P).map
      (Ideal.Quotient.mk (laurentPrime (AffineRing k σ) P))).height at h
  simpa -congrConsts only [Ideal.map_quotient_self, Ideal.height_bot, add_zero] using h

theorem conePrime_height_eq : (conePrime k σ P).height = P.height := by
  change ((awayChartPrime k σ P).comap
    (algebraMap (ConeRing k σ) (ConeAway k σ))).height = P.height
  rw [IsLocalization.height_under
    (Submonoid.powers (MvPolynomial.X none : ConeRing k σ))]
  change ((laurentPrime (AffineRing k σ) P).comap (coneLaurentEquiv k σ).toRingHom).height = _
  exact ((coneLaurentEquiv k σ).height_comap (laurentPrime (AffineRing k σ) P)).trans
    (laurentPrime_height_eq k σ P)

end PiExponentSiegel.W17.ConeLocalLength

end

end OAI

end Source015_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ConeEquationLength
section Source015_009


namespace OAI

noncomputable section

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

namespace PiExponentSiegel.W17.ConeLocalLength

variable (k σ : Type*) [CommRing k]
variable (P : Ideal (AffineRing k σ)) [P.IsPrime]

theorem conePrimeLocalizationEquiv_algebraMap (F : ConeRing k σ) :
    conePrimeLocalizationEquiv k σ P
      (algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P)) F) =
    algebraMap (LaurentChart k σ)
      (Localization.AtPrime (laurentPrime (AffineRing k σ) P)) (coneToLaurent k σ F) := by
  let a := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers (MvPolynomial.X none : ConeRing k σ)) (awayChartPrime k σ P)
  let b := PiExponentJets.W22.primeLocalizationEquiv (coneLaurentEquiv k σ)
    (awayChartPrime k σ P) (laurentPrime (AffineRing k σ) P) rfl
  change b (a (algebraMap (ConeRing k σ) _ F)) = _
  rw [a.commutes F]
  change b (algebraMap (ConeAway k σ) _ (algebraMap (ConeRing k σ) (ConeAway k σ) F)) = _
  rw [show b (algebraMap (ConeAway k σ) _
      (algebraMap (ConeRing k σ) (ConeAway k σ) F)) =
      algebraMap (LaurentChart k σ) _ ((coneLaurentEquiv k σ)
        (algebraMap (ConeRing k σ) (ConeAway k σ) F)) from
    IsLocalization.ringEquivOfRingEquiv_eq
      (PiExponentJets.W22.primeCompl_map_eq_of_comap (coneLaurentEquiv k σ)
        (awayChartPrime k σ P) (laurentPrime (AffineRing k σ) P) rfl) _]
  exact congrArg (algebraMap (LaurentChart k σ)
    (Localization.AtPrime (laurentPrime (AffineRing k σ) P)))
    (coneAwayToLaurent_algebraMap k σ F)

theorem conePrimeLocalizationEquiv_map_ideal (J : Ideal (ConeRing k σ)) :
    (J.map (algebraMap (ConeRing k σ)
      (Localization.AtPrime (conePrime k σ P)))).map
        (conePrimeLocalizationEquiv k σ P).toRingHom =
    (J.map (coneToLaurent k σ)).map (algebraMap (LaurentChart k σ)
      (Localization.AtPrime (laurentPrime (AffineRing k σ) P))) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro F
  exact conePrimeLocalizationEquiv_algebraMap k σ P F

theorem affine_ideal_map_to_laurent_local (J : Ideal (AffineRing k σ)) :
    (J.map (algebraMap (AffineRing k σ) (Localization.AtPrime P))).map
      (algebraMap (Localization.AtPrime P)
        (Localization.AtPrime (laurentPrime (AffineRing k σ) P))) =
    (J.map (LaurentPolynomial.C : AffineRing k σ →+* LaurentChart k σ)).map
      (algebraMap (LaurentChart k σ)
        (Localization.AtPrime (laurentPrime (AffineRing k σ) P))) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem homogenized_cone_local_length_eq {ι : Type*} (f : ι → AffineRing k σ)
    (hfinite : IsFiniteLength (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.span (Set.range f)).map
        (algebraMap (AffineRing k σ) (Localization.AtPrime P)))) :
    Module.length (Localization.AtPrime (conePrime k σ P))
      (Localization.AtPrime (conePrime k σ P) ⧸
        (Ideal.span (Set.range (fun i => PiExponentJets.W22.homogenize (f i)))).map
          (algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P)))) =
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.span (Set.range f)).map
        (algebraMap (AffineRing k σ) (Localization.AtPrime P))) := by
  let J := Ideal.span (Set.range f)
  let H := Ideal.span (Set.range (fun i => PiExponentJets.W22.homogenize (f i)))
  have hid := conePrimeLocalizationEquiv_map_ideal k σ P H
  rw [map_homogenized_span_eq_laurent_span k σ f] at hid
  have hlength := PiExponentJets.W22.quotient_length_eq_of_ringEquiv
    (conePrimeLocalizationEquiv k σ P)
    (H.map (algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P))))
    ((J.map (LaurentPolynomial.C : AffineRing k σ →+* LaurentChart k σ)).map
      (algebraMap (LaurentChart k σ)
        (Localization.AtPrime (laurentPrime (AffineRing k σ) P)))) hid.symm
  apply hlength.trans
  have h := laurentLocal_quotient_length (AffineRing k σ) P
    (J.map (algebraMap (AffineRing k σ) (Localization.AtPrime P))) hfinite
  rw [affine_ideal_map_to_laurent_local k σ P J] at h
  exact h

end PiExponentSiegel.W17.ConeLocalLength

end

end OAI

end Source015_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ConeRegularSequence
section Source016_000


namespace OAI

noncomputable section

attribute [local instance] Localization.AtPrime.algebraOfLiesOver

namespace PiExponentSiegel.W17.ConeLocalLength

open RingTheory.Sequence

section Units

variable {R τ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem ofList_map_mul_units (xs : List τ) (a u : τ → R) (hu : ∀ x, IsUnit (u x)) :
    Ideal.ofList (xs.map (fun x => a x * u x)) = Ideal.ofList (xs.map a) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    apply (Ideal.mul_unit_mem_iff_mem _ (hu x)).mp
    exact Ideal.subset_span (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem isRegular_map_mul_units (xs : List τ) (a u : τ → R) (hu : ∀ x, IsUnit (u x))
    (hreg : IsRegular M (xs.map a)) :
    IsRegular M (xs.map (fun x => a x * u x)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · intro i hi
    have hi' : i < xs.length := by simpa -congrConsts only [List.length_map] using hi
    have ha := hreg.regular_mod_prev i (by simpa -congrConsts only [List.length_map] using hi')
    simp -congrConsts only [List.getElem_map] at ha ⊢
    have hI : Ideal.ofList ((xs.map (fun x => a x * u x)).take i) =
        Ideal.ofList ((xs.map a).take i) := by
      simp -congrConsts only [← List.map_take]
      exact ofList_map_mul_units (xs.take i) a u hu
    have hN : (Ideal.ofList ((xs.map (fun x => a x * u x)).take i) •
        (⊤ : Submodule R M)) = Ideal.ofList ((xs.map a).take i) • ⊤ :=
      congrArg (fun J : Ideal R => J • (⊤ : Submodule R M)) hI
    exact Eq.mp (congrArg (fun N : Submodule R M =>
      IsSMulRegular (M ⧸ N) (a xs[i] * u xs[i])) hN.symm)
      (ha.mul ((hu xs[i]).isSMulRegular _))
  · rw [ofList_map_mul_units xs a u hu]
    exact hreg.top_ne_smul

end Units

variable (k σ : Type*) [CommRing k]
variable (P : Ideal (AffineRing k σ)) [P.IsPrime]

def coneLocalCoordinate : Localization.AtPrime (conePrime k σ P) :=
  algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P)) (MvPolynomial.X none)

theorem coneLocalCoordinate_isUnit : IsUnit (coneLocalCoordinate k σ P) :=
  IsLocalization.map_units (Localization.AtPrime (conePrime k σ P))
    (⟨MvPolynomial.X none, homogenizing_coordinate_not_mem_conePrime k σ P⟩ :
      (conePrime k σ P).primeCompl)

theorem homogenized_local_eq_affine_mul_coordinate (f : AffineRing k σ) :
    algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P))
      (PiExponentJets.W22.homogenize f) =
    affineLocalToConeLocal k σ P (algebraMap (AffineRing k σ) (Localization.AtPrime P) f) *
      coneLocalCoordinate k σ P ^ f.totalDegree := by
  let e := conePrimeLocalizationEquiv k σ P
  have ha : e (affineLocalToConeLocal k σ P
      (algebraMap (AffineRing k σ) (Localization.AtPrime P) f)) =
      algebraMap (LaurentChart k σ)
        (Localization.AtPrime (laurentPrime (AffineRing k σ) P)) (LaurentPolynomial.C f) := by
    change e (e.symm (algebraMap (Localization.AtPrime P)
      (Localization.AtPrime (laurentPrime (AffineRing k σ) P))
        (algebraMap (AffineRing k σ) (Localization.AtPrime P) f))) = _
    rw [e.apply_symm_apply]
    exact (IsScalarTower.algebraMap_apply (AffineRing k σ) (Localization.AtPrime P)
      (Localization.AtPrime (laurentPrime (AffineRing k σ) P)) f).symm.trans
        (IsScalarTower.algebraMap_apply (AffineRing k σ) (LaurentChart k σ)
          (Localization.AtPrime (laurentPrime (AffineRing k σ) P)) f)
  apply e.injective
  rw [e.map_mul, e.map_pow, ha]
  change conePrimeLocalizationEquiv k σ P
    (algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P))
      (PiExponentJets.W22.homogenize f)) =
    algebraMap (LaurentChart k σ)
      (Localization.AtPrime (laurentPrime (AffineRing k σ) P)) (LaurentPolynomial.C f) *
    conePrimeLocalizationEquiv k σ P
      (algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P))
        (MvPolynomial.X none)) ^ f.totalDegree
  rw [conePrimeLocalizationEquiv_algebraMap, conePrimeLocalizationEquiv_algebraMap,
    coneToLaurent_homogenize, coneToLaurent_X_none, map_mul, map_pow]

theorem affineLocalToConeLocal_faithfullyFlat :
    letI := affineLocalConeAlgebra k σ P
    Module.FaithfullyFlat (Localization.AtPrime P)
      (Localization.AtPrime (conePrime k σ P)) := by
  let := affineLocalConeAlgebra k σ P
  let := affineLocalToConeLocal_flat k σ P
  let : IsLocalHom (algebraMap (Localization.AtPrime P)
      (Localization.AtPrime (conePrime k σ P))) :=
    ((IsLocalRing.local_hom_TFAE _).out 0 2).mpr
      (affineLocalToConeLocal_map_maximalIdeal k σ P).le
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem homogenized_list_regular_at_cone (fs : List (AffineRing k σ))
    (hreg : IsRegular (Localization.AtPrime P)
      (fs.map (algebraMap (AffineRing k σ) (Localization.AtPrime P)))) :
    IsRegular (Localization.AtPrime (conePrime k σ P))
      ((fs.map PiExponentJets.W22.homogenize).map
        (algebraMap (ConeRing k σ) (Localization.AtPrime (conePrime k σ P)))) := by
  let := affineLocalConeAlgebra k σ P
  let := affineLocalToConeLocal_faithfullyFlat k σ P
  have hbase : IsRegular (Localization.AtPrime (conePrime k σ P))
      (fs.map (fun f => affineLocalToConeLocal k σ P
        (algebraMap (AffineRing k σ) (Localization.AtPrime P) f))) := by
    have hb := hreg.of_faithfullyFlat (S := Localization.AtPrime (conePrime k σ P))
    change IsRegular (Localization.AtPrime (conePrime k σ P))
      ((fs.map (algebraMap (AffineRing k σ) (Localization.AtPrime P))).map
        (affineLocalToConeLocal k σ P)) at hb
    simpa -congrConsts only [List.map_map, Function.comp_def] using hb
  have hscaled := isRegular_map_mul_units fs
    (fun f => affineLocalToConeLocal k σ P
      (algebraMap (AffineRing k σ) (Localization.AtPrime P) f))
    (fun f => coneLocalCoordinate k σ P ^ f.totalDegree)
    (fun f => (coneLocalCoordinate_isUnit k σ P).pow f.totalDegree) hbase
  simpa -congrConsts only [List.map_map, Function.comp_def,
    homogenized_local_eq_affine_mul_coordinate] using hscaled

end PiExponentSiegel.W17.ConeLocalLength

end

end OAI

end Source016_000

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalLength
section Source016_001


namespace OAI

namespace PiExponentJets.W22

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem quotient_length_antitone {P Q : Submodule R M} (hPQ : P ≤ Q) :
    Module.length R (M ⧸ Q) ≤ Module.length R (M ⧸ P) :=
  Module.length_le_of_surjective (Submodule.factor hPQ)
    (Submodule.factor_surjective hPQ)

theorem ideal_quotient_length_le {a J : Ideal R} (haJ : a ≤ J) :
    Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ a) :=
  quotient_length_antitone haJ

theorem ideal_quotient_length_le_of_bound {a J : Ideal R} (haJ : a ≤ J)
    {B : ℕ∞} (hbound : Module.length R (R ⧸ a) ≤ B) :
    Module.length R (R ⧸ J) ≤ B :=
  (ideal_quotient_length_le haJ).trans hbound

theorem ideal_quotient_finite_length {a J : Ideal R} (haJ : a ≤ J)
    (ha : IsFiniteLength R (R ⧸ a)) : IsFiniteLength R (R ⧸ J) :=
  ha.of_surjective (Submodule.factor_surjective haJ)

theorem ideal_quotient_length_le_of_degree_bound {a J : Ideal R} (haJ : a ≤ J)
    {degree B : ℕ∞} (hdegree : 1 ≤ degree)
    (hbound : Module.length R (R ⧸ a) * degree ≤ B) :
    Module.length R (R ⧸ J) ≤ B := by
  apply ideal_quotient_length_le_of_bound haJ
  exact (le_mul_of_one_le_right' hdegree).trans hbound

end PiExponentJets.W22

end OAI

end Source016_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedComponent
section Source016_002


namespace OAI

namespace PiExponentJets.W22

variable {R : Type*} [CommRing R]

theorem radical_mem_minimalPrimes (I : Ideal R) [I.radical.IsPrime] :
    I.radical ∈ I.minimalPrimes := by
  rw [← Ideal.radical_minimalPrimes, Ideal.minimalPrimes_eq_subsingleton_self]
  exact Set.mem_singleton _

theorem mem_minimalPrimes_of_localized_radical
    (I P : Ideal R) [P.IsPrime]
    (hrad : (I.map (algebraMap R (Localization.AtPrime P))).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    P ∈ I.minimalPrimes := by
  have hp : (I.map (algebraMap R (Localization.AtPrime P))).radical.IsPrime := by
    rw [hrad]
    infer_instance
  let := hp
  have hm := radical_mem_minimalPrimes (I.map (algebraMap R (Localization.AtPrime P)))
  rw [hrad, IsLocalization.minimalPrimes_map P.primeCompl (Localization.AtPrime P)] at hm
  change (IsLocalRing.maximalIdeal (Localization.AtPrime P)).comap
    (algebraMap R (Localization.AtPrime P)) ∈ I.minimalPrimes at hm
  simpa -congrConsts only [Localization.AtPrime.under_maximalIdeal] using hm

end PiExponentJets.W22

end OAI

end Source016_002

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedRadical
section Source016_003


namespace OAI

namespace PiExponentJets.W22

variable {R : Type*} [CommRing R]

theorem localized_radical_eq_maximal_of_mem_minimalPrimes
    (I P : Ideal R) [P.IsPrime] (hP : P ∈ I.minimalPrimes) :
    (I.map (algebraMap R (Localization.AtPrime P))).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  have hreverse : P.map (algebraMap R (Localization.AtPrime P)) ≤
      (I.map (algebraMap R (Localization.AtPrime P))).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hqI, hq⟩
    obtain ⟨hqprime, hqP⟩ :=
      ((IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime P) P) ⟨q, hq⟩).2
    rw [Ideal.map_le_iff_le_comap] at hqI ⊢
    exact hP.2 ⟨hqprime, hqI⟩ hqP
  have hmprime : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrime := inferInstance
  apply le_antisymm
  · apply hmprime.radical_le_iff.mpr
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hP.1.2
  · simpa -congrConsts only [Localization.AtPrime.map_eq_maximalIdeal] using hreverse

end PiExponentJets.W22

end OAI

end Source016_003

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularDegreePositivity
section Source016_004


namespace OAI

namespace PiExponentSiegel.W20

open scoped BigOperators

section Ring

variable {R : Type*} [CommRing R]

theorem regular_sequence_ideal_ne_top (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) : Ideal.ofList rs ≠ ⊤ := by
  intro htop
  apply hreg.top_ne_smul
  have hmul : (Ideal.ofList rs • (⊤ : Submodule R R)) = Ideal.ofList rs :=
    (Ideal.ofList rs).mul_top
  rw [hmul, htop]

theorem regular_sequence_term_not_isUnit (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (i : Fin rs.length) :
    ¬ IsUnit rs[i] := by
  intro hunit
  apply regular_sequence_ideal_ne_top rs hreg
  exact (Ideal.ofList rs).eq_top_of_isUnit_mem
    (Ideal.subset_span (List.getElem_mem i.isLt)) hunit

theorem regular_sequence_term_ne_zero (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (i : Fin rs.length) : rs[i] ≠ 0 := by
  let I : Ideal R := Ideal.ofList (rs.take i.val)
  have hle : I ≤ Ideal.ofList rs :=
    Ideal.span_mono (List.take_subset i.val rs)
  have hproper : I ≠ ⊤ := ne_top_of_le_ne_top
    (regular_sequence_ideal_ne_top rs hreg) hle
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  have hsmul := hreg.toIsWeaklyRegular.regular_mod_prev i.val i.isLt
  have hmul : (Ideal.ofList (rs.take i.val) • (⊤ : Submodule R R)) = I := I.mul_top
  rw [hmul] at hsmul
  intro hz
  have hz' : rs[i.val] = 0 := by simpa -congrConsts only [Fin.getElem_fin] using hz
  have hsmulzero : IsSMulRegular (R ⧸ I) (0 : R) := hz' ▸ hsmul
  exact IsSMulRegular.not_zero hsmulzero

end Ring

variable {k σ : Type*} [Field k]

theorem regular_homogeneous_degrees_pos
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    ∀ i, 0 < degrees i := by
  intro i
  by_contra hpos
  have hzero : degrees i = 0 := Nat.eq_zero_of_not_pos hpos
  have hhomzero : rs[i].IsHomogeneous 0 := by simpa -congrConsts only [hzero] using hhom i
  have hdegzero : (rs[i]).totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := σ)).mpr hhomzero
  have hconstant : rs[i] = MvPolynomial.C ((rs[i]).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegzero
  have hcoeff : (rs[i]).coeff 0 ≠ 0 := by
    intro hz
    apply regular_sequence_term_ne_zero rs hreg i
    rw [hconstant, hz, map_zero]
  apply regular_sequence_term_not_isUnit rs hreg i
  rw [hconstant]
  exact (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C

theorem regular_homogeneous_degree_product_ne_zero
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    (∏ i : Fin rs.length, degrees i) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Nat.ne_of_gt (regular_homogeneous_degrees_pos rs degrees hhom hreg i)

end PiExponentSiegel.W20

end OAI

end Source016_004

-- Source: OAI.NumberTheory.PiExponent.Ampleness.LocalHomogeneousDegrees
section Source016_005


namespace OAI

namespace PiExponentJets.W22

variable {k σ : Type*} [Field k]

theorem homogeneous_degrees_pos_of_local_regular
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime]
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T)))) :
    ∀ i, 0 < degrees i := by
  intro i
  let μ := algebraMap (MvPolynomial σ k) (Localization.AtPrime T)
  let imap : Fin (gs.map μ).length := ⟨i.val, by simpa -congrConsts only [List.length_map] using i.isLt⟩
  have hn : μ gs[i] ≠ 0 := by
    simpa -congrConsts only [List.getElem_map, Fin.getElem_fin] using
      PiExponentSiegel.W20.regular_sequence_term_ne_zero (gs.map μ) hreg imap
  have hu : ¬ IsUnit (μ gs[i]) := by
    simpa -congrConsts only [List.getElem_map, Fin.getElem_fin] using
      PiExponentSiegel.W20.regular_sequence_term_not_isUnit (gs.map μ) hreg imap
  by_contra hpos
  have hd : degrees i = 0 := Nat.eq_zero_of_not_pos hpos
  have hh : gs[i].IsHomogeneous 0 := by simpa -congrConsts only [hd] using hhom i
  have hg : gs[i] = MvPolynomial.C ((gs[i]).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := σ)).mpr hh)
  have hc : (gs[i]).coeff 0 ≠ 0 := by
    intro hc
    apply hn
    rw [hg, hc, map_zero, map_zero]
  apply hu
  rw [hg]
  exact ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C).map μ

end PiExponentJets.W22

end OAI

end Source016_005

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.GenericCombination
section Source016_006


namespace OAI

namespace PiExponentSiegel.W20

variable {K M I J : Type*} [Field K] [Infinite K]
  [AddCommGroup M] [Module K M] [Finite I]

theorem exists_linearCombination_avoiding_submodules
    (g : J → M) (P : I → Submodule K M)
    (h : ∀ i, ¬ Submodule.span K (Set.range g) ≤ P i) :
    ∃ c : J →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  let bad : I → Submodule K (J →₀ K) :=
    fun i => (P i).comap (Finsupp.linearCombination K g)
  have hbad : ∀ i, bad i ≠ ⊤ := by
    intro i hi
    apply h i
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hc : Finsupp.single j (1 : K) ∈ bad i := by
      rw [hi]
      trivial
    change Finsupp.linearCombination K g (Finsupp.single j 1) ∈ P i at hc
    simpa -congrConsts using hc
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  exact ⟨c, hc⟩

variable {R : Type*} [CommRing R] [Algebra K R]

theorem exists_linearCombination_avoiding_ideals
    (g : J → R) (P : I → Ideal R)
    (h : ∀ i, ¬ Ideal.span (Set.range g) ≤ P i) :
    ∃ c : J →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  apply exists_linearCombination_avoiding_submodules g
    (fun i => (P i).restrictScalars K)
  intro i hi
  apply h i
  apply Ideal.span_le.mpr
  intro x hx
  exact hi (Submodule.subset_span hx)

theorem exists_span_element_avoiding_ideals
    (g : J → R) (P : I → Ideal R)
    (h : ∀ i, ¬ Ideal.span (Set.range g) ≤ P i) :
    ∃ x ∈ Submodule.span K (Set.range g), ∀ i, x ∉ P i := by
  obtain ⟨c, hc⟩ := exists_linearCombination_avoiding_ideals (K := K) g P h
  refine ⟨Finsupp.linearCombination K g c, ?_, hc⟩
  rw [← Finsupp.range_linearCombination]
  exact ⟨c, rfl⟩

theorem exists_linearCombination_avoiding_primes_below_radical
    (g : J → R) (m : Ideal R)
    (hgen : (Ideal.span (Set.range g)).radical = m)
    (P : I → Ideal R) (hprime : ∀ i, (P i).IsPrime)
    (hbelow : ∀ i, P i < m) :
    ∃ c : J →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  apply exists_linearCombination_avoiding_ideals g P
  intro i hle
  have hmle : m ≤ P i := by
    rw [← hgen]
    exact (hprime i).radical_le_iff.mpr hle
  exact (not_le_of_gt (hbelow i)) hmle

end PiExponentSiegel.W20

end OAI

end Source016_006

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.IsolatedIntersectionSteps
section Source016_007


namespace OAI

namespace PiExponentSiegel.W17.IsolatedIntersection

variable {R : Type*} [CommRing R]

theorem minimalPrime_over_parent_intersection {I P Q : Ideal R} {f : R}
    (hQ : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes)
    (hIP : I ≤ P) (hPQ : P ≤ Q) :
    Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
  refine ⟨⟨hQ.1.1, sup_le hPQ (le_sup_right.trans hQ.1.2)⟩, ?_⟩
  intro S hS hSQ
  exact hQ.2 ⟨hS.1, sup_le (hIP.trans (le_sup_left.trans hS.2))
    (le_sup_right.trans hS.2)⟩ hSQ

theorem exists_minimalPrime_parent {I Q : Ideal R} {f : R}
    (hQ : Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    ∃ P ∈ I.minimalPrimes, P ≤ Q ∧
      Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
  let : Q.IsPrime := hQ.1.1
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQ.1.2)
  exact ⟨P, hP, hPQ, minimalPrime_over_parent_intersection hQ hP.1.2 hPQ⟩

theorem local_regular_avoids_retained_minimalPrime
    (I T : Ideal R) [T.IsPrime] {Q : Ideal R} {f : R}
    (hQ : Q ∈ I.minimalPrimes) (hQT : Q ≤ T)
    (hreg : IsSMulRegular
      (Localization.AtPrime T ⧸ I.map (algebraMap R (Localization.AtPrime T)))
      (algebraMap R (Localization.AtPrime T) f)) : f ∉ Q := by
  let L := Localization.AtPrime T
  let a : R →+* L := algebraMap R L
  have hd : Disjoint (T.primeCompl : Set R) (Q : Set R) := by
    apply Set.disjoint_left.mpr
    intro x hx hxQ
    exact (show x ∉ T from hx) (hQT hxQ)
  have hc : (Q.map a).comap a = Q :=
    IsLocalization.under_map_of_isPrime_disjoint T.primeCompl L hQ.1.1 hd
  have hm : Q.map a ∈ (I.map a).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map T.primeCompl L]
    change (Q.map a).comap a ∈ I.minimalPrimes
    rw [hc]
    exact hQ
  have hnot : a f ∉ Q.map a := hreg.notMem_of_mem_minimalPrimes
    (by simpa -congrConsts only [Ideal.annihilator_quotient] using hm)
  exact fun hf => hnot (Ideal.mem_map_of_mem a hf)

theorem exists_component_chain (J : ℕ → Ideal R)
    (hstep : ∀ i, J i ≤ J (i + 1)) (n : ℕ) (T : Ideal R)
    (hT : T ∈ (J n).minimalPrimes) :
    ∃ C : ℕ → Ideal R, C n = T ∧
      (∀ i ≤ n, C i ∈ (J i).minimalPrimes ∧ C i ≤ T) ∧
      (∀ i < n, C i ≤ C (i + 1)) := by
  classical
  induction n generalizing T with
  | zero =>
    refine ⟨fun _ => T, rfl, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨hT, le_rfl⟩
    · intro i hi
      omega
  | succ n ih =>
    let : T.IsPrime := hT.1.1
    obtain ⟨P, hP, hPT⟩ := Ideal.exists_minimalPrimes_le ((hstep n).trans hT.1.2)
    obtain ⟨C, hCn, hC, hmono⟩ := ih P hP
    let D : ℕ → Ideal R := fun i => if i ≤ n then C i else T
    refine ⟨D, by simp -congrConsts [D], ?_, ?_⟩
    · intro i hi
      by_cases hin : i ≤ n
      · have hx : C i ∈ (J i).minimalPrimes ∧ C i ≤ T :=
          ⟨(hC i hin).1, (hC i hin).2.trans hPT⟩
        simpa -congrConsts [D, hin] using hx
      · have heq : i = n + 1 := by omega
        subst i
        have hx : T ∈ (J (n + 1)).minimalPrimes ∧ T ≤ T := ⟨hT, le_rfl⟩
        simpa -congrConsts [D] using hx
    · intro i hi
      by_cases hin : i < n
      · have hi₁ : i ≤ n := by omega
        have hi₂ : i + 1 ≤ n := by omega
        simpa -congrConsts [D, hi₁, hi₂] using hmono i hin
      · have heq : i = n := by omega
        subst i
        simpa -congrConsts [D, hCn] using hPT

theorem exists_proper_component_chain
    (J : ℕ → Ideal R) (f : ℕ → R)
    (hstep : ∀ i, J (i + 1) = J i ⊔ Ideal.span {f i})
    (n : ℕ) (T : Ideal R) [T.IsPrime]
    (hT : T ∈ (J n).minimalPrimes)
    (hreg : ∀ i < n, IsSMulRegular
      (Localization.AtPrime T ⧸ (J i).map (algebraMap R (Localization.AtPrime T)))
      (algebraMap R (Localization.AtPrime T) (f i))) :
    ∃ C : ℕ → Ideal R, C n = T ∧
      (∀ i ≤ n, C i ∈ (J i).minimalPrimes ∧ C i ≤ T) ∧
      (∀ i < n, f i ∉ C i ∧ C i < C (i + 1) ∧
        C (i + 1) ∈ (C i ⊔ Ideal.span {f i}).minimalPrimes) := by
  have hmono : ∀ i, J i ≤ J (i + 1) := by
    intro i
    rw [hstep]
    exact le_sup_left
  obtain ⟨C, hCn, hC, hCC⟩ := exists_component_chain J hmono n T hT
  refine ⟨C, hCn, hC, ?_⟩
  intro i hi
  have hi₁ : i ≤ n := Nat.le_of_lt hi
  have hi₂ : i + 1 ≤ n := hi
  have hnot := local_regular_avoids_retained_minimalPrime (J i) T
    (hC i hi₁).1 (hC i hi₁).2 (hreg i hi)
  have hnext : C (i + 1) ∈ (J i ⊔ Ideal.span {f i}).minimalPrimes := by
    rw [← hstep]
    exact (hC (i + 1) hi₂).1
  have hmin := minimalPrime_over_parent_intersection hnext (hC i hi₁).1.1.2 (hCC i hi)
  refine ⟨hnot, lt_of_le_of_ne (hCC i hi) ?_, hmin⟩
  intro heq
  apply hnot
  rw [heq]
  exact hnext.1.2 ((show Ideal.span {f i} ≤ J i ⊔ Ideal.span {f i} from
    le_sup_right) (Ideal.subset_span (Set.mem_singleton _)))

theorem completeIdeal_not_le_proper_parent {J T P : Ideal R}
    (hT : T ∈ J.minimalPrimes) (hP : P.IsPrime) (hPT : P < T) : ¬ J ≤ P := by
  intro hJP
  exact (not_le_of_gt hPT) (hT.2 ⟨hP, hJP⟩ hPT.le)

variable {K ι τ : Type*} [Field K] [Infinite K] [Algebra K R] [Finite ι]

theorem exists_generatorCombination_avoiding_parents
    (g : τ → R) (T : Ideal R)
    (hT : T ∈ (Ideal.span (Set.range g)).minimalPrimes)
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) (hPT : ∀ i, P i < T) :
    ∃ c : τ →₀ K, ∀ i, Finsupp.linearCombination K g c ∉ P i := by
  apply PiExponentSiegel.W20.exists_linearCombination_avoiding_ideals g P
  exact fun i => completeIdeal_not_le_proper_parent hT (hP i) (hPT i)

end PiExponentSiegel.W17.IsolatedIntersection

end OAI

end Source016_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CyclicPrimeFactor
section Source016_008


namespace OAI

namespace PiExponentJets.W22

variable {R : Type*} [CommRing R]

noncomputable def cyclicFactorEquiv (I : Ideal R) (f : R) :
    (R ⧸ I.colon {f}) ≃ₗ[R]
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) := by
  let J : Ideal R := I ⊔ Ideal.span {f}
  have hfJ : f ∈ J := (show Ideal.span {f} ≤ J from le_sup_right)
    (Ideal.subset_span (by simp -congrConsts))
  let F : R →ₗ[R] J ⧸ I.submoduleOf J :=
    (I.submoduleOf J).mkQ.comp (LinearMap.toSpanSingleton R J ⟨f, hfJ⟩)
  have hker : LinearMap.ker F = I.colon {f} := by
    ext a
    change ((Submodule.Quotient.mk (a • (⟨f, hfJ⟩ : J)) : J ⧸ I.submoduleOf J) = 0) ↔
      a ∈ I.colon {f}
    rw [Submodule.Quotient.mk_eq_zero]
    change a * f ∈ I ↔ a ∈ I.colon {f}
    simp -congrConsts only [Submodule.mem_colon_singleton, smul_eq_mul]
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, rfl⟩ := (I.submoduleOf J).mkQ_surjective y
    have hx : (x : R) ∈ Ideal.span {f} ⊔ I := by
      simpa -congrConsts only [J, sup_comm] using x.property
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hx
    refine ⟨a, ?_⟩
    change (Submodule.Quotient.mk (a • (⟨f, hfJ⟩ : J)) : J ⧸ I.submoduleOf J) =
      Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    change a * f - (x : R) ∈ I
    rw [← hab]
    simpa -congrConsts only [sub_add_eq_sub_sub, sub_self, zero_sub] using I.neg_mem hb
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (F.quotKerEquivOfSurjective hsurj)

end PiExponentJets.W22

end OAI

end Source016_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.SubquotientLength
section Source016_009


namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

noncomputable def subquotientEquivImage (A B : Submodule R M) :
    (B ⧸ A.submoduleOf B) ≃ₗ[R] B.map A.mkQ := by
  let F : B →ₗ[R] M ⧸ A := A.mkQ.comp B.subtype
  have hker : LinearMap.ker F = A.submoduleOf B := by
    simp -congrConsts only [F, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.submoduleOf]
  have hrange : LinearMap.range F = B.map A.mkQ := by
    simp -congrConsts only [F, LinearMap.range_comp, Submodule.range_subtype]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (F.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

theorem quotient_length_step (A B : Submodule R M) (hAB : A ≤ B) :
    Module.length R (M ⧸ A) =
      Module.length R (B ⧸ A.submoduleOf B) + Module.length R (M ⧸ B) := by
  let T : Submodule R (M ⧸ A) := B.map A.mkQ
  have h := Module.length_eq_add_of_exact T.subtype T.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  change Module.length R (M ⧸ A) = Module.length R (B.map A.mkQ) +
    Module.length R ((M ⧸ A) ⧸ B.map A.mkQ) at h
  rw [← (subquotientEquivImage A B).length_eq,
    (Submodule.quotientQuotientEquivQuotient A B hAB).length_eq] at h
  exact h

theorem quotient_length_eq_sum_and_last
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1)) (n : ℕ) :
    Module.length R (M ⧸ N 0) =
      (∑ i ∈ Finset.range n,
        Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1)))) +
      Module.length R (M ⧸ N n) := by
  induction n with
  | zero => simp -congrConsts
  | succ n ih =>
    rw [ih, quotient_length_step (N n) (N (n + 1)) (hmono n),
      Finset.sum_range_succ, add_assoc]

theorem quotient_length_eq_sum_of_last_top
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1))
    (n : ℕ) (htop : N n = ⊤) :
    Module.length R (M ⧸ N 0) =
      ∑ i ∈ Finset.range n,
        Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := by
  have heq := congrArg (fun A : Submodule R M => Module.length R (M ⧸ A)) htop
  have hz : Module.length R (M ⧸ N n) = 0 := heq.trans Module.length_eq_zero
  simpa -congrConsts only [hz, add_zero] using quotient_length_eq_sum_and_last N hmono n

end PiExponentJets.W22

end OAI

end Source016_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionLength
section Source016_010


namespace OAI

namespace PiExponentJets.W28.LocalIntersection

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem finite_length_kernel_eq_cokernel
    (u : M →ₗ[A] M) (hfin : IsFiniteLength A M) :
    Module.length A (LinearMap.ker u) =
      Module.length A (M ⧸ LinearMap.range u) := by
  have hk := Module.length_eq_add_of_exact (LinearMap.ker u).subtype
    (LinearMap.ker u).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [u.quotKerEquivRange.length_eq] at hk
  have hr := Module.length_eq_add_of_exact (LinearMap.range u).subtype
    (LinearMap.range u).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hfiniteRange : Module.length A (LinearMap.range u) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (hfin.of_injective (Submodule.subtype_injective (LinearMap.range u)))
  apply ENat.add_left_injective_of_ne_top hfiniteRange
  calc
    Module.length A (LinearMap.ker u) + Module.length A (LinearMap.range u) =
        Module.length A M := hk.symm
    _ = Module.length A (M ⧸ LinearMap.range u) +
        Module.length A (LinearMap.range u) := hr.trans (add_comm _ _)

def quotientMul (I : Ideal A) (x : A) : (A ⧸ I) →ₗ[A] (A ⧸ I) :=
  x • LinearMap.id

@[simp] theorem quotientMul_apply (I : Ideal A) (x : A) (y : A ⧸ I) :
    quotientMul I x y = x • y := rfl

@[simp] theorem quotientMul_mk (I : Ideal A) (x a : A) :
    quotientMul I x (I.mkQ a) = I.mkQ (a * x) := by
  change x • I.mkQ a = I.mkQ (a * x)
  calc
    x • I.mkQ a = I.mkQ (x • a) := (I.mkQ.map_smul x a).symm
    _ = I.mkQ (a * x) := by rw [smul_eq_mul, mul_comm]

theorem quotientMul_kernel (I : Ideal A) (x : A) :
    LinearMap.ker (quotientMul I x) = Submodule.map I.mkQ (I.colon {x}) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := I.mkQ_surjective y
    have ha : a * x ∈ I := by
      have hz : quotientMul I x (I.mkQ a) = 0 := hy
      rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact hz
    refine ⟨a, ?_, rfl⟩
    change a ∈ I.colon {x}
    simpa -congrConsts only [Submodule.mem_colon_singleton, smul_eq_mul] using ha
  · rintro ⟨a, ha, rfl⟩
    change a ∈ I.colon {x} at ha
    change quotientMul I x (I.mkQ a) = 0
    rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa -congrConsts only [Submodule.mem_colon_singleton, smul_eq_mul] using ha

noncomputable def colonQuotientEquivKernel (I : Ideal A) (x : A) :
    ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≃ₗ[A]
      LinearMap.ker (quotientMul I x) :=
  (W22.subquotientEquivImage I (I.colon {x})).trans
    (LinearEquiv.ofEq _ _ (quotientMul_kernel I x).symm)

theorem quotientMul_range (I : Ideal A) (x : A) :
    LinearMap.range (quotientMul I x) = Submodule.map I.mkQ (Ideal.span {x}) := by
  have hcomp : (quotientMul I x).comp I.mkQ =
      I.mkQ.comp (LinearMap.toSpanSingleton A A x) := by
    apply LinearMap.ext
    intro a
    change quotientMul I x (I.mkQ a) = I.mkQ (a * x)
    exact quotientMul_mk I x a
  have hr := congrArg LinearMap.range hcomp
  simpa -congrConsts only [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top,
    LinearMap.range_toSpanSingleton] using hr

noncomputable def cokernelEquivCut (I : Ideal A) (x : A) :
    ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) ≃ₗ[A]
      A ⧸ (I ⊔ Ideal.span {x}) :=
  (Submodule.quotEquivOfEq _ _ (quotientMul_range I x)).trans
    (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {x}))

theorem kernel_length_eq_colon (I : Ideal A) (x : A) :
    Module.length A (LinearMap.ker (quotientMul I x)) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) :=
  (colonQuotientEquivKernel I x).length_eq.symm

theorem cokernel_length_eq_cut (I : Ideal A) (x : A) :
    Module.length A ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) =
      Module.length A (A ⧸ (I ⊔ Ideal.span {x})) :=
  (cokernelEquivCut I x).length_eq

theorem finite_length_cut_eq_colon (I : Ideal A) (x : A)
    (hfin : IsFiniteLength A (A ⧸ I)) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) := by
  rw [← cokernel_length_eq_cut, ← kernel_length_eq_colon]
  exact (finite_length_kernel_eq_cokernel (quotientMul I x) hfin).symm

theorem regular_colon_length_zero (I : Ideal A) (x : A)
    (hregular : Function.Injective (quotientMul I x)) :
    Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) = 0 := by
  rw [← kernel_length_eq_colon, LinearMap.ker_eq_bot.mpr hregular]
  exact Module.length_bot

end PiExponentJets.W28.LocalIntersection

end OAI

end Source016_010

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.FiniteFreeExtTransfer
section Source016_011


namespace OAI

noncomputable section
universe w v u

namespace PiExponentSiegelAux.W31
open Module
open CategoryTheory CategoryTheory.Abelian
open scoped BigOperators

section General
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem ext_subsingleton_of_finite_identity_factorization
    {ι : Type*} [Fintype ι] (X F G : C) (n : ℕ)
    (p : ι → (F ⟶ G)) (j : ι → (G ⟶ F))
    (htotal : (∑ i, p i ≫ j i) = 𝟙 F)
    (h : Subsingleton (Ext X G n)) : Subsingleton (Ext X F n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  have he : (∑ i, (e.comp (Ext.mk₀ (p i)) (add_zero n)).comp
      (Ext.mk₀ (j i)) (add_zero n)) = e := by
    simp -congrConsts only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      ← Ext.comp_sum, ← Ext.mk₀_sum, htotal, Ext.comp_mk₀_id]
  calc
    e = _ := he.symm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h.elim (e.comp (Ext.mk₀ (p i)) (add_zero n)) 0, Ext.zero_comp]

end General

variable {R : Type u} [CommRing R]
variable {F : Type u} [AddCommGroup F] [Module R F]

theorem ext_subsingleton_of_finite_basis {ι : Type*} [Fintype ι]
    (b : Basis ι R F) (X : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext X (ModuleCat.of R R) n)) :
    Subsingleton (Ext X (ModuleCat.of R F) n) := by
  apply ext_subsingleton_of_finite_identity_factorization X (ModuleCat.of R F)
    (ModuleCat.of R R) n
    (fun i => ModuleCat.ofHom (b.coord i))
    (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton R F (b i))) ?_ h
  apply ModuleCat.hom_ext
  ext x
  simpa -congrConsts only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, Basis.coord_apply, LinearMap.id_apply] using
    b.sum_repr x

theorem ext_subsingleton_of_finite_free [Module.Free R F] [Module.Finite R F]
    (X : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext X (ModuleCat.of R R) n)) :
    Subsingleton (Ext X (ModuleCat.of R F) n) :=
  ext_subsingleton_of_finite_basis (Module.Free.chooseBasis R F) X n h

end PiExponentSiegelAux.W31

end

end OAI

end Source016_011

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.FreeResolutionAssociatedHeight
section Source016_012


namespace OAI

noncomputable section

universe w v u

namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian

section ExactDimensionShifting
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem ext_subsingleton_of_shortExact
    (X : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (hmid : Subsingleton (Ext X S.X₂ n))
    (hleft : Subsingleton (Ext X S.X₁ (n + 1))) :
    Subsingleton (Ext X S.X₃ n) := by
  let := hmid
  let := hleft
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ X hS e rfl
    (Subsingleton.elim _ 0)
  rw [Subsingleton.elim a 0, Ext.zero_comp] at ha
  exact ha.symm

theorem ext_zero_of_finite_exact_resolution
    (X : C) (K F : ℕ → C) (r : ℕ)
    (i : ∀ n, K (n + 1) ⟶ F n) (p : ∀ n, F n ⟶ K n)
    (hzero : ∀ n, i n ≫ p n = 0)
    (hexact : ∀ n < r, (ShortComplex.mk (i n) (p n) (hzero n)).ShortExact)
    (hmid : ∀ n < r, Subsingleton (Ext X (F n) n))
    (hend : Subsingleton (Ext X (K r) r)) :
    Subsingleton (Ext X (K 0) 0) := by
  exact Nat.decreasingInduction
    (motive := fun n _ => Subsingleton (Ext X (K n) n))
    (fun n hn ih => ext_subsingleton_of_shortExact X
      (ShortComplex.mk (i n) (p n) (hzero n)) (hexact n hn) n (hmid n hn) ih)
    hend (Nat.zero_le r)

theorem nonzero_ext_forces_resolution_obstruction
    (X : C) (K F : ℕ → C) (r : ℕ)
    (i : ∀ n, K (n + 1) ⟶ F n) (p : ∀ n, F n ⟶ K n)
    (hzero : ∀ n, i n ≫ p n = 0)
    (hexact : ∀ n < r, (ShortComplex.mk (i n) (p n) (hzero n)).ShortExact)
    (e : Ext X (K 0) 0) (he : e ≠ 0) :
    ¬ ((∀ n < r, Subsingleton (Ext X (F n) n)) ∧
      Subsingleton (Ext X (K r) r)) := by
  rintro ⟨hmid, hend⟩
  let := ext_zero_of_finite_exact_resolution X K F r i p hzero hexact hmid hend
  exact he (Subsingleton.elim _ _)

theorem lengthTwo_ext_zero
    (X : C) (S T : ShortComplex C) (hS : S.ShortExact) (hT : T.ShortExact)
    (hlink : T.X₃ = S.X₁)
    (hF₀ : Subsingleton (Ext X S.X₂ 0))
    (hF₁ : Subsingleton (Ext X T.X₂ 1))
    (hF₂ : Subsingleton (Ext X T.X₁ 2)) :
    Subsingleton (Ext X S.X₃ 0) := by
  have hK : Subsingleton (Ext X T.X₃ 1) :=
    ext_subsingleton_of_shortExact X T hT 1 hF₁ hF₂
  rw [hlink] at hK
  exact ext_subsingleton_of_shortExact X S hS 0 hF₀ hK

end ExactDimensionShifting

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

theorem associatedPrime_nonzero_quotient_hom (P : Ideal R)
    (hP : IsAssociatedPrime P M) :
    ∃ f : R ⧸ P →ₗ[R] M, f ≠ 0 := by
  obtain ⟨hprime, f, hf⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap P M).mp hP
  let := hprime
  refine ⟨f, ?_⟩
  intro hz
  have h10 : (1 : R ⧸ P) = 0 := hf (by simp -congrConsts [hz])
  exact one_ne_zero h10

theorem associatedPrime_nonzero_ext_zero (P : Ideal R)
    (hP : IsAssociatedPrime P M) :
    ∃ e : Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R M) 0, e ≠ 0 := by
  obtain ⟨f, hf⟩ := associatedPrime_nonzero_quotient_hom P hP
  refine ⟨Ext.mk₀ (ModuleCat.ofHom f), ?_⟩
  intro he
  have hh := (Ext.mk₀_eq_zero_iff (ModuleCat.ofHom f)).mp he
  exact hf (congrArg (fun g : ModuleCat.of R (R ⧸ P) ⟶ ModuleCat.of R M => g.hom) hh)

theorem not_isAssociatedPrime_of_ext_zero (P : Ideal R)
    (h : Subsingleton (Ext (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R M) 0)) :
    ¬ IsAssociatedPrime P M := by
  intro hP
  obtain ⟨e, he⟩ := associatedPrime_nonzero_ext_zero P hP
  exact he (h.elim e 0)

theorem associatedPrime_local_nonzero_ext_zero (P : Ideal R) [P.IsPrime]
    (hP : IsAssociatedPrime P M) :
    ∃ e : Ext
      (ModuleCat.of (Localization.AtPrime P)
        (IsLocalRing.ResidueField (Localization.AtPrime P)))
      (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M)) 0,
      e ≠ 0 := by
  have hlocal : IsAssociatedPrime (IsLocalRing.maximalIdeal (Localization.AtPrime P))
      (LocalizedModule.AtPrime P M) :=
    Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hP
  exact associatedPrime_nonzero_ext_zero
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)) hlocal

end PiExponentJets.W18

end

end OAI

end Source016_012

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalUnmixedness
section Source016_013


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalUnmixedness

section RegularPair
variable {S : Type*} [CommRing S]

def pairRelation (f g : S) : (S × S) →ₗ[S] S where
  toFun z := f * z.1 + g * z.2
  map_add' x y := by dsimp; ring
  map_smul' r x := by simp -congrConsts only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

def pairBoundary (f g : S) : S →ₗ[S] S × S where
  toFun t := (-g * t, f * t)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> simp -congrConsts only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring

theorem regular_pair_components (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    IsSMulRegular S f ∧ IsSMulRegular (S ⧸ Ideal.span {f}) g := by
  refine ⟨((RingTheory.Sequence.isRegular_cons_iff S f [g]).mp hreg).1, ?_⟩
  have hg := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp -congrConsts)
  change IsSMulRegular (S ⧸ (Ideal.ofList [f] • (⊤ : Submodule S S))) g at hg
  have hideal : (Ideal.ofList [f] • (⊤ : Submodule S S)) = Ideal.span {f} := by
    change Ideal.ofList [f] * (⊤ : Ideal S) = Ideal.span {f}
    rw [Ideal.mul_top, Ideal.ofList_singleton]
  exact ((Submodule.quotEquivOfEq _ _ hideal).isSMulRegular_congr g).mp hg

theorem regular_pair_syzygy (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) (a b : S)
    (hab : f * a + g * b = 0) :
    ∃ t : S, a = -g * t ∧ b = f * t := by
  obtain ⟨hf, hg⟩ := regular_pair_components f g hreg
  have hgb : g * b ∈ Ideal.span ({f} : Set S) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-a, ?_⟩
    linear_combination hab
  have hb : b ∈ Ideal.span ({f} : Set S) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hg hgb
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨t, ?_, rfl⟩
  apply hf
  change f * a = f * (-g * t)
  linear_combination hab

theorem regular_pair_range_boundary_eq_kernel (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairRelation f g) := by
  ext z
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    change f * (-g * t) + g * (f * t) = 0
    ring
  · intro hz
    obtain ⟨t, ha, hb⟩ := regular_pair_syzygy f g hreg z.1 z.2 hz
    exact ⟨t, Prod.ext ha.symm hb.symm⟩

theorem regular_pair_boundary_injective (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    Function.Injective (pairBoundary f g) := by
  intro x y hxy
  apply (regular_pair_components f g hreg).1
  exact congrArg Prod.snd hxy

theorem pair_relation_range (f g : S) :
    LinearMap.range (pairRelation f g) = Ideal.ofList [f, g] := by
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    have hf : f ∈ Ideal.ofList [f, g] := Ideal.subset_span (by simp -congrConsts)
    have hg : g ∈ Ideal.ofList [f, g] := Ideal.subset_span (by simp -congrConsts)
    change f * a + g * b ∈ Ideal.ofList [f, g]
    exact Ideal.add_mem _ (by simpa -congrConsts [mul_comm] using (Ideal.ofList [f, g]).smul_mem a hf)
      (by simpa -congrConsts [mul_comm] using (Ideal.ofList [f, g]).smul_mem b hg)
  · apply Ideal.span_le.mpr
    intro r hr
    have hr : r = f ∨ r = g := by simpa -congrConsts using hr
    rcases hr with rfl | rfl
    · exact ⟨(1, 0), by simp -congrConsts [pairRelation]⟩
    · exact ⟨(0, 1), by simp -congrConsts [pairRelation]⟩

theorem pair_relation_range_eq_quotient_kernel (f g : S) :
    LinearMap.range (pairRelation f g) = LinearMap.ker (Ideal.ofList [f, g]).mkQ := by
  rw [Submodule.ker_mkQ, pair_relation_range]

def pairToIdeal (f g : S) : (S × S) →ₗ[S] Ideal.ofList [f, g] :=
  (pairRelation f g).codRestrict (Ideal.ofList [f, g]) (fun z => by
    rw [← pair_relation_range]
    exact LinearMap.mem_range_self _ _)

theorem pairToIdeal_surjective (f g : S) : Function.Surjective (pairToIdeal f g) := by
  intro x
  obtain ⟨z, hz⟩ : ∃ z, pairRelation f g z = (x : S) := by
    apply LinearMap.mem_range.mp
    rw [pair_relation_range]
    exact x.property
  exact ⟨z, Subtype.ext hz⟩

theorem regular_pair_range_boundary_eq_kernel_toIdeal (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairToIdeal f g) := by
  simpa -congrConsts only [pairToIdeal, LinearMap.ker_codRestrict] using
    regular_pair_range_boundary_eq_kernel f g hreg

theorem ideal_subtype_range_eq_quotient_kernel (f g : S) :
    LinearMap.range (Ideal.ofList [f, g]).subtype =
      LinearMap.ker (Ideal.ofList [f, g]).mkQ := by
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

end RegularPair

variable (k : Type*) [Field k] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime]

abbrev PolynomialLocal := Localization.AtPrime Q

theorem polynomial_local_regular_pair_resolution
    (f g : PolynomialLocal k n Q)
    (hreg : RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g]) :
    Function.Injective (pairBoundary f g) ∧
    LinearMap.range (pairBoundary f g) = LinearMap.ker (pairRelation f g) ∧
    LinearMap.range (pairRelation f g) = LinearMap.ker (Ideal.ofList [f, g]).mkQ ∧
    Function.Surjective (Ideal.ofList [f, g]).mkQ :=
  ⟨regular_pair_boundary_injective f g hreg,
    regular_pair_range_boundary_eq_kernel f g hreg,
    pair_relation_range_eq_quotient_kernel f g, Submodule.mkQ_surjective _⟩

theorem polynomial_local_regular_pair_dimension_drop
    (f g : PolynomialLocal k n Q)
    (hreg : RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g]) :
    ringKrullDim (PolynomialLocal k n Q ⧸ Ideal.ofList [f, g]) + 2 =
      ringKrullDim (PolynomialLocal k n Q) := by
  simpa -congrConsts using ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [f, g] hreg

def PolynomialLocalPairUnmixednessTarget : Prop :=
  ∀ f g : PolynomialLocal k n Q,
    RingTheory.Sequence.IsRegular (PolynomialLocal k n Q) [f, g] →
    ∀ P : Ideal (PolynomialLocal k n Q),
      IsAssociatedPrime P (PolynomialLocal k n Q ⧸ Ideal.ofList [f, g]) →
        P.height = 2

end PiExponentJets.PolynomialLocalUnmixedness

end

end OAI

end Source016_013

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PairResolutionShortComplex
section Source016_014


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalUnmixedness
open CategoryTheory

variable {S : Type*} [CommRing S]

def pairQuotientShortComplex (f g : S) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk (Ideal.ofList [f, g]).subtype (Ideal.ofList [f, g]).mkQ
    (by
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero (Ideal.ofList [f, g])).mpr x.property)

def pairSyzygyShortComplex (f g : S) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk (pairBoundary f g) (pairToIdeal f g) (by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    change f * (-g * t) + g * (f * t) = 0
    ring)

theorem pairQuotientShortComplex_shortExact (f g : S) :
    (pairQuotientShortComplex f g).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact ideal_subtype_range_eq_quotient_kernel f g
  · exact (ModuleCat.mono_iff_injective _).mpr (Ideal.ofList [f, g]).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

theorem pairSyzygyShortComplex_shortExact (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) :
    (pairSyzygyShortComplex f g).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact regular_pair_range_boundary_eq_kernel_toIdeal f g hreg
  · exact (ModuleCat.mono_iff_injective _).mpr (regular_pair_boundary_injective f g hreg)
  · exact (ModuleCat.epi_iff_surjective _).mpr (pairToIdeal_surjective f g)

theorem pair_resolution_shortComplex_link (f g : S) :
    (pairSyzygyShortComplex f g).X₃ = (pairQuotientShortComplex f g).X₁ := rfl

end PiExponentJets.PolynomialLocalUnmixedness

end

end OAI

end Source016_014

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularPairExtObstruction
section Source016_015


namespace OAI

noncomputable section
universe u
namespace PiExponentJets.W18
open CategoryTheory CategoryTheory.Abelian
open PiExponentJets.PolynomialLocalUnmixedness

variable {S : Type u} [CommRing S]

theorem regular_pair_ext_zero (f g : S)
    (hreg : RingTheory.Sequence.IsRegular S [f, g]) (X : ModuleCat.{u} S)
    (h₀ : Subsingleton (Ext X (ModuleCat.of S S) 0))
    (h₁ : Subsingleton (Ext X (ModuleCat.of S S) 1))
    (h₂ : Subsingleton (Ext X (ModuleCat.of S S) 2)) :
    Subsingleton (Ext X (ModuleCat.of S (S ⧸ Ideal.ofList [f, g])) 0) := by
  exact lengthTwo_ext_zero X (pairQuotientShortComplex f g)
    (pairSyzygyShortComplex f g) (pairQuotientShortComplex_shortExact f g)
    (pairSyzygyShortComplex_shortExact f g hreg)
    (pair_resolution_shortComplex_link f g) h₀
    (PiExponentSiegelAux.W31.ext_subsingleton_of_finite_free (F := S × S) X 1 h₁) h₂

theorem regular_pair_associatedPrime_ext_obstruction [IsNoetherianRing S]
    (f g : S) (hreg : RingTheory.Sequence.IsRegular S [f, g])
    (P : Ideal S) (hP : IsAssociatedPrime P (S ⧸ Ideal.ofList [f, g])) :
    ∃ i : ℕ, i ≤ 2 ∧
      ¬ Subsingleton (Ext (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S S) i) := by
  classical
  by_contra h
  have hv (i : ℕ) (hi : i ≤ 2) :
      Subsingleton (Ext (ModuleCat.of S (S ⧸ P)) (ModuleCat.of S S) i) := by
    by_contra hv
    exact h ⟨i, hi, hv⟩
  have he := regular_pair_ext_zero f g hreg (ModuleCat.of S (S ⧸ P))
    (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide))
  exact not_isAssociatedPrime_of_ext_zero P he hP

end PiExponentJets.W18

end

end OAI

end Source016_015

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialAssociatedLocalization
section Source016_016


namespace OAI

noncomputable section
universe u
open IsLocalRing RingTheory.Sequence
namespace PiExponentSiegel.W58

section Flat
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem weaklyRegular_map_of_flat [Module.Flat R S] (rs : List R)
    (h : IsWeaklyRegular R rs) :
    IsWeaklyRegular S (rs.map (algebraMap R S)) := by
  apply (isWeaklyRegular_map_algebraMap_iff S S rs).mpr
  exact ((TensorProduct.rid R S).isWeaklyRegular_congr rs).mp
    (h.isWeaklyRegular_lTensor (M₂ := S))

theorem regular_map_of_flat_of_mem_maximalIdeal [Module.Flat R S]
    [IsLocalRing S] (rs : List R) (h : IsRegular R rs)
    (hm : ∀ r ∈ rs, algebraMap R S r ∈ maximalIdeal S) :
    IsRegular S (rs.map (algebraMap R S)) := by
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (M := S) (rs := rs.map (algebraMap R S)) ?_).mpr
  · exact weaklyRegular_map_of_flat rs h.toIsWeaklyRegular
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hm r hr

end Flat

section LocalQuotient
variable {R : Type*} [CommRing R]
variable (L : Type*) [CommRing L] [Algebra R L]
variable (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime L P] [IsLocalRing L]

omit [IsLocalRing L] in
theorem localized_ideal_eq_map (I : Ideal R) :
    I.localized' L P.primeCompl (Algebra.linearMap R L) =
      I.map (algebraMap R L) := by
  rw [Submodule.localized'_eq_span]
  rfl

def localizedIdealQuotientEquiv (I : Ideal R) :
    (L ⧸ I.localized' L P.primeCompl (Algebra.linearMap R L)) ≃ₗ[L]
      L ⧸ I.map (algebraMap R L) :=
  Submodule.quotEquivOfEq _ _ (localized_ideal_eq_map L P I)

theorem associatedPrime_quotient_atPrime (I : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ I)) :
    IsAssociatedPrime (maximalIdeal L) (L ⧸ I.map (algebraMap R L)) := by
  apply (localizedIdealQuotientEquiv L P I).isAssociatedPrime_iff.mp
  apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      P.primeCompl (I.toLocalizedQuotient' L P.primeCompl (Algebra.linearMap R L))
  change IsAssociatedPrime ((maximalIdeal L).under R) (R ⧸ I)
  rwa [IsLocalization.AtPrime.under_maximalIdeal L P]

omit [P.IsPrime] in
theorem ideal_le_of_quotient_associatedPrime (I : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ I)) : I ≤ P := by
  simpa -congrConsts only [Submodule.annihilator_top, Ideal.annihilator_quotient] using
    hP.annihilator_le

theorem regular_list_at_associatedPrime
    (rs : List R) (hreg : IsRegular R rs)
    (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList rs)) :
    IsRegular L (rs.map (algebraMap R L)) := by
  let : Module.Flat R L := IsLocalization.flat L P.primeCompl
  apply regular_map_of_flat_of_mem_maximalIdeal rs hreg
  intro r hr
  have hmem := ideal_le_of_quotient_associatedPrime P (Ideal.ofList rs) hP
    (Ideal.subset_span hr)
  change r ∈ (maximalIdeal L).under R
  rwa [IsLocalization.AtPrime.under_maximalIdeal L P]

end LocalQuotient

variable {R : Type u} [CommRing R]
variable (L : Type u) [CommRing L] [Algebra R L] [IsNoetherianRing L]
variable (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime L P]
variable [IsLocalRing L]

theorem regular_pair_localized_ext_obstruction (f g : R)
    (hreg : IsRegular R [f, g])
    (hP : IsAssociatedPrime P (R ⧸ Ideal.ofList [f, g])) :
    ∃ i : ℕ, i ≤ 2 ∧ ¬ Subsingleton
      (CategoryTheory.Abelian.Ext
        (ModuleCat.of L (L ⧸ maximalIdeal L)) (ModuleCat.of L L) i) := by
  have hr := regular_list_at_associatedPrime L P [f, g] hreg hP
  have ha := associatedPrime_quotient_atPrime L P (Ideal.ofList [f, g]) hP
  rw [Ideal.map_ofList] at ha
  simp -congrConsts only [List.map_cons, List.map_nil] at hr ha
  exact PiExponentJets.W18.regular_pair_associatedPrime_ext_obstruction
    (algebraMap R L f) (algebraMap R L g) hr (maximalIdeal L) ha

end PiExponentSiegel.W58

end

end OAI

end Source016_016

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularPrefixLocalization
section Source016_017


namespace OAI

noncomputable section
namespace PiExponentJets.W16

open RingTheory.Sequence

variable {A : Type*} [CommRing A]

theorem weaklyRegular_atPrime_mono
    (T Q : Ideal A) [T.IsPrime] [Q.IsPrime] (hQT : Q ≤ T)
    (gs : List A)
    (hreg : IsWeaklyRegular (Localization.AtPrime T)
      (gs.map (algebraMap A (Localization.AtPrime T)))) :
    IsWeaklyRegular (Localization.AtPrime Q)
      (gs.map (algebraMap A (Localization.AtPrime Q))) := by
  have hc : T.primeCompl ≤ Q.primeCompl := by
    intro a ha
    exact fun h => ha (hQT h)
  let : Algebra (Localization.AtPrime T) (Localization.AtPrime Q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe
      (Localization.AtPrime T) (Localization.AtPrime Q) T.primeCompl Q.primeCompl hc
  let : IsScalarTower A (Localization.AtPrime T) (Localization.AtPrime Q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le
      (Localization.AtPrime T) (Localization.AtPrime Q) T.primeCompl Q.primeCompl hc
  let : IsLocalization
      (Q.primeCompl.map (algebraMap A (Localization.AtPrime T)))
      (Localization.AtPrime Q) :=
    IsLocalization.isLocalization_of_submonoid_le
      (Localization.AtPrime T) (Localization.AtPrime Q) T.primeCompl Q.primeCompl hc
  let : Module.Flat (Localization.AtPrime T) (Localization.AtPrime Q) :=
    IsLocalization.flat (Localization.AtPrime Q)
      (Q.primeCompl.map (algebraMap A (Localization.AtPrime T)))
  have hh := PiExponentSiegel.W58.weaklyRegular_map_of_flat
    (S := Localization.AtPrime Q)
    (gs.map (algebraMap A (Localization.AtPrime T))) hreg
  have hmaps :
      (gs.map (algebraMap A (Localization.AtPrime T))).map
        (algebraMap (Localization.AtPrime T) (Localization.AtPrime Q)) =
      gs.map (algebraMap A (Localization.AtPrime Q)) := by
    simp -congrConsts only [List.map_map]
    congr 1
    funext a
    exact (IsScalarTower.algebraMap_apply A
      (Localization.AtPrime T) (Localization.AtPrime Q) a).symm
  rw [hmaps] at hh
  exact hh

theorem regularPrefix_quotientMul_injective
    (T Q : Ideal A) [T.IsPrime] [Q.IsPrime] (hQT : Q ≤ T)
    (gs : List A)
    (hreg : IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap A (Localization.AtPrime T))))
    (j : ℕ) (hj : j < gs.length) :
    Function.Injective
      (W28.LocalIntersection.quotientMul
        ((Ideal.ofList (gs.take j)).map (algebraMap A (Localization.AtPrime Q)))
        (algebraMap A (Localization.AtPrime Q) gs[j])) := by
  have hw := weaklyRegular_atPrime_mono T Q hQT gs hreg.toIsWeaklyRegular
  have hm := hw.regular_mod_prev j (by simpa -congrConsts only [List.length_map] using hj)
  have he :
      (Ideal.ofList ((gs.map (algebraMap A (Localization.AtPrime Q))).take j) •
        (⊤ : Submodule (Localization.AtPrime Q) (Localization.AtPrime Q))) =
      (Ideal.ofList (gs.take j)).map (algebraMap A (Localization.AtPrime Q)) := by
    change Ideal.ofList ((gs.map (algebraMap A (Localization.AtPrime Q))).take j) *
      (⊤ : Ideal (Localization.AtPrime Q)) = _
    rw [Ideal.mul_top, Ideal.map_ofList, List.map_take]
  have hm' : IsSMulRegular
      (Localization.AtPrime Q ⧸
        (Ideal.ofList ((gs.map (algebraMap A (Localization.AtPrime Q))).take j) •
          (⊤ : Submodule (Localization.AtPrime Q) (Localization.AtPrime Q))))
      (algebraMap A (Localization.AtPrime Q) gs[j]) := by
    simpa -congrConsts only [List.getElem_map] using hm
  change IsSMulRegular
    (Localization.AtPrime Q ⧸
      (Ideal.ofList (gs.take j)).map (algebraMap A (Localization.AtPrime Q)))
    (algebraMap A (Localization.AtPrime Q) gs[j])
  exact ((Submodule.quotEquivOfEq _ _ he).isSMulRegular_congr
    (algebraMap A (Localization.AtPrime Q) gs[j])).mp hm'

end PiExponentJets.W16

end

end OAI

end Source016_017

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalPrefixCutDimension
section Source017_000


namespace OAI

namespace PiExponentJets.W29

open Ideal

section LocalQuotient

variable {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]

theorem local_quotient_cut_dimension_one (I : Ideal S) (x : S)
    (hmin : IsLocalRing.maximalIdeal S ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (hinj : Function.Injective (W28.LocalIntersection.quotientMul I x)) :
    ringKrullDim (S ⧸ I) = 1 := by
  have hImax : I ≤ IsLocalRing.maximalIdeal S := le_sup_left.trans hmin.1.2
  have hIne : I ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt hImax (IsLocalRing.maximalIdeal.isMaximal S).lt_top)
  let : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  let : IsLocalRing (S ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmap : (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I) =
      IsLocalRing.maximalIdeal (S ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  have hu : ringKrullDim (S ⧸ I) ≤ 1 := by
    have hheight := Ideal.map_height_le_one_of_mem_minimalPrimes hmin
    rw [hmap] at hheight
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr hheight
  let xb : S ⧸ I := Ideal.Quotient.mk I x
  have hx : x ∈ IsLocalRing.maximalIdeal S :=
    hmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span (by simp -congrConsts)))
  have hxb : xb ∈ IsLocalRing.maximalIdeal (S ⧸ I) := by
    rw [← hmap]
    exact Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hx
  have hreg : IsSMulRegular (S ⧸ I) xb := by
    intro y z hyz
    change xb * y = xb * z at hyz
    apply hinj
    change x • y = x • z
    simpa -congrConsts only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hyz
  have hspan : (Ideal.span {xb} : Ideal (S ⧸ I)) ≤
      IsLocalRing.maximalIdeal (S ⧸ I) := (Ideal.span_singleton_le_iff_mem _).mpr hxb
  have hspanne : (Ideal.span {xb} : Ideal (S ⧸ I)) ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt hspan (IsLocalRing.maximalIdeal.isMaximal (S ⧸ I)).lt_top)
  let : Nontrivial ((S ⧸ I) ⧸ Ideal.span {xb}) :=
    Ideal.Quotient.nontrivial_iff.mpr hspanne
  have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hxb
  have hl : 1 ≤ ringKrullDim (S ⧸ I) := by
    rw [← hdrop]
    simpa -congrConsts only [zero_add, add_zero, add_comm] using add_le_add_right
      (ringKrullDim_nonneg_of_nontrivial (R := (S ⧸ I) ⧸ Ideal.span {xb}))
      (1 : WithBot ℕ∞)
  exact le_antisymm hu hl

end LocalQuotient

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

theorem regularPrefix_local_cut_dimension_one
    (T Q : Ideal A) [T.IsPrime] [Q.IsPrime] (hQT : Q ≤ T)
    (gs : List A)
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap A (Localization.AtPrime T))))
    (j : ℕ) (hj : j < gs.length)
    (hQ : Q ∈ (Ideal.ofList (gs.take j) ⊔ Ideal.span {gs[j]}).minimalPrimes) :
    ringKrullDim (Localization.AtPrime Q ⧸
      (Ideal.ofList (gs.take j)).map (algebraMap A (Localization.AtPrime Q))) = 1 := by
  let μ := algebraMap A (Localization.AtPrime Q)
  have hmin : IsLocalRing.maximalIdeal (Localization.AtPrime Q) ∈
      (((Ideal.ofList (gs.take j)).map μ) ⊔ Ideal.span {μ gs[j]}).minimalPrimes := by
    have hloc : IsLocalRing.maximalIdeal (Localization.AtPrime Q) ∈
        ((Ideal.ofList (gs.take j) ⊔ Ideal.span {gs[j]}).map μ).minimalPrimes := by
      rw [IsLocalization.minimalPrimes_map Q.primeCompl (Localization.AtPrime Q)]
      simpa -congrConsts only [Set.mem_preimage, Localization.AtPrime.under_maximalIdeal] using hQ
    simpa -congrConsts only [Ideal.map_sup, Ideal.map_span, Set.image_singleton] using hloc
  exact local_quotient_cut_dimension_one _ _ hmin
    (W16.regularPrefix_quotientMul_injective T Q hQT gs hreg j hj)

end PiExponentJets.W29

end OAI

end Source017_000

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousSections
section Source017_001


namespace OAI

namespace PiExponentJets.W64

variable {k σ : Type*} [Field k] [Finite σ]

private theorem opPacked_Source017_001_finite_exponents_of_degree (n : ℕ) :
    {d : σ →₀ ℕ | d.degree = n}.Finite :=
  (Finsupp.finite_of_degree_le n).subset (fun _ h => le_of_eq h)

noncomputable instance homogeneousSection_finite (n : ℕ) :
    Module.Finite k (MvPolynomial.homogeneousSubmodule σ k n) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let : Fintype {d : σ →₀ ℕ | d.degree = n} :=
    (opPacked_Source017_001_finite_exponents_of_degree n).fintype
  exact Module.Finite.equiv
    (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
      {d : σ →₀ ℕ | d.degree = n}).symm

theorem homogeneousSection_finrank (n : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule σ k n) =
      Nat.card {d : σ →₀ ℕ | d.degree = n} := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let : Fintype {d : σ →₀ ℕ | d.degree = n} :=
    (opPacked_Source017_001_finite_exponents_of_degree n).fintype
  calc
    _ = Module.finrank k ({d : σ →₀ ℕ | d.degree = n} →₀ k) :=
      (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
        {d : σ →₀ ℕ | d.degree = n}).finrank_eq
    _ = Nat.card {d : σ →₀ ℕ | d.degree = n} := by
      simp -congrConsts only [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

noncomputable def homogeneousMultiply {d : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (n : ℕ) :
    MvPolynomial.homogeneousSubmodule σ k n →ₗ[k]
      MvPolynomial.homogeneousSubmodule σ k (n + d) where
  toFun x := ⟨x.1 * f, x.2.mul hf⟩
  map_add' x y := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' c x := by apply Subtype.ext; exact smul_mul_assoc _ _ _

omit [Finite σ] in
theorem homogeneousMultiply_injective {d : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (n : ℕ) :
    Function.Injective (homogeneousMultiply f hf n) := by
  intro x y h
  apply Subtype.ext
  exact mul_right_cancel₀ hf0 (congrArg Subtype.val h)

theorem homogeneousCokernel_finrank_add {d : ℕ} (f : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (n : ℕ) :
    Module.finrank k
        (MvPolynomial.homogeneousSubmodule σ k (n + d) ⧸
          LinearMap.range (homogeneousMultiply f hf n)) +
      Module.finrank k (MvPolynomial.homogeneousSubmodule σ k n) =
      Module.finrank k (MvPolynomial.homogeneousSubmodule σ k (n + d)) := by
  have hi := homogeneousMultiply_injective f hf hf0 n
  simpa -congrConsts only [LinearMap.finrank_range_of_inj hi] using
    (LinearMap.range (homogeneousMultiply f hf n)).finrank_quotient_add_finrank

end PiExponentJets.W64

end OAI

end Source017_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientSections
section Source017_002


namespace OAI

namespace PiExponentJets.W64

variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def quotientSection (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule σ k n).map (Ideal.Quotient.mkₐ k I).toLinearMap

noncomputable instance quotientSection_finite (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Module.Finite k (quotientSection I n) := by
  unfold quotientSection
  infer_instance

noncomputable def quotientSectionMultiply (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    quotientSection I n →ₗ[k] quotientSection I (n + d) where
  toFun x := ⟨x.1 * Ideal.Quotient.mk I f, by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    apply Submodule.mem_map.mpr
    refine ⟨p * f, hp.mul hf, ?_⟩
    change Ideal.Quotient.mk I (p * f) = x.1 * Ideal.Quotient.mk I f
    rw [map_mul]
    exact congrArg (fun y => y * Ideal.Quotient.mk I f) hpx⟩
  map_add' x y := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' c x := by apply Subtype.ext; exact smul_mul_assoc _ _ _

omit [Finite σ] in
theorem quotientSectionMultiply_injective (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) (n : ℕ) :
    Function.Injective (quotientSectionMultiply I f hf n) := by
  intro x y h
  apply Subtype.ext
  exact hreg (congrArg Subtype.val h)

theorem quotientSectionCokernel_finrank_add (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) (n : ℕ) :
    Module.finrank k
        (quotientSection I (n + d) ⧸
          LinearMap.range (quotientSectionMultiply I f hf n)) +
      Module.finrank k (quotientSection I n) =
      Module.finrank k (quotientSection I (n + d)) := by
  have hi := quotientSectionMultiply_injective I f hf hreg n
  simpa -congrConsts only [LinearMap.finrank_range_of_inj hi] using
    (LinearMap.range (quotientSectionMultiply I f hf n)).finrank_quotient_add_finrank

end PiExponentJets.W64

end OAI

end Source017_002

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertDegree
section Source017_003


namespace OAI

namespace PiExponentJets.W27

open scoped BigOperators
open Filter Polynomial
open PiExponentJets.W64

variable {k σ : Type*} [Field k] [Fintype σ]

theorem prime_quotientSection_finrank_pos
    (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime]
    (i : σ) (hi : MvPolynomial.X i ∉ P) (n : ℕ) :
    0 < Module.finrank k (quotientSection P n) := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  let x : quotientSection P n :=
    ⟨Ideal.Quotient.mk P (MvPolynomial.X i ^ n),
      Submodule.mem_map.mpr ⟨MvPolynomial.X i ^ n,
        MvPolynomial.isHomogeneous_X_pow i n, rfl⟩⟩
  refine ⟨x, ?_⟩
  intro hx
  have hx' : Ideal.Quotient.mk P (MvPolynomial.X i ^ n) = 0 :=
    congrArg Subtype.val hx
  exact hi (hP.mem_of_pow_mem n (Ideal.Quotient.eq_zero_iff_mem.mp hx'))

theorem polynomial_leadingCoeff_nonneg_of_eventually_nonneg
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → 0 ≤ p.eval (n : ℚ)) :
    0 ≤ p.leadingCoeff := by
  by_cases hd : p.natDegree = 0
  · have he : p = Polynomial.C p.leadingCoeff := by
      simpa -congrConsts [Polynomial.leadingCoeff, hd] using Polynomial.eq_C_of_natDegree_eq_zero hd
    have hconst := hp N le_rfl
    rw [he, Polynomial.eval_C] at hconst
    exact hconst
  · by_contra hneg
    have hneg' : p.leadingCoeff < 0 := lt_of_not_ge hneg
    have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have ht : Tendsto (fun n : ℕ => p.eval (n : ℚ)) atTop atBot :=
      (p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg'.le).comp
        tendsto_natCast_atTop_atTop
    obtain ⟨n, hnN, hn⟩ := ((eventually_ge_atTop N).and
      (ht.eventually_lt_atBot 0)).exists
    exact (not_lt_of_ge (hp n hnN)) hn

theorem polynomial_leadingCoeff_pos_of_eventually_pos
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → 0 < p.eval (n : ℚ)) :
    0 < p.leadingCoeff := by
  have hn := polynomial_leadingCoeff_nonneg_of_eventually_nonneg p N
    (fun n hn => (hp n hn).le)
  have hp0 : p ≠ 0 := by
    intro h
    simpa -congrConsts [h] using hp N le_rfl
  exact lt_of_le_of_ne hn (Polynomial.leadingCoeff_ne_zero.mpr hp0).symm

theorem factorial_leadingCoeff_is_integer
    (p : Polynomial ℚ) (values : ℕ → ℕ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = (values n : ℚ)) :
    ∃ z : ℤ, (z : ℚ) = p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  let d := p.natDegree
  let z : ℤ := ∑ j ∈ Finset.range (d + 1),
    ((-1 : ℤ) ^ (d-j) * (d.choose j : ℤ)) * (values (N+j) : ℤ)
  refine ⟨z, ?_⟩
  have hd := congrFun p.fwdDiff_iter_degree_eq_factorial (N : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at hd
  have he (j : ℕ) : p.eval ((N : ℚ) + j • (1 : ℚ)) = (values (N+j) : ℚ) := by
    simpa -congrConsts using hp (N+j) (Nat.le_add_right N j)
  simp -congrConsts only [he] at hd
  simpa -congrConsts [z, d, Int.cast_sum, Int.cast_mul, Int.cast_pow, zsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul] using hd

theorem eventual_hilbert_degree_ge_one
    (p : Polynomial ℚ) (values : ℕ → ℕ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = (values n : ℚ))
    (hv : ∀ n : ℕ, N ≤ n → 0 < values n) :
    1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  have hl := polynomial_leadingCoeff_pos_of_eventually_pos p N (by
    intro n hn
    rw [hp n hn]
    exact_mod_cast hv n hn)
  have hpos : 0 < p.leadingCoeff * (p.natDegree.factorial : ℚ) :=
    mul_pos hl (by exact_mod_cast Nat.factorial_pos p.natDegree)
  obtain ⟨z, hz⟩ := factorial_leadingCoeff_is_integer p values N hp
  have hzpos : 0 < z := by exact_mod_cast (hz.symm ▸ hpos)
  have hzge : (1 : ℤ) ≤ z := by omega
  rw [← hz]
  exact_mod_cast hzge

theorem prime_eventual_hilbert_degree_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ)) :
    1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) :=
  eventual_hilbert_degree_ge_one p _ N hp
    (fun n _ => prime_quotientSection_finrank_pos P i hi n)

theorem prime_eventual_hilbert_coefficient_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N d : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ))
    (hd : p.natDegree = d) :
    1 ≤ p.coeff d * (d.factorial : ℚ) := by
  simpa -congrConsts [Polynomial.leadingCoeff, hd] using
    prime_eventual_hilbert_degree_ge_one P i hi p N hp

end PiExponentJets.W27

end OAI

end Source017_003

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertGrowthComparison
section Source017_004


namespace OAI

namespace PiExponentJets.W24

open Polynomial

theorem natDegree_le_of_eventual_polynomial_le (p q : Polynomial ℚ)
    (hp : 0 < p.leadingCoeff) (N : ℕ)
    (hle : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) ≤ q.eval (n : ℚ)) :
    p.natDegree ≤ q.natDegree := by
  by_contra hn
  have hdeg : q.degree < p.degree := degree_lt_degree (Nat.lt_of_not_ge hn)
  have hnonneg := W27.polynomial_leadingCoeff_nonneg_of_eventually_nonneg
    (q - p) N (fun n hn => by simpa -congrConsts only [eval_sub] using sub_nonneg.mpr (hle n hn))
  rw [leadingCoeff_sub_of_degree_lt' hdeg] at hnonneg
  exact (not_le_of_gt hp) (neg_nonneg.mp hnonneg)

theorem natDegree_affine_comp_le (p : Polynomial ℚ) (a b : ℚ) :
    (p.comp (C a * X + C b)).natDegree ≤ p.natDegree := by
  have ha : (C a * X + C b : Polynomial ℚ).natDegree ≤ 1 := by
    rw [natDegree_add_C]
    simpa -congrConsts only [natDegree_X] using natDegree_C_mul_le a (X : Polynomial ℚ)
  exact (natDegree_comp_le).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_one _))

theorem natDegree_eq_of_polynomial_growth_bounds
    (q lower upper : Polynomial ℚ) (d : ℕ)
    (hql : 0 < q.leadingCoeff) (hll : 0 < lower.leadingCoeff)
    (hld : lower.natDegree = d) (hud : upper.natDegree ≤ d)
    (a b c e : ℚ) (N : ℕ)
    (hlo : ∀ n : ℕ, N ≤ n → lower.eval (n : ℚ) ≤ q.eval (a * n + b))
    (hup : ∀ n : ℕ, N ≤ n → q.eval (n : ℚ) ≤ upper.eval (c * n + e)) :
    q.natDegree = d := by
  have hlow : lower.natDegree ≤ (q.comp (C a * X + C b)).natDegree :=
    natDegree_le_of_eventual_polynomial_le lower _ hll N (by
      simpa -congrConsts only [eval_comp, eval_add, eval_mul, eval_C, eval_X] using hlo)
  have hupp : q.natDegree ≤ (upper.comp (C c * X + C e)).natDegree :=
    natDegree_le_of_eventual_polynomial_le q _ hql N (by
      simpa -congrConsts only [eval_comp, eval_add, eval_mul, eval_C, eval_X] using hup)
  exact le_antisymm
    (hupp.trans ((natDegree_affine_comp_le upper c e).trans hud))
    (hld ▸ hlow.trans (natDegree_affine_comp_le q a b))

end PiExponentJets.W24

end OAI

end Source017_004

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousIdealStep
section Source017_005


namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

theorem homogeneous_mem_step_decomposition
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d n : ℕ} (f p : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous (n + d))
    (hmem : p ∈ Ideal.span {f} ⊔ I) :
    ∃ a : MvPolynomial σ k, a.IsHomogeneous n ∧ p - a * f ∈ I := by
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hmem
  let aₙ := DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) a n
  refine ⟨aₙ.1, aₙ.2, ?_⟩
  have hproj := congrArg
    (GradedRing.proj (MvPolynomial.homogeneousSubmodule σ k) (n + d)) hab
  rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply,
    GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_add_of_right_mem
      (MvPolynomial.homogeneousSubmodule σ k) hf,
    DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ k) hp] at hproj
  have hb' := (Ideal.IsHomogeneous.mem_iff
    (MvPolynomial.homogeneousSubmodule σ k) hI).mp hb (n + d)
  have heq : p - aₙ.1 * f =
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) b (n + d) :
        MvPolynomial σ k) := by
    apply sub_eq_iff_eq_add.mpr
    simpa -congrConsts only [aₙ, add_comm] using hproj.symm
  rw [heq]
  exact hb'

theorem homogeneous_mem_step_of_degree_lt
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d n : ℕ} (f p : MvPolynomial σ k)
    (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous n) (hnd : n < d)
    (hmem : p ∈ Ideal.span {f} ⊔ I) : p ∈ I := by
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hmem
  have hproj := congrArg
    (GradedRing.proj (MvPolynomial.homogeneousSubmodule σ k) n) hab
  rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply,
    GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_of_right_mem_of_not_le
      (MvPolynomial.homogeneousSubmodule σ k) hf (Nat.not_le_of_lt hnd),
    zero_add,
    DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ k) hp] at hproj
  rw [← hproj]
  exact (Ideal.IsHomogeneous.mem_iff
    (MvPolynomial.homogeneousSubmodule σ k) hI).mp hb n

end PiExponentJets.W64

end OAI

end Source017_005

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularHilbertStep
section Source017_006


namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

noncomputable def quotientSectionFactor (I J : Ideal (MvPolynomial σ k))
    (hIJ : I ≤ J) (n : ℕ) : quotientSection I n →ₗ[k] quotientSection J n where
  toFun x := ⟨Ideal.Quotient.factorₐ k hIJ x.1, by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    apply Submodule.mem_map.mpr
    refine ⟨p, hp, ?_⟩
    exact congrArg (Ideal.Quotient.factorₐ k hIJ) hpx⟩
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c x := by apply Subtype.ext; exact map_smul _ _ _

theorem quotientSectionFactor_surjective (I J : Ideal (MvPolynomial σ k))
    (hIJ : I ≤ J) (n : ℕ) :
    Function.Surjective (quotientSectionFactor I J hIJ n) := by
  intro y
  obtain ⟨p, hp, hpy⟩ := Submodule.mem_map.mp y.2
  refine ⟨⟨Ideal.Quotient.mk I p, Submodule.mem_map.mpr ⟨p, hp, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact hpy

theorem quotientSectionFactor_ker_eq (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    LinearMap.ker (quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right (n+d)) =
      LinearMap.range (quotientSectionMultiply I f hf n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    have hz : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) p = 0 := by
      have hxv := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (Ideal.Quotient.factorₐ k le_sup_right) x.1 = 0 at hxv
      change (Ideal.Quotient.factorₐ k le_sup_right) (Ideal.Quotient.mk I p) = 0
      rw [hpx]
      exact hxv
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨a, ha, hpa⟩ := homogeneous_mem_step_decomposition I hI f p hf hp hmem
    apply LinearMap.mem_range.mpr
    refine ⟨⟨Ideal.Quotient.mk I a, Submodule.mem_map.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk I a * Ideal.Quotient.mk I f = x.1
    rw [← map_mul]
    have he : Ideal.Quotient.mk I (p - a * f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hpa
    rw [map_sub, sub_eq_zero] at he
    exact he.symm.trans hpx
  · intro hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (Ideal.Quotient.factorₐ k le_sup_right)
      (y.1 * Ideal.Quotient.mk I f) = 0
    rw [map_mul]
    change (Ideal.Quotient.factorₐ k le_sup_right) y.1 *
      Ideal.Quotient.mk (Ideal.span {f} ⊔ I) f = 0
    have hf0 : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) f = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hinc : Ideal.span {f} ≤ Ideal.span {f} ⊔ I := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    rw [hf0, mul_zero]

theorem regular_hilbert_step [Finite σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) (n : ℕ) :
    Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) (n+d)) +
      Module.finrank k (quotientSection I n) =
      Module.finrank k (quotientSection I (n+d)) := by
  have hd := quotientSectionCokernel_finrank_add I f hf hreg n
  rw [← quotientSectionFactor_ker_eq I hI f hf n] at hd
  let e := (quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right (n+d)).quotKerEquivOfSurjective
      (quotientSectionFactor_surjective I (Ideal.span {f} ⊔ I) le_sup_right (n+d))
  rw [e.finrank_eq] at hd
  exact hd

theorem hilbert_step_of_degree_lt (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d n : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (hnd : n < d) :
    Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) =
      Module.finrank k (quotientSection I n) := by
  let φ := quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right n
  have hinj : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
    change Ideal.Quotient.mk I p = x.1 at hpx
    have hz : Ideal.Quotient.mk (Ideal.span {f} ⊔ I) p = 0 := by
      have hxv := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (Ideal.Quotient.factorₐ k le_sup_right) x.1 = 0 at hxv
      change (Ideal.Quotient.factorₐ k le_sup_right) (Ideal.Quotient.mk I p) = 0
      rw [hpx]
      exact hxv
    have hpI := homogeneous_mem_step_of_degree_lt I hI f p hf hp hnd
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    apply Subtype.ext
    change x.1 = 0
    rw [← hpx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpI
  exact (LinearEquiv.ofBijective φ
    ⟨hinj, quotientSectionFactor_surjective I (Ideal.span {f} ⊔ I) le_sup_right n⟩).finrank_eq.symm

end PiExponentJets.W64

end OAI

end Source017_006

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RegularPrefixes
section Source017_007


namespace OAI

namespace PiExponentSiegel.W20

section Ring

variable {R : Type*} [CommRing R]

theorem prefixIdeal_succ (rs : List R) (i : Fin rs.length) :
    Ideal.ofList (rs.take (i.val + 1)) =
      Ideal.span {rs[i]} ⊔ Ideal.ofList (rs.take i.val) := by
  rw [List.take_succ_eq_append_getElem i.isLt, Ideal.ofList_append,
    Ideal.ofList_singleton, sup_comm]
  simp -congrConsts only [Fin.getElem_fin]

theorem regular_next_mod_prefix (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (i : Fin rs.length) :
    IsRightRegular (Ideal.Quotient.mk (Ideal.ofList (rs.take i.val)) rs[i]) := by
  have hsmul := hreg.toIsWeaklyRegular.regular_mod_prev i.val i.isLt
  have htop : (Ideal.ofList (rs.take i.val) • (⊤ : Submodule R R)) =
      Ideal.ofList (rs.take i.val) := by
    exact (Ideal.ofList (rs.take i.val)).mul_top
  rw [htop] at hsmul
  intro x y hxy
  apply hsmul
  simpa -congrConsts only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm,
    Fin.getElem_fin] using hxy

theorem prefixIdeal_zero (rs : List R) : Ideal.ofList (rs.take 0) = ⊥ := by
  simp -congrConsts

theorem prefixIdeal_length (rs : List R) :
    Ideal.ofList (rs.take rs.length) = Ideal.ofList rs := by
  simp -congrConsts

end Ring

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem prefixIdeal_homogeneous
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i)) (n : ℕ) :
    (Ideal.ofList (rs.take n)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by
  apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ k)
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hf)
  exact ⟨degrees ⟨i, hi⟩, hhom ⟨i, hi⟩⟩

theorem regular_prefix_hilbert_recurrence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (i : Fin rs.length) (n : ℕ) :
    Module.finrank k
        (PiExponentJets.W64.quotientSection
          (Ideal.ofList (rs.take (i.val + 1))) (n + degrees i)) +
      Module.finrank k
        (PiExponentJets.W64.quotientSection (Ideal.ofList (rs.take i.val)) n) =
      Module.finrank k
        (PiExponentJets.W64.quotientSection
          (Ideal.ofList (rs.take i.val)) (n + degrees i)) := by
  rw [prefixIdeal_succ rs i]
  exact PiExponentJets.W64.regular_hilbert_step
    (Ideal.ofList (rs.take i.val))
    (prefixIdeal_homogeneous rs degrees hhom i.val)
    rs[i] (hhom i) (regular_next_mod_prefix rs hreg i) n

end PiExponentSiegel.W20

end OAI

end Source017_007

-- Source: OAI.NumberTheory.PiExponent.Analysis.HilbertSeries
section Source017_008


namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def sectionHilbertSeries (I : Ideal (MvPolynomial σ k)) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (Module.finrank k (quotientSection I n) : ℤ))

omit [Finite σ] in
@[simp] theorem coeff_sectionHilbertSeries (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    PowerSeries.coeff n (sectionHilbertSeries I) =
      (Module.finrank k (quotientSection I n) : ℤ) :=
  PowerSeries.coeff_mk _ _

theorem sectionHilbertSeries_regular_step (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f)) :
    sectionHilbertSeries (Ideal.span {f} ⊔ I) =
      (1 - PowerSeries.X ^ d) * sectionHilbertSeries I := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp -congrConsts only [coeff_sectionHilbertSeries]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    have h := regular_hilbert_step I hI f hf hreg (n-d)
    rw [Nat.sub_add_cancel hdn] at h
    apply eq_sub_of_add_eq
    exact_mod_cast h
  · rw [if_neg hdn, sub_zero]
    exact congrArg (fun m : ℕ => (m : ℤ))
      (hilbert_step_of_degree_lt I hI f hf (Nat.lt_of_not_ge hdn))

end PiExponentJets.W64

end OAI

end Source017_008

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HilbertPolynomialBase
section Source017_009


namespace OAI

namespace PiExponentJets.W64

variable {σ : Type*}

noncomputable def exponentDegreeEquivSym (n : ℕ) :
    {d : σ →₀ ℕ | d.degree = n} ≃ Sym σ n := by
  classical
  exact
    { toFun := fun d => ⟨d.1.toMultiset, by
        rw [Finsupp.card_toMultiset]
        exact d.2⟩
      invFun := fun m => ⟨Multiset.toFinsupp m.1, by
        have hc := Finsupp.card_toMultiset (Multiset.toFinsupp m.1)
        rw [Multiset.toFinsupp_toMultiset] at hc
        change (Multiset.toFinsupp m.1).degree = n
        exact hc.symm.trans m.2⟩
      left_inv := fun d => Subtype.ext (Multiset.toFinsupp.apply_symm_apply d.1)
      right_inv := fun m => Subtype.ext (Multiset.toFinsupp.symm_apply_apply m.1) }

theorem card_exponents_degree [Fintype σ] (n : ℕ) :
    Nat.card {d : σ →₀ ℕ | d.degree = n} = (Fintype.card σ).multichoose n := by
  classical
  rw [Nat.card_congr (exponentDegreeEquivSym n), Nat.card_eq_fintype_card]
  exact Sym.card_sym_eq_multichoose σ n

variable {k : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem quotientSection_bot_finrank (n : ℕ) :
    Module.finrank k (quotientSection (⊥ : Ideal (MvPolynomial σ k)) n) =
      Module.finrank k (MvPolynomial.homogeneousSubmodule σ k n) := by
  let e := LinearEquiv.ofBijective
    (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial σ k))).toLinearMap
    ((Ideal.Quotient.mk_bijective_iff_eq_bot (⊥ : Ideal (MvPolynomial σ k))).mpr rfl)
  exact e.finrank_map_eq (MvPolynomial.homogeneousSubmodule σ k n)

theorem quotientSection_bot_finrank_multichoose [Fintype σ] (n : ℕ) :
    Module.finrank k (quotientSection (⊥ : Ideal (MvPolynomial σ k)) n) =
      (Fintype.card σ).multichoose n := by
  rw [quotientSection_bot_finrank, homogeneousSection_finrank, card_exponents_degree]

theorem sectionHilbertSeries_bot [Fintype σ] (hσ : 0 < Fintype.card σ) :
    sectionHilbertSeries (⊥ : Ideal (MvPolynomial σ k)) =
      (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ (Fintype.card σ) hσ]
  ext n
  rw [coeff_sectionHilbertSeries, PowerSeries.coeff_mk,
    quotientSection_bot_finrank_multichoose, Nat.multichoose_eq]
  congr 1
  have hs : Fintype.card σ + n - 1 = (Fintype.card σ - 1) + n := by omega
  rw [hs]
  exact Nat.choose_symm_add.symm

end PiExponentJets.W64

end OAI

end Source017_009

-- Source: OAI.NumberTheory.PiExponent.Analysis.RegularSequenceSeries
section Source017_010


namespace OAI

namespace PiExponentJets.W64

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def degreeAt {m : ℕ} (degrees : Fin m → ℕ) (i : ℕ) : ℕ :=
  if hi : i < m then degrees ⟨i, hi⟩ else 0

theorem regular_prefix_series
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (n : ℕ) (hn : n ≤ rs.length) :
    sectionHilbertSeries (Ideal.ofList (rs.take n)) =
      (∏ i ∈ Finset.range n, (1 - PowerSeries.X ^ degreeAt degrees i)) *
        sectionHilbertSeries (⊥ : Ideal (MvPolynomial σ k)) := by
  induction n with
  | zero => simp -congrConsts
  | succ n ih =>
    have hlt : n < rs.length := hn
    have hn' : n ≤ rs.length := Nat.le_of_lt hlt
    rw [PiExponentSiegel.W20.prefixIdeal_succ rs ⟨n, hlt⟩]
    simp -congrConsts only [Fin.getElem_fin]
    have hh : (rs[n]'hlt).IsHomogeneous (degrees ⟨n, hlt⟩) := by
      simpa -congrConsts only [Fin.getElem_fin] using hhom ⟨n, hlt⟩
    have hr : IsRightRegular (Ideal.Quotient.mk (Ideal.ofList (rs.take n)) (rs[n]'hlt)) := by
      simpa -congrConsts only [Fin.getElem_fin] using
        PiExponentSiegel.W20.regular_next_mod_prefix rs hreg ⟨n, hlt⟩
    rw [sectionHilbertSeries_regular_step _
      (PiExponentSiegel.W20.prefixIdeal_homogeneous rs degrees hhom n)
      (rs[n]'hlt) hh hr]
    rw [ih hn', Finset.prod_range_succ]
    simp -congrConsts only [degreeAt, dif_pos hlt]
    ac_rfl

theorem degree_factors_mul_invOneSubPow (D : ℕ → ℕ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ D i)) *
      (PowerSeries.invOneSubPow ℤ m).val =
      ∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i),
        (PowerSeries.X : PowerSeries ℤ) ^ j := by
  have hfactor :
      (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ D i)) =
        (∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i),
          (PowerSeries.X : PowerSeries ℤ) ^ j) * (1 - PowerSeries.X) ^ m := by
    simp_rw [← geom_sum_mul_neg]
    rw [Finset.prod_mul_distrib]
    simp -congrConsts
  rw [hfactor, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  rw [(PowerSeries.invOneSubPow ℤ m).inv_val, mul_one]

theorem regular_sequence_series_geometric [Fintype σ]
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length = Fintype.card σ) :
    sectionHilbertSeries (Ideal.ofList rs) =
      ∏ i ∈ Finset.range rs.length, ∑ j ∈ Finset.range (degreeAt degrees i),
        (PowerSeries.X : PowerSeries ℤ) ^ j := by
  have h := regular_prefix_series rs degrees hhom hreg rs.length le_rfl
  simp -congrConsts only [List.take_length] at h
  rw [h, sectionHilbertSeries_bot hσ, ← hlen]
  exact degree_factors_mul_invOneSubPow (degreeAt degrees) rs.length

end PiExponentJets.W64

end OAI

end Source017_010

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CompleteIntersectionHilbert
section Source017_011


namespace OAI

namespace PiExponentJets.W64

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def degreePolynomial (D : ℕ → ℕ) (m : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i), (Polynomial.X : Polynomial ℤ) ^ j

theorem degreePolynomial_eval_one (D : ℕ → ℕ) (m : ℕ) :
    (degreePolynomial D m).eval 1 = ∏ i ∈ Finset.range m, (D i : ℤ) := by
  simp -congrConsts [degreePolynomial, Polynomial.eval_prod, Polynomial.eval_finsetSum]

variable {k σ : Type*} [Field k] [Fintype σ]

theorem regular_sequence_series_polynomial
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length = Fintype.card σ) :
    sectionHilbertSeries (Ideal.ofList rs) =
      ((degreePolynomial (degreeAt degrees) rs.length) : PowerSeries ℤ) := by
  rw [regular_sequence_series_geometric hσ rs degrees hhom hreg hlen]
  change _ = (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ)
    (∏ i ∈ Finset.range rs.length, ∑ j ∈ Finset.range (degreeAt degrees i),
      (Polynomial.X : Polynomial ℤ) ^ j)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_pow]
  simp -congrConsts only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

theorem regular_sequence_section_dimension_coeff
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length = Fintype.card σ) (n : ℕ) :
    (Module.finrank k (quotientSection (Ideal.ofList rs) n) : ℤ) =
      (degreePolynomial (degreeAt degrees) rs.length).coeff n := by
  have h := congrArg (PowerSeries.coeff n)
    (regular_sequence_series_polynomial hσ rs degrees hhom hreg hlen)
  simpa -congrConsts only [coeff_sectionHilbertSeries, Polynomial.coeff_coe] using h

theorem regular_sequence_section_dimension_eq_zero
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length = Fintype.card σ) (n : ℕ)
    (hn : n ∉ (degreePolynomial (degreeAt degrees) rs.length).support) :
    Module.finrank k (quotientSection (Ideal.ofList rs) n) = 0 := by
  have h := regular_sequence_section_dimension_coeff hσ rs degrees hhom hreg hlen n
  have hz : (degreePolynomial (degreeAt degrees) rs.length).coeff n = 0 := by
    simpa -congrConsts only [Polynomial.mem_support_iff, not_not] using hn
  rw [hz] at h
  exact_mod_cast h

theorem regular_sequence_section_dimension_sum
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length = Fintype.card σ) :
    (∑ n ∈ (degreePolynomial (degreeAt degrees) rs.length).support,
      Module.finrank k (quotientSection (Ideal.ofList rs) n)) =
      ∏ i ∈ Finset.range rs.length, degreeAt degrees i := by
  have h :
      (∑ n ∈ (degreePolynomial (degreeAt degrees) rs.length).support,
        (Module.finrank k (quotientSection (Ideal.ofList rs) n) : ℤ)) =
        ∏ i ∈ Finset.range rs.length, (degreeAt degrees i : ℤ) := by
    calc
      _ = ∑ n ∈ (degreePolynomial (degreeAt degrees) rs.length).support,
          (degreePolynomial (degreeAt degrees) rs.length).coeff n := by
        apply Finset.sum_congr rfl
        intro n _
        exact regular_sequence_section_dimension_coeff hσ rs degrees hhom hreg hlen n
      _ = (degreePolynomial (degreeAt degrees) rs.length).eval 1 := by
        simp -congrConsts [Polynomial.eval_eq_sum, Polynomial.sum]
      _ = _ := degreePolynomial_eval_one _ _
  exact_mod_cast h

theorem regular_sequence_section_dimension_sum_le
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length = Fintype.card σ) (D : ℕ)
    (hD : ∀ i, degrees i ≤ D) :
    (∑ n ∈ (degreePolynomial (degreeAt degrees) rs.length).support,
      Module.finrank k (quotientSection (Ideal.ofList rs) n)) ≤ D ^ rs.length := by
  rw [regular_sequence_section_dimension_sum hσ rs degrees hhom hreg hlen]
  calc
    _ ≤ ∏ _i ∈ Finset.range rs.length, D := by
      apply Finset.prod_le_prod'
      intro i hi
      simpa -congrConsts only [degreeAt, dif_pos (Finset.mem_range.mp hi)] using
        hD ⟨i, Finset.mem_range.mp hi⟩
    _ = _ := by simp -congrConsts

end PiExponentJets.W64

end OAI

end Source017_011

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PositiveDimensionalHilbert
section Source017_012


namespace OAI

namespace PiExponentJets.W64

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem regular_sequence_series_general
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    sectionHilbertSeries (Ideal.ofList rs) =
      (∏ i ∈ Finset.range rs.length, (1 - PowerSeries.X ^ degreeAt degrees i)) *
        (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  have h := regular_prefix_series rs degrees hhom hreg rs.length le_rfl
  simp -congrConsts only [List.take_length] at h
  rwa [sectionHilbertSeries_bot hσ] at h

theorem degreePolynomial_coe (D : ℕ → ℕ) (m : ℕ) :
    ((degreePolynomial D m) : PowerSeries ℤ) =
      ∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i),
        (PowerSeries.X : PowerSeries ℤ) ^ j := by
  change (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ)
    (∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (D i),
      (Polynomial.X : Polynomial ℤ) ^ j) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_pow]
  simp -congrConsts only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

theorem regular_sequence_series_residual
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length ≤ Fintype.card σ) :
    sectionHilbertSeries (Ideal.ofList rs) =
      ((degreePolynomial (degreeAt degrees) rs.length) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (Fintype.card σ - rs.length)).val := by
  rw [regular_sequence_series_general hσ rs degrees hhom hreg]
  have hn : Fintype.card σ = rs.length + (Fintype.card σ - rs.length) :=
    (Nat.add_sub_of_le hlen).symm
  have hi := congrArg (PowerSeries.invOneSubPow ℤ) hn
  rw [PowerSeries.invOneSubPow_add] at hi
  rw [hi, Units.val_mul, ← mul_assoc,
    degree_factors_mul_invOneSubPow, ← degreePolynomial_coe]

noncomputable def rationalSectionHilbertSeries (I : Ideal (MvPolynomial σ k)) :
    PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (sectionHilbertSeries I)

omit [Fintype σ] in
@[simp] theorem coeff_rationalSectionHilbertSeries
    (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    PowerSeries.coeff n (rationalSectionHilbertSeries I) =
      (Module.finrank k (quotientSection I n) : ℚ) := by
  simp -congrConsts [rationalSectionHilbertSeries, PowerSeries.coeff_map]

noncomputable def rationalDegreePolynomial (D : ℕ → ℕ) (m : ℕ) : Polynomial ℚ :=
  (degreePolynomial D m).map (Int.castRingHom ℚ)

theorem rationalDegreePolynomial_eval_one (D : ℕ → ℕ) (m : ℕ) :
    (rationalDegreePolynomial D m).eval 1 =
      (∏ i ∈ Finset.range m, D i : ℕ) := by
  rw [rationalDegreePolynomial, Polynomial.eval_one_map, degreePolynomial_eval_one]
  simp -congrConsts

theorem map_int_invOneSubPow (r : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOneSubPow ℤ r).val =
      (PowerSeries.invOneSubPow ℚ r).val := by
  cases r with
  | zero => simp -congrConsts [PowerSeries.invOneSubPow_zero]
  | succ r =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    ext n
    simp -congrConsts [PowerSeries.coeff_map]

theorem rational_regular_sequence_series_residual
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length ≤ Fintype.card σ) :
    rationalSectionHilbertSeries (Ideal.ofList rs) =
      ((rationalDegreePolynomial (degreeAt degrees) rs.length) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ (Fintype.card σ - rs.length)).val := by
  rw [rationalSectionHilbertSeries,
    regular_sequence_series_residual hσ rs degrees hhom hreg hlen,
    map_mul, map_int_invOneSubPow]
  rw [← Polynomial.polynomial_map_coe]
  rfl

noncomputable def regularSequenceHilbertPolynomial
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ) : Polynomial ℚ :=
  Polynomial.hilbertPoly (rationalDegreePolynomial (degreeAt degrees) rs.length)
    (Fintype.card σ - rs.length)

theorem regularSequenceHilbertPolynomial_eventually_exact
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length ≤ Fintype.card σ) (n : ℕ)
    (hn : (rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree < n) :
    (Module.finrank k (quotientSection (Ideal.ofList rs) n) : ℚ) =
      (regularSequenceHilbertPolynomial rs degrees).eval (n : ℚ) := by
  rw [← coeff_rationalSectionHilbertSeries,
    rational_regular_sequence_series_residual hσ rs degrees hhom hreg hlen]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn

theorem hilbertPolynomial_top_coefficient (p : Polynomial ℚ) (r : ℕ) (hr : 0 < r) :
    (Polynomial.hilbertPoly p r).coeff (r-1) =
      p.eval 1 * ((r-1).factorial : ℚ)⁻¹ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp -congrConsts only [Nat.succ_sub_one, Polynomial.hilbertPoly_succ,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    Polynomial.coeff_preHilbertPoly_self]
  rw [← Finset.sum_mul]
  congr 1
  simp -congrConsts [Polynomial.eval_eq_sum, Polynomial.sum]

theorem hilbertPolynomial_natDegree_le (p : Polynomial ℚ) (r : ℕ) (hr : 0 < r) :
    (Polynomial.hilbertPoly p r).natDegree ≤ r-1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp -congrConsts only [Nat.succ_sub_one, Polynomial.hilbertPoly_succ]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_smul_le _ _).trans
    (Polynomial.natDegree_preHilbertPoly ℚ s i).le

theorem hilbertPolynomial_degree_and_leading
    (p : Polynomial ℚ) (r : ℕ) (hr : 0 < r) (hp : p.eval 1 ≠ 0) :
    (Polynomial.hilbertPoly p r).natDegree = r-1 ∧
      (Polynomial.hilbertPoly p r).leadingCoeff = p.eval 1 * ((r-1).factorial : ℚ)⁻¹ := by
  have hf : (((r-1).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (r-1)
  have hc : (Polynomial.hilbertPoly p r).coeff (r-1) ≠ 0 := by
    rw [hilbertPolynomial_top_coefficient p r hr]
    exact mul_ne_zero hp (inv_ne_zero hf)
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (hilbertPolynomial_natDegree_le p r hr) hc
  refine ⟨hd, ?_⟩
  rw [Polynomial.leadingCoeff, hd, hilbertPolynomial_top_coefficient p r hr]

noncomputable def hilbertMultiplicity (p : Polynomial ℚ) (ringDimension : ℕ) : ℚ :=
  p.coeff (ringDimension-1) * ((ringDimension-1).factorial : ℚ)

theorem regularSequenceHilbertPolynomial_multiplicity
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hlen : rs.length < Fintype.card σ) :
    hilbertMultiplicity (regularSequenceHilbertPolynomial rs degrees)
        (Fintype.card σ - rs.length) =
      (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  have hr : 0 < Fintype.card σ - rs.length := Nat.sub_pos_of_lt hlen
  have hf : (((Fintype.card σ - rs.length - 1).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card σ - rs.length - 1)
  rw [hilbertMultiplicity, regularSequenceHilbertPolynomial,
    hilbertPolynomial_top_coefficient _ _ hr, mul_assoc, inv_mul_cancel₀ hf,
    mul_one, rationalDegreePolynomial_eval_one]

theorem regular_sequence_has_hilbert_polynomial_with_degree_product
    (hσ : 0 < Fintype.card σ)
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection (Ideal.ofList rs) n) : ℚ) = p.eval (n : ℚ)) ∧
      hilbertMultiplicity p (Fintype.card σ - rs.length) =
        (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  refine ⟨regularSequenceHilbertPolynomial rs degrees, ?_,
    regularSequenceHilbertPolynomial_multiplicity rs degrees hlen⟩
  refine ⟨(rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree, ?_⟩
  intro n hn
  exact regularSequenceHilbertPolynomial_eventually_exact hσ rs degrees hhom hreg hlen.le n hn

end PiExponentJets.W64

end OAI

end Source017_012

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ColonHilbertStep
section Source017_013


namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem ideal_le_colon_singleton (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) : I ≤ I.colon {f} := by
  intro p hp
  apply Submodule.mem_colon_singleton.mpr
  simpa -congrConsts only [smul_eq_mul] using I.mul_mem_right f hp

omit [Finite σ] in
theorem quotientSectionFactor_colon_ker (I : Ideal (MvPolynomial σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    LinearMap.ker (quotientSectionFactor I (I.colon {f})
      (ideal_le_colon_singleton I f) n) =
      LinearMap.ker (quotientSectionMultiply I f hf n) := by
  ext x
  obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.2
  change Ideal.Quotient.mk I p = x.1 at hpx
  simp -congrConsts only [LinearMap.mem_ker, Subtype.ext_iff]
  change (Ideal.Quotient.factorₐ k (ideal_le_colon_singleton I f)) x.1 = 0 ↔
    x.1 * Ideal.Quotient.mk I f = 0
  rw [← hpx]
  change Ideal.Quotient.mk (I.colon {f}) p = 0 ↔
    Ideal.Quotient.mk I (p * f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    Submodule.mem_colon_singleton, smul_eq_mul]

theorem quotientSectionMultiply_range_finrank_colon
    (I : Ideal (MvPolynomial σ k)) {d : ℕ}
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    Module.finrank k (LinearMap.range (quotientSectionMultiply I f hf n)) =
      Module.finrank k (quotientSection (I.colon {f}) n) := by
  let φ := quotientSectionFactor I (I.colon {f}) (ideal_le_colon_singleton I f) n
  have hd := (LinearMap.ker φ).finrank_quotient_add_finrank
  let e := φ.quotKerEquivOfSurjective
    (quotientSectionFactor_surjective I (I.colon {f}) (ideal_le_colon_singleton I f) n)
  rw [e.finrank_eq] at hd
  change Module.finrank k (quotientSection (I.colon {f}) n) +
    Module.finrank k (LinearMap.ker (quotientSectionFactor I (I.colon {f})
      (ideal_le_colon_singleton I f) n)) = _ at hd
  rw [quotientSectionFactor_colon_ker I f hf n] at hd
  have hm := (quotientSectionMultiply I f hf n).finrank_range_add_finrank_ker
  omega

theorem colon_hilbert_step (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) (n+d)) +
      Module.finrank k (quotientSection (I.colon {f}) n) =
      Module.finrank k (quotientSection I (n+d)) := by
  have hd := (LinearMap.range (quotientSectionMultiply I f hf n)).finrank_quotient_add_finrank
  rw [quotientSectionMultiply_range_finrank_colon I f hf n,
    ← quotientSectionFactor_ker_eq I hI f hf n] at hd
  let e := (quotientSectionFactor I (Ideal.span {f} ⊔ I) le_sup_right (n+d)).quotKerEquivOfSurjective
    (quotientSectionFactor_surjective I (Ideal.span {f} ⊔ I) le_sup_right (n+d))
  rw [e.finrank_eq] at hd
  exact hd

theorem sectionHilbertSeries_colon_step (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) :
    sectionHilbertSeries I = sectionHilbertSeries (Ideal.span {f} ⊔ I) +
      PowerSeries.X ^ d * sectionHilbertSeries (I.colon {f}) := by
  ext n
  rw [map_add, PowerSeries.coeff_X_pow_mul']
  simp -congrConsts only [coeff_sectionHilbertSeries]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    have h := colon_hilbert_step I hI f hf (n-d)
    rw [Nat.sub_add_cancel hdn] at h
    exact_mod_cast h.symm
  · rw [if_neg hdn, add_zero]
    exact congrArg (fun m : ℕ => (m : ℤ))
      (hilbert_step_of_degree_lt I hI f hf (Nat.lt_of_not_ge hdn)).symm

end PiExponentJets.W64

end OAI

end Source017_013

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousPrimeFactor
section Source017_014


namespace OAI

namespace PiExponentJets.W22

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem homogeneous_colon_singleton
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  intro n a ha
  apply Submodule.mem_colon_singleton.mpr
  have haf : a * f ∈ I := by simpa -congrConsts only [smul_eq_mul] using
    (Submodule.mem_colon_singleton.mp ha)
  have h := hI (n + d) haf
  rw [DirectSum.coe_decompose_mul_add_of_right_mem
    (MvPolynomial.homogeneousSubmodule σ k) hf] at h
  exact h

theorem exists_homogeneous_prime_colon
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hproper : I ≠ ⊤) :
    ∃ (d : ℕ) (f : MvPolynomial σ k), f.IsHomogeneous d ∧ f ∉ I ∧
      (I.colon {f}).IsPrime := by
  classical
  let candidates : Ideal (MvPolynomial σ k) → Prop := fun P =>
    ∃ d f, f.IsHomogeneous d ∧ f ∉ I ∧ P = I.colon {f}
  have hnonempty : ∃ P, candidates P := by
    refine ⟨I.colon {(1 : MvPolynomial σ k)}, 0, 1, ?_, ?_, rfl⟩
    · exact MvPolynomial.isHomogeneous_one σ k
    · exact fun h => hproper (Ideal.eq_top_of_isUnit_mem I h isUnit_one)
  obtain ⟨P, hP, hmax⟩ := exists_maximal_of_wellFoundedGT candidates hnonempty
  obtain ⟨d, f, hf, hfI, rfl⟩ := hP
  refine ⟨d, f, hf, hfI, ?_⟩
  apply (homogeneous_colon_singleton I hI hf).isPrime_of_homogeneous_mem_or_mem
  · intro htop
    have h : (1 : MvPolynomial σ k) ∈ I.colon {f} := by
      rw [htop]
      trivial
    exact hfI (by simpa -congrConsts only [Submodule.mem_colon_singleton, one_smul] using h)
  · intro a b ha hb hab
    by_cases hbI : b ∈ I.colon {f}
    · exact Or.inr hbI
    · left
      obtain ⟨e, he⟩ := hb
      have hb' : b.IsHomogeneous e := he
      have hbf : (b * f).IsHomogeneous (e + d) := hb'.mul hf
      have hbfI : b * f ∉ I := by
        simpa -congrConsts only [Submodule.mem_colon_singleton, smul_eq_mul] using hbI
      have hle : I.colon {f} ≤ I.colon {b * f} := by
        intro r hr
        apply Submodule.mem_colon_singleton.mpr
        have hrf : r * f ∈ I := by
          simpa -congrConsts only [smul_eq_mul] using (Submodule.mem_colon_singleton.mp hr)
        simpa -congrConsts only [smul_eq_mul, mul_left_comm r b f] using I.mul_mem_left b hrf
      have hback : I.colon {b * f} ≤ I.colon {f} :=
        hmax ⟨e + d, b * f, hbf, hbfI, rfl⟩ hle
      apply hback
      apply Submodule.mem_colon_singleton.mpr
      simpa -congrConsts only [smul_eq_mul, mul_assoc] using (Submodule.mem_colon_singleton.mp hab)

end PiExponentJets.W22

end OAI

end Source017_014

-- Source: OAI.NumberTheory.PiExponent.Analysis.ColonSeriesTelescope
section Source017_015


namespace OAI

namespace PiExponentJets.W64

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]

-- Explicit recursor for the local declaration rules.
noncomputable def iteratedColon (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    ℕ → Ideal (MvPolynomial σ k) :=
  Nat.rec I (fun _ J => J.colon {f})

@[simp] theorem iteratedColon_zero (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    iteratedColon I f 0 = I := rfl

@[simp] theorem iteratedColon_succ (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k)
    (n : ℕ) : iteratedColon I f (n+1) = (iteratedColon I f n).colon {f} := rfl

theorem iteratedColon_homogeneous (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) (n : ℕ) :
    (iteratedColon I f n).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  induction n with
  | zero => exact hI
  | succ n ih => exact PiExponentJets.W22.homogeneous_colon_singleton _ ih hf

variable [Finite σ]

theorem iteratedColon_series_telescope (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1) (m : ℕ) :
    sectionHilbertSeries I =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j *
        sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f j)) +
      PowerSeries.X ^ m * sectionHilbertSeries (iteratedColon I f m) := by
  induction m with
  | zero => simp -congrConsts
  | succ m ih =>
    have hs := sectionHilbertSeries_colon_step (iteratedColon I f m)
      (iteratedColon_homogeneous I hI f hf m) f hf
    simp -congrConsts only [pow_one, ← iteratedColon_succ] at hs
    rw [ih, hs, Finset.sum_range_succ, pow_succ]
    ring

theorem stableColon_series (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1)
    (hstable : I.colon {f} = I) :
    sectionHilbertSeries I = sectionHilbertSeries (Ideal.span {f} ⊔ I) *
      (PowerSeries.invOneSubPow ℤ 1).val := by
  have hs := sectionHilbertSeries_colon_step I hI f hf
  rw [hstable, pow_one] at hs
  have he : (1 - PowerSeries.X) * sectionHilbertSeries I =
      sectionHilbertSeries (Ideal.span {f} ⊔ I) := by
    linear_combination hs
  have hunit : (1 - (PowerSeries.X : PowerSeries ℤ)) *
      (PowerSeries.invOneSubPow ℤ 1).val = 1 := by
    rw [← pow_one (1 - (PowerSeries.X : PowerSeries ℤ)),
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ 1).inv_val
  calc
    sectionHilbertSeries I = ((1-PowerSeries.X) * sectionHilbertSeries I) *
        (PowerSeries.invOneSubPow ℤ 1).val := by
          rw [mul_right_comm, hunit, one_mul]
    _ = _ := by rw [he]

theorem stabilized_iteratedColon_series (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1) (m : ℕ)
    (hstable : iteratedColon I f (m+1) = iteratedColon I f m) :
    sectionHilbertSeries I =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j *
        sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f j)) +
      PowerSeries.X ^ m *
        (sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f m) *
          (PowerSeries.invOneSubPow ℤ 1).val) := by
  rw [iteratedColon_series_telescope I hI f hf m,
    stableColon_series (iteratedColon I f m)
      (iteratedColon_homogeneous I hI f hf m) f hf hstable]

end PiExponentJets.W64

end OAI

end Source017_015

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertDenominatorReduction
section Source017_016


namespace OAI

namespace PiExponentJets.W64

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def colonHilbertNumerator (P : ℕ → Polynomial ℤ) (m : ℕ) : Polynomial ℤ :=
  (∑ j ∈ Finset.range m, Polynomial.X ^ j * P j) * (1 - Polynomial.X) +
    Polynomial.X ^ m * P m

theorem stabilized_colon_polynomial_numerator
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (f : MvPolynomial σ k) (hf : f.IsHomogeneous 1) (m r : ℕ)
    (hstable : iteratedColon I f (m+1) = iteratedColon I f m)
    (P : ℕ → Polynomial ℤ)
    (hP : ∀ j : ℕ, sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon I f j) =
      (P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ r).val) :
    sectionHilbertSeries I = (colonHilbertNumerator P m : PowerSeries ℤ) *
      (PowerSeries.invOneSubPow ℤ (r+1)).val := by
  have hu : (PowerSeries.invOneSubPow ℤ r).val =
      (1-PowerSeries.X) * (PowerSeries.invOneSubPow ℤ (r+1)).val := by
    symm
    simpa -congrConsts only [pow_one, Nat.add_comm] using
      PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ r 1
  have hv : (PowerSeries.invOneSubPow ℤ r).val * (PowerSeries.invOneSubPow ℤ 1).val =
      (PowerSeries.invOneSubPow ℤ (r+1)).val := by
    rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add]
  rw [stabilized_iteratedColon_series I hI f hf m hstable]
  simp_rw [hP]
  have hsum : (∑ j ∈ Finset.range m,
      PowerSeries.X ^ j * ((P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ r).val)) =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j * (P j : PowerSeries ℤ)) *
        (PowerSeries.invOneSubPow ℤ r).val := by
    simp -congrConsts only [Finset.sum_mul, mul_assoc]
  rw [hsum, mul_assoc (P m : PowerSeries ℤ), hv, hu]
  have hcoe : (colonHilbertNumerator P m : PowerSeries ℤ) =
      (∑ j ∈ Finset.range m, PowerSeries.X ^ j * (P j : PowerSeries ℤ)) *
        (1-PowerSeries.X) + PowerSeries.X ^ m * (P m : PowerSeries ℤ) := by
    change Polynomial.coeToPowerSeries.ringHom
      ((∑ j ∈ Finset.range m, Polynomial.X ^ j * P j) * (1-Polynomial.X) +
        Polynomial.X ^ m * P m) = _
    rw [map_add, map_mul, map_sum]
    simp -congrConsts only [map_mul, map_sub, map_pow, map_one]
    simp -congrConsts only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [hcoe]
  ring

end PiExponentJets.W64

end OAI

end Source017_016

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertZeroVariables
section Source017_017


namespace OAI

namespace PiExponentJets.W64

variable {k σ : Type*} [Field k] [Fintype σ]

theorem quotientSection_finrank_zero_of_no_variables
    (hσ : Fintype.card σ = 0) (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Module.finrank k (quotientSection I (n+1)) = 0 := by
  have h := Submodule.finrank_map_le (Ideal.Quotient.mkₐ k I).toLinearMap
    (MvPolynomial.homogeneousSubmodule σ k (n+1))
  rw [homogeneousSection_finrank, card_exponents_degree, hσ,
    Nat.multichoose_zero_succ] at h
  exact Nat.eq_zero_of_le_zero h

theorem sectionHilbertSeries_no_variables
    (hσ : Fintype.card σ = 0) (I : Ideal (MvPolynomial σ k)) :
    sectionHilbertSeries I = PowerSeries.C (Module.finrank k (quotientSection I 0) : ℤ) := by
  ext n
  cases n with
  | zero => simp -congrConsts
  | succ n =>
    rw [coeff_sectionHilbertSeries, quotientSection_finrank_zero_of_no_variables hσ I n]
    simp -congrConsts only [PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false, Nat.cast_zero]

theorem exists_hilbert_numerator_no_variables
    (hσ : Fintype.card σ = 0) (I : Ideal (MvPolynomial σ k)) :
    ∃ P : Polynomial ℤ, sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  refine ⟨Polynomial.C (Module.finrank k (quotientSection I 0) : ℤ), ?_⟩
  simpa -congrConsts only [hσ, PowerSeries.invOneSubPow_zero, Units.val_one, mul_one,
    Polynomial.coe_C] using sectionHilbertSeries_no_variables hσ I

end PiExponentJets.W64

end OAI

end Source017_017

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.StabilizedColonPowers
section Source018_000


namespace OAI

namespace PiExponentJets.W06

section ColonPowers
variable {R : Type*} [CommRing R]

@[simp] theorem colon_pow_zero (I : Ideal R) (x : R) :
    I.colon {x ^ (0 : ℕ)} = I := by
  ext a
  simp -congrConsts [Submodule.mem_colon_singleton, smul_eq_mul]

theorem colon_pow_succ (I : Ideal R) (x : R) (j : ℕ) :
    I.colon {x ^ (j + 1)} = (I.colon {x ^ j}).colon {x} := by
  ext a
  simp -congrConsts only [Submodule.mem_colon_singleton, smul_eq_mul, pow_succ,
    mul_assoc, mul_comm, mul_left_comm]

theorem colon_powers_monotone (I : Ideal R) (x : R) :
    Monotone (fun j : ℕ => I.colon {x ^ j}) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [colon_pow_succ]
  exact Ideal.le_colon

theorem colon_pow_add_eq_of_succ_eq (I : Ideal R) (x : R) (m : ℕ)
    (hstable : I.colon {x ^ (m + 1)} = I.colon {x ^ m}) (j : ℕ) :
    I.colon {x ^ (m + j)} = I.colon {x ^ m} := by
  induction j with
  | zero => simp -congrConsts
  | succ j ih =>
      rw [Nat.add_succ, colon_pow_succ, ih]
      simpa -congrConsts only [colon_pow_succ] using hstable

theorem exists_colon_powers_eventually_constant [IsNoetherianRing R]
    (I : Ideal R) (x : R) :
    ∃ m : ℕ, ∀ j : ℕ, m ≤ j → I.colon {x ^ j} = I.colon {x ^ m} := by
  let chain : ℕ →o Submodule R R :=
    ⟨fun j => I.colon {x ^ j}, colon_powers_monotone I x⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) chain
  exact ⟨m, fun j hj => (hm j hj).symm⟩

theorem exists_colon_pow_stable [IsNoetherianRing R] (I : Ideal R) (x : R) :
    ∃ m : ℕ, I.colon {x ^ (m + 1)} = I.colon {x ^ m} := by
  obtain ⟨m, hm⟩ := exists_colon_powers_eventually_constant I x
  exact ⟨m, hm (m + 1) (Nat.le_succ m)⟩

end ColonPowers

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]

theorem homogeneous_colon_pow (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) (j : ℕ) :
    (I.colon {f ^ j}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  intro n a ha
  apply Submodule.mem_colon_singleton.mpr
  have haf : a * f ^ j ∈ I := by
    simpa -congrConsts only [smul_eq_mul] using Submodule.mem_colon_singleton.mp ha
  have h := hI (n + d * j) haf
  rw [DirectSum.coe_decompose_mul_add_of_right_mem
    (MvPolynomial.homogeneousSubmodule σ k) (hf.pow j)] at h
  exact h

theorem homogeneous_colon_variable_pow (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (i : σ) (j : ℕ) :
    (I.colon {(MvPolynomial.X i) ^ j}).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) :=
  homogeneous_colon_pow I hI (MvPolynomial.isHomogeneous_X k i) j

theorem exists_homogeneous_stable_colon_variable [Finite σ]
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (i : σ) :
    ∃ m : ℕ,
      (I.colon {(MvPolynomial.X i) ^ m}).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule σ k) ∧
      I.colon {(MvPolynomial.X i) ^ (m + 1)} = I.colon {(MvPolynomial.X i) ^ m} ∧
      ∀ j : ℕ, m ≤ j →
        I.colon {(MvPolynomial.X i) ^ j} = I.colon {(MvPolynomial.X i) ^ m} := by
  obtain ⟨m, hm⟩ := exists_colon_powers_eventually_constant I (MvPolynomial.X i)
  exact ⟨m, homogeneous_colon_variable_pow I hI i m,
    hm (m + 1) (Nat.le_succ m), hm⟩

end PiExponentJets.W06

end OAI

end Source018_000

-- Source: OAI.NumberTheory.PiExponent.Polynomials.CoordinateQuotientGrading
section Source018_001


namespace OAI

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PiExponentSiegel.W08

section

open MvPolynomial

variable {k σ τ : Type*} [Field k]

noncomputable def coordinateEval : MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun o => Option.elim o 0 MvPolynomial.X)

noncomputable def coordinateInclude : MvPolynomial σ k →ₐ[k] MvPolynomial (Option σ) k :=
  MvPolynomial.rename Option.some

@[simp] theorem coordinateEval_X_none :
    coordinateEval (k := k) (σ := σ) (X none) = 0 := by simp -congrConsts [coordinateEval]

@[simp] theorem coordinateEval_X_some (i : σ) :
    coordinateEval (k := k) (X (some i)) = X i := by simp -congrConsts [coordinateEval]

@[simp] theorem coordinateEval_include (p : MvPolynomial σ k) :
    coordinateEval (coordinateInclude p) = p := by
  have h : (coordinateEval (k := k) (σ := σ)).comp coordinateInclude = AlgHom.id k _ := by
    ext i
    simp -congrConsts [coordinateInclude]
  exact AlgHom.congr_fun h p

theorem coordinateEval_surjective :
    Function.Surjective (coordinateEval (k := k) (σ := σ)) :=
  fun p => ⟨coordinateInclude p, coordinateEval_include p⟩

theorem coordinateEval_homogeneous {p : MvPolynomial (Option σ) k} {n : ℕ}
    (hp : p.IsHomogeneous n) : (coordinateEval p).IsHomogeneous n := by
  simpa -congrConsts only [coordinateEval, one_mul] using hp.aeval
    (fun o => Option.elim o 0 (MvPolynomial.X : σ → MvPolynomial σ k))
    (show ∀ o : Option σ, (Option.elim o 0 (MvPolynomial.X : σ → MvPolynomial σ k)).IsHomogeneous 1
      from fun o => by cases o with
        | none => exact (homogeneousSubmodule σ k 1).zero_mem
        | some i => exact isHomogeneous_X k i)

theorem coordinateInclude_homogeneous {p : MvPolynomial σ k} {n : ℕ}
    (hp : p.IsHomogeneous n) : (coordinateInclude p).IsHomogeneous n :=
  hp.rename_isHomogeneous

noncomputable def coordinateImageIdeal (J : Ideal (MvPolynomial (Option σ) k)) :
    Ideal (MvPolynomial σ k) := J.map coordinateEval.toRingHom

theorem homogeneous_ideal_map_of_degree_preserving
    (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hf : ∀ n (p : MvPolynomial σ k), p.IsHomogeneous n → (f p).IsHomogeneous n)
    (J : Ideal (MvPolynomial σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (J.map f.toRingHom).IsHomogeneous (MvPolynomial.homogeneousSubmodule τ k) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (MvPolynomial.homogeneousSubmodule σ k) J).mp hJ
  rw [hS, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro q ⟨p, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨n, hn⟩ := z.property
  exact ⟨n, hf n z hn⟩

theorem coordinateImageIdeal_homogeneous (J : Ideal (MvPolynomial (Option σ) k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option σ) k)) :
    (coordinateImageIdeal J).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) :=
  homogeneous_ideal_map_of_degree_preserving coordinateEval
    (fun _ _ hp => coordinateEval_homogeneous hp) J hJ

theorem coordinateInclude_eval_mod (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) (p : MvPolynomial (Option σ) k) :
    Ideal.Quotient.mk J (coordinateInclude (coordinateEval p)) = Ideal.Quotient.mk J p := by
  have h : ((Ideal.Quotient.mkₐ k J).comp coordinateInclude).comp coordinateEval =
      Ideal.Quotient.mkₐ k J := by
    ext i
    cases i with
    | none => simpa -congrConsts [coordinateInclude] using (Ideal.Quotient.eq_zero_iff_mem.mpr hX).symm
    | some i => simp -congrConsts [coordinateInclude]
  exact AlgHom.congr_fun h p

noncomputable def coordinateQuotientMap (J : Ideal (MvPolynomial (Option σ) k)) :
    (MvPolynomial (Option σ) k ⧸ J) →ₐ[k]
      (MvPolynomial σ k ⧸ coordinateImageIdeal J) :=
  Ideal.quotientMapₐ (coordinateImageIdeal J) coordinateEval Ideal.le_comap_map

theorem coordinateInclude_image_mem (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) {p : MvPolynomial σ k} (hp : p ∈ coordinateImageIdeal J) :
    coordinateInclude p ∈ J := by
  obtain ⟨q, hq, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective coordinateEval.toRingHom coordinateEval_surjective).mp hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk J (coordinateInclude (coordinateEval q)) = 0
  rw [coordinateInclude_eval_mod J hX]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hq

noncomputable def coordinateQuotientInverse (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) :
    (MvPolynomial σ k ⧸ coordinateImageIdeal J) →ₐ[k]
      (MvPolynomial (Option σ) k ⧸ J) :=
  Ideal.quotientMapₐ J coordinateInclude (fun _ hp => coordinateInclude_image_mem J hX hp)

noncomputable def coordinateQuotientEquiv (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) :
    (MvPolynomial (Option σ) k ⧸ J) ≃ₐ[k]
      (MvPolynomial σ k ⧸ coordinateImageIdeal J) :=
  { coordinateQuotientMap J with
    invFun := coordinateQuotientInverse J hX
    left_inv := by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact coordinateInclude_eval_mod J hX p
    right_inv := by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (coordinateEval (coordinateInclude p)) = _
      rw [coordinateEval_include] }

@[simp] theorem coordinateQuotientEquiv_mk (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) (p : MvPolynomial (Option σ) k) :
    coordinateQuotientEquiv J hX (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk (coordinateImageIdeal J) (coordinateEval p) := rfl

theorem coordinateQuotientEquiv_section_map (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) (n : ℕ) :
    (PiExponentJets.W64.quotientSection J n).map
      (coordinateQuotientEquiv J hX).toLinearEquiv.toLinearMap =
      PiExponentJets.W64.quotientSection (coordinateImageIdeal J) n := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨coordinateEval p, coordinateEval_homogeneous hp, rfl⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    apply Submodule.mem_map.mpr
    refine ⟨Ideal.Quotient.mk J (coordinateInclude p), ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨coordinateInclude p, coordinateInclude_homogeneous hp, rfl⟩
    · change Ideal.Quotient.mk _ (coordinateEval (coordinateInclude p)) = _
      rw [coordinateEval_include]
      rfl

noncomputable def coordinateQuotientSectionEquiv (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) (n : ℕ) :
    PiExponentJets.W64.quotientSection J n ≃ₗ[k]
      PiExponentJets.W64.quotientSection (coordinateImageIdeal J) n :=
  (coordinateQuotientEquiv J hX).toLinearEquiv.ofSubmodules _ _
    (coordinateQuotientEquiv_section_map J hX n)

theorem coordinateQuotientSection_finrank (J : Ideal (MvPolynomial (Option σ) k))
    (hX : X none ∈ J) (n : ℕ) :
    Module.finrank k (PiExponentJets.W64.quotientSection J n) =
      Module.finrank k (PiExponentJets.W64.quotientSection (coordinateImageIdeal J) n) :=
  (coordinateQuotientSectionEquiv J hX n).finrank_eq

end

variable {k σ τ : Type*} [Field k]

noncomputable def renameQuotientEquiv (e : σ ≃ τ) (J : Ideal (MvPolynomial σ k)) :
    (MvPolynomial σ k ⧸ J) ≃ₐ[k]
      (MvPolynomial τ k ⧸ J.map (MvPolynomial.rename e).toRingHom) :=
  Ideal.quotientEquivAlg J _ (MvPolynomial.renameEquiv k e) rfl

theorem renameQuotientEquiv_section_map (e : σ ≃ τ)
    (J : Ideal (MvPolynomial σ k)) (n : ℕ) :
    (PiExponentJets.W64.quotientSection J n).map
      (renameQuotientEquiv e J).toLinearEquiv.toLinearMap =
      PiExponentJets.W64.quotientSection (J.map (MvPolynomial.rename e).toRingHom) n := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨MvPolynomial.rename e p, hp.rename_isHomogeneous, rfl⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    apply Submodule.mem_map.mpr
    refine ⟨Ideal.Quotient.mk J (MvPolynomial.rename e.symm p), ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨MvPolynomial.rename e.symm p, hp.rename_isHomogeneous, rfl⟩
    · change Ideal.Quotient.mk _ (MvPolynomial.rename e (MvPolynomial.rename e.symm p)) = _
      exact congrArg (Ideal.Quotient.mk _) ((MvPolynomial.renameEquiv k e).apply_symm_apply p)

noncomputable def renameQuotientSectionEquiv (e : σ ≃ τ)
    (J : Ideal (MvPolynomial σ k)) (n : ℕ) :
    PiExponentJets.W64.quotientSection J n ≃ₗ[k]
      PiExponentJets.W64.quotientSection (J.map (MvPolynomial.rename e).toRingHom) n :=
  (renameQuotientEquiv e J).toLinearEquiv.ofSubmodules _ _
    (renameQuotientEquiv_section_map e J n)

theorem renameQuotientSection_finrank (e : σ ≃ τ)
    (J : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Module.finrank k (PiExponentJets.W64.quotientSection J n) =
      Module.finrank k
        (PiExponentJets.W64.quotientSection (J.map (MvPolynomial.rename e).toRingHom) n) :=
  (renameQuotientSectionEquiv e J n).finrank_eq

theorem renameImageIdeal_homogeneous (e : σ ≃ τ) (J : Ideal (MvPolynomial σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (J.map (MvPolynomial.rename e).toRingHom).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule τ k) :=
  homogeneous_ideal_map_of_degree_preserving (MvPolynomial.rename e)
    (fun _ _ hp => hp.rename_isHomogeneous) J hJ

end PiExponentSiegel.W08

end OAI

end Source018_001

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousHilbertExistence
section Source018_002


namespace OAI

namespace PiExponentJets.W64

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type v} [Field k]

theorem iteratedColon_eq_colon_power {σ : Type u} [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) (n : ℕ) :
    iteratedColon I f n = I.colon {f^n} := by
  induction n with
  | zero => simp -congrConsts only [iteratedColon_zero, PiExponentJets.W06.colon_pow_zero]
  | succ n ih => rw [iteratedColon_succ, ih, PiExponentJets.W06.colon_pow_succ]

theorem sectionHilbertSeries_rename {σ τ : Type u} [Finite σ] [Finite τ]
    (e : σ ≃ τ) (I : Ideal (MvPolynomial σ k)) :
    sectionHilbertSeries I =
      sectionHilbertSeries (I.map (MvPolynomial.rename e).toRingHom) := by
  ext n
  simp -congrConsts only [coeff_sectionHilbertSeries,
    PiExponentSiegel.W08.renameQuotientSection_finrank e I n]

theorem sectionHilbertSeries_coordinate {σ : Type u} [Finite σ]
    (I : Ideal (MvPolynomial (Option σ) k)) (hX : MvPolynomial.X none ∈ I) :
    sectionHilbertSeries I =
      sectionHilbertSeries (PiExponentSiegel.W08.coordinateImageIdeal I) := by
  ext n
  simp -congrConsts only [coeff_sectionHilbertSeries,
    PiExponentSiegel.W08.coordinateQuotientSection_finrank I hX n]

theorem exists_homogeneous_hilbert_numerator
    (σ : Type u) [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ P : Polynomial ℤ, sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val := by
  classical
  refine Fintype.induction_empty_option
    (P := fun τ _ => ∀ J : Ideal (MvPolynomial τ k),
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule τ k) →
      ∃ P : Polynomial ℤ, sectionHilbertSeries J =
        (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card τ)).val)
    ?_ ?_ ?_ σ I hI
  · intro α β _ e ih J hJ
    let : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨P, hP⟩ := ih (J.map (MvPolynomial.rename e.symm).toRingHom)
      (PiExponentSiegel.W08.renameImageIdeal_homogeneous e.symm J hJ)
    refine ⟨P, ?_⟩
    rw [sectionHilbertSeries_rename e.symm J]
    simpa -congrConsts only [Fintype.card_congr e] using hP
  · intro J _
    exact exists_hilbert_numerator_no_variables (by simp -congrConsts) J
  · intro α _ ih J hJ
    let f : MvPolynomial (Option α) k := MvPolynomial.X none
    have hf : f.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k none
    obtain ⟨m, hm⟩ := PiExponentJets.W06.exists_colon_pow_stable J f
    have hstable : iteratedColon J f (m+1) = iteratedColon J f m := by
      simpa -congrConsts only [iteratedColon_eq_colon_power] using hm
    let Jlower : ℕ → Ideal (MvPolynomial (Option α) k) :=
      fun j => Ideal.span {f} ⊔ iteratedColon J f j
    have hlower : ∀ j, (Jlower j).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Option α) k) := by
      intro j
      apply Ideal.IsHomogeneous.sup
      · apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Option α) k)
        intro g hg
        obtain rfl := Set.mem_singleton_iff.mp hg
        exact ⟨1, hf⟩
      · exact iteratedColon_homogeneous J hJ f hf j
    have hX : ∀ j, MvPolynomial.X none ∈ Jlower j := by
      intro j
      have hinc : Ideal.span {f} ≤ Jlower j := le_sup_left
      exact hinc (Ideal.subset_span (Set.mem_singleton f))
    choose P hP using fun j => ih (PiExponentSiegel.W08.coordinateImageIdeal (Jlower j))
      (PiExponentSiegel.W08.coordinateImageIdeal_homogeneous (Jlower j) (hlower j))
    have hseries : ∀ j, sectionHilbertSeries (Ideal.span {f} ⊔ iteratedColon J f j) =
        (P j : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card α)).val := by
      intro j
      rw [show Ideal.span {f} ⊔ iteratedColon J f j = Jlower j from rfl,
        sectionHilbertSeries_coordinate (Jlower j) (hX j)]
      exact hP j
    refine ⟨colonHilbertNumerator P m, ?_⟩
    simpa -congrConsts only [Fintype.card_option] using
      stabilized_colon_polynomial_numerator J hJ f hf m (Fintype.card α) hstable P hseries

end PiExponentJets.W64

end OAI

end Source018_002

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousHilbertPolynomial
section Source018_003


namespace OAI

namespace PiExponentJets.W64

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type v} [Field k]

theorem rational_hilbert_numerator {σ : Type u} [Fintype σ]
    (I : Ideal (MvPolynomial σ k)) (P : Polynomial ℤ)
    (hP : sectionHilbertSeries I =
      (P : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ (Fintype.card σ)).val) :
    rationalSectionHilbertSeries I =
      ((P.map (Int.castRingHom ℚ)) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ (Fintype.card σ)).val := by
  rw [rationalSectionHilbertSeries, hP, map_mul, map_int_invOneSubPow,
    ← Polynomial.polynomial_map_coe]

theorem exists_homogeneous_hilbert_polynomial
    (σ : Type u) [Fintype σ] (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨P, hP⟩ := exists_homogeneous_hilbert_numerator σ I hI
  refine ⟨Polynomial.hilbertPoly (P.map (Int.castRingHom ℚ)) (Fintype.card σ),
    (P.map (Int.castRingHom ℚ)).natDegree, ?_⟩
  intro n hn
  rw [← coeff_rationalSectionHilbertSeries, rational_hilbert_numerator I P hP]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn

theorem exists_homogeneous_hilbert_polynomial_degree_le
    (σ : Type u) [Fintype σ] (hσ : 0 < Fintype.card σ)
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) ∧
      p.natDegree ≤ Fintype.card σ - 1 := by
  obtain ⟨P, hP⟩ := exists_homogeneous_hilbert_numerator σ I hI
  refine ⟨Polynomial.hilbertPoly (P.map (Int.castRingHom ℚ)) (Fintype.card σ),
    ⟨(P.map (Int.castRingHom ℚ)).natDegree, ?_⟩,
    hilbertPolynomial_natDegree_le _ _ hσ⟩
  intro n hn
  rw [← coeff_rationalSectionHilbertSeries, rational_hilbert_numerator I P hP]
  exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn

end PiExponentJets.W64

end OAI

end Source018_003

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeDegreeExistence
section Source018_004


namespace OAI

namespace PiExponentJets.W27
open PiExponentJets.W64
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem exists_prime_hilbert_polynomial_degree_ge_one
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ, ∃ N : ℕ,
      (∀ n : ℕ, N < n →
        (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ)) ∧
      1 ≤ p.leadingCoeff * (p.natDegree.factorial : ℚ) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  refine ⟨p, N, hp, ?_⟩
  apply prime_eventual_hilbert_degree_ge_one P i hi p (N+1)
  intro n hn
  exact (hp n (by omega)).symm

omit [Fintype σ] in
theorem quotient_eventual_hilbert_coefficient_nonneg
    (I : Ideal (MvPolynomial σ k)) (p : Polynomial ℚ) (N d : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ))
    (hd : p.natDegree ≤ d) : 0 ≤ p.coeff d * (d.factorial : ℚ) := by
  have hl : 0 ≤ p.leadingCoeff :=
    polynomial_leadingCoeff_nonneg_of_eventually_nonneg p N (by
      intro n hn
      rw [hp n hn]
      positivity)
  rcases eq_or_lt_of_le hd with heq | hlt
  · rw [← heq, ← Polynomial.leadingCoeff]
    exact mul_nonneg hl (by positivity)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

end PiExponentJets.W27

end OAI

end Source018_004

-- Source: OAI.NumberTheory.PiExponent.Polynomials.ColonHilbertPolynomial
section Source018_005


namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def shiftHilbertPolynomial (p : Polynomial ℚ) (d : ℕ) : Polynomial ℚ :=
  p.comp (Polynomial.X - Polynomial.C (d : ℚ))

@[simp] theorem shiftHilbertPolynomial_eval (p : Polynomial ℚ) (d n : ℕ)
    (hdn : d ≤ n) :
    (shiftHilbertPolynomial p d).eval (n : ℚ) = p.eval ((n-d : ℕ) : ℚ) := by
  simp -congrConsts [shiftHilbertPolynomial, Polynomial.eval_comp, Nat.cast_sub hdn]

@[simp] theorem shiftHilbertPolynomial_natDegree (p : Polynomial ℚ) (d : ℕ) :
    (shiftHilbertPolynomial p d).natDegree = p.natDegree := by
  rw [shiftHilbertPolynomial, Polynomial.natDegree_comp,
    Polynomial.natDegree_X_sub_C, mul_one]

@[simp] theorem shiftHilbertPolynomial_leadingCoeff (p : Polynomial ℚ) (d : ℕ) :
    (shiftHilbertPolynomial p d).leadingCoeff = p.leadingCoeff := by
  rw [shiftHilbertPolynomial, Polynomial.leadingCoeff_comp]
  · rw [Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
  · rw [Polynomial.natDegree_X_sub_C]
    exact one_ne_zero

theorem shiftHilbertPolynomial_top_coeff (p : Polynomial ℚ) (d t : ℕ)
    (hp : p.natDegree ≤ t) :
    (shiftHilbertPolynomial p d).coeff t = p.coeff t := by
  by_cases he : p.natDegree = t
  · rw [← he]
    calc
      (shiftHilbertPolynomial p d).coeff p.natDegree =
          (shiftHilbertPolynomial p d).coeff (shiftHilbertPolynomial p d).natDegree := by
            rw [shiftHilbertPolynomial_natDegree]
      _ = (shiftHilbertPolynomial p d).leadingCoeff := Polynomial.coeff_natDegree
      _ = p.leadingCoeff := shiftHilbertPolynomial_leadingCoeff p d
      _ = p.coeff p.natDegree := Polynomial.coeff_natDegree.symm
  · have ht : p.natDegree < t := lt_of_le_of_ne hp he
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simpa -congrConsts using ht : (shiftHilbertPolynomial p d).natDegree < t),
      Polynomial.coeff_eq_zero_of_natDegree_lt ht]

theorem hilbertMultiplicity_shift (p : Polynomial ℚ) (d r : ℕ)
    (hp : p.natDegree ≤ r-1) :
    hilbertMultiplicity (shiftHilbertPolynomial p d) r = hilbertMultiplicity p r := by
  unfold hilbertMultiplicity
  rw [shiftHilbertPolynomial_top_coeff p d (r-1) hp]

theorem hilbertMultiplicity_add (p q : Polynomial ℚ) (r : ℕ) :
    hilbertMultiplicity (p+q) r = hilbertMultiplicity p r + hilbertMultiplicity q r := by
  simp -congrConsts [hilbertMultiplicity, add_mul]

theorem colon_hilbert_polynomial_eventually
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (pJ pP : Polynomial ℚ) (NJ NP : ℕ)
    (hJ : ∀ n : ℕ, NJ < n →
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) = pJ.eval (n : ℚ))
    (hP : ∀ n : ℕ, NP < n →
      (Module.finrank k (quotientSection (I.colon {f}) n) : ℚ) = pP.eval (n : ℚ)) :
    ∀ n : ℕ, NJ + NP + d < n →
      (Module.finrank k (quotientSection I n) : ℚ) =
        (pJ + shiftHilbertPolynomial pP d).eval (n : ℚ) := by
  intro n hn
  have hdn : d ≤ n := by omega
  have hnJ : NJ < n := by omega
  have hnP : NP < n-d := by omega
  have h := colon_hilbert_step I hI f hf (n-d)
  rw [Nat.sub_add_cancel hdn] at h
  have hc : (Module.finrank k (quotientSection I n) : ℚ) =
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) +
      (Module.finrank k (quotientSection (I.colon {f}) (n-d)) : ℚ) := by
    exact_mod_cast h.symm
  rw [hc, hJ n hnJ, hP (n-d) hnP,
    Polynomial.eval_add, shiftHilbertPolynomial_eval pP d n hdn]

theorem colon_hilbert_polynomial_multiplicity
    (pJ pP : Polynomial ℚ) (d r : ℕ) (hP : pP.natDegree ≤ r-1) :
    hilbertMultiplicity (pJ + shiftHilbertPolynomial pP d) r =
      hilbertMultiplicity pJ r + hilbertMultiplicity pP r := by
  rw [hilbertMultiplicity_add, hilbertMultiplicity_shift pP d r hP]

end PiExponentJets.W64

end OAI

end Source018_005

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HilbertPolynomial
section Source018_006


namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem polynomial_eq_of_nat_tail (p q : Polynomial ℚ) (N : ℕ)
    (h : ∀ n : ℕ, N < n → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  have hinj : Function.Injective (fun n : ℕ => ((N + 1 + n : ℕ) : ℚ)) := by
    intro a b hab
    change ((N + 1 + a : ℕ) : ℚ) = ((N + 1 + b : ℕ) : ℚ) at hab
    have hab' : N + 1 + a = N + 1 + b := by exact_mod_cast hab
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨n, rfl⟩
  exact h _ (by omega)

noncomputable def actualHP (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) : Polynomial ℚ :=
  (exists_homogeneous_hilbert_polynomial σ I hI).choose

theorem actualHP_eventually (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = (actualHP I hI).eval (n : ℚ) :=
  (exists_homogeneous_hilbert_polynomial σ I hI).choose_spec

theorem actualHP_unique (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    actualHP I hI = p := by
  obtain ⟨M, hM⟩ := actualHP_eventually I hI
  apply polynomial_eq_of_nat_tail _ _ (M + N)
  intro n hn
  exact (hM n (by omega)).symm.trans (hp n (by omega))

theorem actualHP_congr {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (h : I = J) :
    actualHP I hI = actualHP J hJ := by
  subst J
  rfl

theorem actualHP_top
    (h : (⊤ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) : actualHP ⊤ h = 0 := by
  apply actualHP_unique _ h 0 0
  intro n _
  have hz : Module.finrank k (quotientSection (⊤ : Ideal (MvPolynomial σ k)) n) = 0 :=
    Module.finrank_eq_zero_of_subsingleton k _
  simp -congrConsts only [hz, Nat.cast_zero, Polynomial.eval_zero]

theorem actualHP_leadingCoeff_nonneg (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    0 ≤ (actualHP I hI).leadingCoeff := by
  obtain ⟨N, hN⟩ := actualHP_eventually I hI
  apply W27.polynomial_leadingCoeff_nonneg_of_eventually_nonneg _ (N + 1)
  intro n hn
  rw [← hN n (by omega)]
  positivity

theorem actualHP_natDegree_antitone {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (hIJ : I ≤ J) :
    (actualHP J hJ).natDegree ≤ (actualHP I hI).natDegree := by
  by_cases hz : actualHP J hJ = 0
  · simp -congrConsts only [hz, Polynomial.natDegree_zero, Nat.zero_le]
  have hpos : 0 < (actualHP J hJ).leadingCoeff :=
    lt_of_le_of_ne (actualHP_leadingCoeff_nonneg J hJ)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hz))
  obtain ⟨NI, hNI⟩ := actualHP_eventually I hI
  obtain ⟨NJ, hNJ⟩ := actualHP_eventually J hJ
  apply W24.natDegree_le_of_eventual_polynomial_le _ _ hpos (NI + NJ + 1)
  intro n hn
  rw [← hNI n (by omega), ← hNJ n (by omega)]
  have hdim := (quotientSectionFactor I J hIJ n).finrank_range_le
  rw [LinearMap.range_eq_top.mpr (quotientSectionFactor_surjective I J hIJ n),
    finrank_top] at hdim
  exact_mod_cast hdim

theorem actualHP_colon_step (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hJ : (Ideal.span {f} ⊔ I).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hP : (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualHP I hI = actualHP (Ideal.span {f} ⊔ I) hJ +
      shiftHilbertPolynomial (actualHP (I.colon {f}) hP) d := by
  obtain ⟨NJ, hNJ⟩ := actualHP_eventually (Ideal.span {f} ⊔ I) hJ
  obtain ⟨NP, hNP⟩ := actualHP_eventually (I.colon {f}) hP
  apply actualHP_unique I hI _ (NJ + NP + d)
  exact colon_hilbert_polynomial_eventually I hI f hf _ _ NJ NP hNJ hNP

end PiExponentJets.W22

end OAI

end Source018_006

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertMultiplicityFiltration
section Source018_007


namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

noncomputable def actualMultiplicity (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (d : ℕ) : ℚ :=
  (actualHP I hI).coeff d * (d.factorial : ℚ)

theorem actualMultiplicity_congr {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (h : I = J) (d : ℕ) :
    actualMultiplicity I hI d = actualMultiplicity J hJ d := by
  unfold actualMultiplicity
  rw [actualHP_congr hI hJ h]

theorem actualMultiplicity_nonneg (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (d : ℕ)
    (hd : (actualHP I hI).natDegree ≤ d) : 0 ≤ actualMultiplicity I hI d := by
  obtain ⟨N, hN⟩ := actualHP_eventually I hI
  exact W27.quotient_eventual_hilbert_coefficient_nonneg I (actualHP I hI) (N+1) d
    (fun n hn => (hN n (by omega)).symm) hd

theorem actualMultiplicity_top
    (h : (⊤ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) (d : ℕ) :
    actualMultiplicity ⊤ h d = 0 := by
  simp -congrConsts only [actualMultiplicity, actualHP_top h, Polynomial.coeff_zero, zero_mul]

theorem actualMultiplicity_cyclic_step
    (I J : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {s : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous s)
    (hstep : J = I ⊔ Ideal.span {f})
    (hP : (I.colon {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (d : ℕ) (hd : (actualHP (I.colon {f}) hP).natDegree ≤ d) :
    actualMultiplicity I hI d =
      actualMultiplicity J hJ d + actualMultiplicity (I.colon {f}) hP d := by
  have hJs : (Ideal.span {f} ⊔ I).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by
    simpa -congrConsts only [hstep, sup_comm] using hJ
  have heq : Ideal.span {f} ⊔ I = J := (sup_comm _ _).trans hstep.symm
  unfold actualMultiplicity
  rw [actualHP_colon_step I hI f hf hJs hP, Polynomial.coeff_add,
    shiftHilbertPolynomial_top_coeff _ _ d hd, add_mul,
    actualHP_congr hJs hJ heq]

theorem rational_filtration_telescope (U V : ℕ → ℚ) :
    ∀ n : ℕ, (∀ i < n, U i = U (i+1) + V i) →
      U 0 = (∑ i ∈ Finset.range n, V i) + U n := by
  intro n
  induction n with
  | zero => intro _; simp -congrConsts
  | succ n ih =>
    intro hs
    have hprev := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [hprev, hs n (Nat.lt_succ_self n), Finset.sum_range_succ]
    ring

end PiExponentJets.W22

end OAI

end Source018_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.FiltrationLength
section Source018_008


namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem length_filtration_step (A B : Submodule R M) (hAB : A ≤ B) :
    Module.length R B = Module.length R A + Module.length R (B ⧸ A.submoduleOf B) := by
  have h := Module.length_eq_add_of_exact (A.submoduleOf B).subtype
    (A.submoduleOf B).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [(Submodule.submoduleOfEquivOfLe hAB).length_eq] at h
  exact h

theorem length_eq_sum_filtration
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1))
    (hzero : N 0 = ⊥) (n : ℕ) :
    Module.length R (N n) =
      ∑ i ∈ Finset.range n, Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := by
  induction n with
  | zero =>
    simp -congrConsts only [Finset.range_zero, Finset.sum_empty]
    have hlen := congrArg (fun A : Submodule R M => Module.length R A) hzero
    exact hlen.trans Module.length_eq_zero
  | succ n ih =>
    rw [length_filtration_step (N n) (N (n + 1)) (hmono n), ih,
      Finset.sum_range_succ]

theorem module_length_eq_sum_filtration
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1))
    (hzero : N 0 = ⊥) (n : ℕ) (htop : N n = ⊤) :
    Module.length R M =
      ∑ i ∈ Finset.range n, Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := by
  have hlen := congrArg (fun A : Submodule R M => Module.length R A) htop
  have hlen' : Module.length R (N n) = Module.length R M :=
    hlen.trans Module.length_top
  exact hlen'.symm.trans (length_eq_sum_filtration N hmono hzero n)

end PiExponentJets.W22

end OAI

end Source018_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalComponentDegree
section Source018_009


namespace OAI

namespace PiExponentJets.W22

open scoped Classical BigOperators

variable {R : Type*} [CommRing R]

theorem map_ideal_eq_top_of_not_le
    (P Q : Ideal R) [Q.IsPrime] (hPQ : ¬ P ≤ Q) :
    P.map (algebraMap R (Localization.AtPrime Q)) = ⊤ := by
  obtain ⟨x, hxP, hxQ⟩ := SetLike.not_le_iff_exists.mp hPQ
  have hu : IsUnit (algebraMap R (Localization.AtPrime Q) x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q x).mpr hxQ
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxP) hu

theorem localized_prime_factor_length_zero
    (P Q : Ideal R) [Q.IsPrime] (hPQ : ¬ P ≤ Q) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ P.map (algebraMap R (Localization.AtPrime Q))) = 0 := by
  rw [map_ideal_eq_top_of_not_le P Q hPQ]
  exact Module.length_eq_zero

theorem localized_prime_factor_length_one
    (Q : Ideal R) [Q.IsPrime] :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ Q.map (algebraMap R (Localization.AtPrime Q))) = 1 := by
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  let : IsSimpleModule (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime Q)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  exact Module.length_eq_one _ _

theorem prime_not_le_of_ne_minimal
    (I P Q : Ideal R) [P.IsPrime]
    (hQ : Q ∈ I.minimalPrimes) (hIP : I ≤ P) (hne : P ≠ Q) : ¬ P ≤ Q := by
  intro hPQ
  exact hne (le_antisymm hPQ (hQ.2 ⟨inferInstance, hIP⟩ hPQ))

theorem localized_prime_factor_length
    (I P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hQ : Q ∈ I.minimalPrimes) (hIP : I ≤ P) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ P.map (algebraMap R (Localization.AtPrime Q))) =
      if P = Q then 1 else 0 := by
  classical
  by_cases hPQ : P = Q
  · subst P
    simpa -congrConsts only [ite_true] using localized_prime_factor_length_one Q
  · rw [if_neg hPQ]
    exact localized_prime_factor_length_zero P Q
      (prime_not_le_of_ne_minimal I P Q hQ hIP hPQ)

theorem local_component_length_eq_prime_factor_count
    (I Q : Ideal R) [Q.IsPrime] (hQ : Q ∈ I.minimalPrimes)
    (N : ℕ → Submodule (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))))
    (hmono : ∀ i, N i ≤ N (i + 1)) (hzero : N 0 = ⊥)
    (n : ℕ) (htop : N n = ⊤)
    (P : ℕ → Ideal R) [∀ i, (P i).IsPrime]
    (hIP : ∀ i < n, I ≤ P i)
    (e : ∀ i < n,
      (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) ≃ₗ[Localization.AtPrime Q]
        (Localization.AtPrime Q ⧸ (P i).map (algebraMap R (Localization.AtPrime Q)))) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) =
      ∑ i ∈ Finset.range n, if P i = Q then 1 else 0 := by
  rw [module_length_eq_sum_filtration N hmono hzero n htop]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(e i (Finset.mem_range.mp hi)).length_eq]
  exact localized_prime_factor_length I (P i) Q hQ (hIP i (Finset.mem_range.mp hi))

end PiExponentJets.W22

end OAI

end Source018_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedCyclicFactor
section Source018_010


namespace OAI

namespace PiExponentJets.W22

variable {R : Type*} [CommRing R]

theorem map_colon_singleton_localization
    (S : Submonoid R) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization S L]
    (I : Ideal R) (f : R) :
    (I.colon {f}).map (algebraMap R L) =
      (I.map (algebraMap R L)).colon {algebraMap R L f} := by
  apply (IsLocalization.orderEmbedding S L).injective
  ext a
  change algebraMap R L a ∈ (I.colon {f}).map (algebraMap R L) ↔
    algebraMap R L a ∈ (I.map (algebraMap R L)).colon {algebraMap R L f}
  simp -congrConsts only [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul,
    IsLocalization.algebraMap_mem_map_algebraMap_iff S L, mul_assoc]

noncomputable def localizedCyclicFactorEquiv
    (S : Submonoid R) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization S L]
    (I : Ideal R) (f : R) :
    (L ⧸ (I.colon {f}).map (algebraMap R L)) ≃ₗ[L]
      (((I ⊔ Ideal.span {f}).map (algebraMap R L)) ⧸
        (I.map (algebraMap R L)).submoduleOf
          ((I ⊔ Ideal.span {f}).map (algebraMap R L))) := by
  rw [map_colon_singleton_localization S L, Ideal.map_sup,
    Ideal.map_span, Set.image_singleton]
  exact cyclicFactorEquiv (I.map (algebraMap R L)) (algebraMap R L f)

noncomputable def primeLocalizedCyclicFactorEquiv
    (Q : Ideal R) [Q.IsPrime] (I : Ideal R) (f : R) :
    (Localization.AtPrime Q ⧸ (I.colon {f}).map
      (algebraMap R (Localization.AtPrime Q))) ≃ₗ[Localization.AtPrime Q]
      (((I ⊔ Ideal.span {f}).map (algebraMap R (Localization.AtPrime Q))) ⧸
        (I.map (algebraMap R (Localization.AtPrime Q))).submoduleOf
          ((I ⊔ Ideal.span {f}).map (algebraMap R (Localization.AtPrime Q)))) :=
  localizedCyclicFactorEquiv Q.primeCompl (Localization.AtPrime Q) I f

end PiExponentJets.W22

end OAI

end Source018_010

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedFiltrationLength
section Source018_011


namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators Classical

variable {R : Type*} [CommRing R]

theorem localized_cyclic_filtration_length
    (I Q : Ideal R) [Q.IsPrime] (hQ : Q ∈ I.minimalPrimes)
    (J : ℕ → Ideal R) (hmono : ∀ i, J i ≤ J (i + 1))
    (hstart : J 0 = I) (n : ℕ) (hend : J n = ⊤)
    (f : ℕ → R)
    (hstep : ∀ i < n, J (i + 1) = J i ⊔ Ideal.span {f i})
    (hprime : ∀ i < n, ((J i).colon {f i}).IsPrime) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) =
      ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0 := by
  let L := Localization.AtPrime Q
  let N : ℕ → Ideal L := fun i => (J i).map (algebraMap R L)
  have hNmono : ∀ i, N i ≤ N (i + 1) := fun i => Ideal.map_mono (hmono i)
  have hNtop : N n = ⊤ := by simp -congrConsts only [N, hend, Ideal.map_top]
  have hstartlen := congrArg
    (fun A : Ideal R => Module.length L (L ⧸ A.map (algebraMap R L))) hstart
  have hlen := quotient_length_eq_sum_of_last_top N hNmono n hNtop
  have hbase : I ≤ J 0 := hstart.symm.le
  have hIle : ∀ i, I ≤ J i := fun i =>
    hbase.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  calc
    _ = Module.length L (L ⧸ N 0) := hstartlen.symm
    _ = ∑ i ∈ Finset.range n,
        Module.length L (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := hlen
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      let := hprime i hin
      have hIP : I ≤ (J i).colon {f i} := by
        intro a ha
        apply Submodule.mem_colon_singleton.mpr
        exact (J i).mul_mem_right (f i) (hIle i ha)
      have heq : Module.length L (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) =
          Module.length L (L ⧸ ((J i).colon {f i}).map (algebraMap R L)) := by
        have htransport := congrArg
          (fun K : Ideal R => Module.length L
            (↥(K.map (algebraMap R L)) ⧸
              ((J i).map (algebraMap R L)).submoduleOf (K.map (algebraMap R L))))
          (hstep i hin)
        exact htransport.trans
          (primeLocalizedCyclicFactorEquiv Q (J i) (f i)).symm.length_eq
      rw [heq]
      exact localized_prime_factor_length I ((J i).colon {f i}) Q hQ hIP

end PiExponentJets.W22

end OAI

end Source018_011

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousPrimeFiltration
section Source018_012


namespace OAI

namespace PiExponentJets.W22

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

def HomogeneousPrimeStep (I J : Ideal (MvPolynomial σ k)) : Prop :=
  I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) ∧
    ∃ (d : ℕ) (f : MvPolynomial σ k), f.IsHomogeneous d ∧ f ∉ I ∧
      (I.colon {f}).IsPrime ∧ J = I ⊔ Ideal.span {f}

theorem HomogeneousPrimeStep.homogeneous {I J : Ideal (MvPolynomial σ k)}
    (h : HomogeneousPrimeStep I J) :
    J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  obtain ⟨hI, d, f, hf, _, _, rfl⟩ := h
  apply hI.sup
  apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ k)
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ⟨d, hf⟩

theorem HomogeneousPrimeStep.lt {I J : Ideal (MvPolynomial σ k)}
    (h : HomogeneousPrimeStep I J) : I < J := by
  obtain ⟨_, d, f, _, hfI, _, rfl⟩ := h
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hm : f ∈ I ⊔ Ideal.span {f} :=
    (show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right)
      (Ideal.subset_span (by simp -congrConsts))
  exact hfI (by simpa -congrConsts only [← heq] using hm)

theorem HomogeneousPrimeStep.isQuotientEquivQuotientPrime
    {I J : Ideal (MvPolynomial σ k)} (h : HomogeneousPrimeStep I J) :
    I.IsQuotientEquivQuotientPrime J := by
  obtain ⟨_, d, f, _, _, hp, rfl⟩ := h
  exact ⟨le_sup_left, ⟨⟨I.colon {f}, hp⟩, ⟨(cyclicFactorEquiv I f).symm⟩⟩⟩

variable [Finite σ]

theorem exists_homogeneous_prime_filtration
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ s : RelSeries {(A, B) | HomogeneousPrimeStep (k := k) (σ := σ) A B},
      s.head = I ∧ s.last = ⊤ := by
  let r : Set (Ideal (MvPolynomial σ k) × Ideal (MvPolynomial σ k)) :=
    {(A, B) | HomogeneousPrimeStep A B}
  have ht : (⊤ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) ∧
      ∃ s : RelSeries r, s.head = I ∧ s.last = ⊤ := by
    refine WellFoundedGT.induction_top
      ⟨I, hI, RelSeries.singleton r I, rfl, rfl⟩ ?_
    rintro J hJtop ⟨hJ, s, hshead, hslast⟩
    obtain ⟨d, f, hf, hfJ, hp⟩ := exists_homogeneous_prime_colon J hJ hJtop
    have hstep : HomogeneousPrimeStep J (J ⊔ Ideal.span {f}) :=
      ⟨hJ, d, f, hf, hfJ, hp, rfl⟩
    refine ⟨J ⊔ Ideal.span {f}, hstep.lt, hstep.homogeneous,
      s.snoc (J ⊔ Ideal.span {f}) (by
        change HomogeneousPrimeStep s.last (J ⊔ Ideal.span {f})
        simpa -congrConsts only [hslast] using hstep), ?_, by simp -congrConsts only [RelSeries.last_snoc]⟩
    simpa -congrConsts using hshead
  exact ht.2

end PiExponentJets.W22

end OAI

end Source018_012

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousComponentLength
section Source018_013


namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Finite σ]

theorem exists_homogeneous_cyclic_filtration_nat
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    ∃ (n : ℕ) (J : ℕ → Ideal (MvPolynomial σ k))
      (f : ℕ → MvPolynomial σ k) (d : ℕ → ℕ),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = I ∧ J n = ⊤ ∧
      ∀ i < n, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) ∧
        (f i).IsHomogeneous (d i) ∧ f i ∉ J i ∧
        ((J i).colon {f i}).IsPrime ∧ J (i + 1) = J i ⊔ Ideal.span {f i} := by
  classical
  obtain ⟨s, hshead, hslast⟩ := exists_homogeneous_prime_filtration I hI
  have hsmono : Monotone s :=
    (Fin.strictMono_iff_lt_succ.mpr fun i => (s.step i).lt).monotone
  let J : ℕ → Ideal (MvPolynomial σ k) := fun i =>
    s ⟨min i s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hd : ∀ i : Fin s.length, ∃ (d : ℕ) (f : MvPolynomial σ k),
      f.IsHomogeneous d ∧ f ∉ s i.castSucc ∧
        ((s i.castSucc).colon {f}).IsPrime ∧
        s i.succ = s i.castSucc ⊔ Ideal.span {f} := fun i => (s.step i).2
  let degrees : Fin s.length → ℕ := fun i => (hd i).choose
  let generators : Fin s.length → MvPolynomial σ k := fun i => (hd i).choose_spec.choose
  let f : ℕ → MvPolynomial σ k := fun i =>
    if hi : i < s.length then generators ⟨i, hi⟩ else 0
  let d : ℕ → ℕ := fun i => if hi : i < s.length then degrees ⟨i, hi⟩ else 0
  refine ⟨s.length, J, f, d, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hsmono
    exact min_le_min_right s.length (Nat.le_succ i)
  · change s.head = I
    exact hshead
  · simpa -congrConsts only [J, min_self, RelSeries.last, Fin.last] using hslast
  · intro i hi
    have hfi := (hd ⟨i, hi⟩).choose_spec.choose_spec
    have hleft : J i = s (Fin.castSucc ⟨i, hi⟩) := by
      apply congrArg s
      apply Fin.ext
      exact min_eq_left (Nat.le_of_lt hi)
    have hright : J (i + 1) = s (Fin.succ ⟨i, hi⟩) := by
      apply congrArg s
      apply Fin.ext
      exact min_eq_left (Nat.succ_le_of_lt hi)
    simpa -congrConsts only [f, d, dif_pos hi, degrees, generators, hleft, hright] using
      And.intro (s.step ⟨i, hi⟩).1 hfi

theorem exists_homogeneous_component_length_count
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) :
    ∃ (n : ℕ) (J : ℕ → Ideal (MvPolynomial σ k))
      (f : ℕ → MvPolynomial σ k) (d : ℕ → ℕ),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = I ∧ J n = ⊤ ∧
      (∀ i < n, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) ∧
        (f i).IsHomogeneous (d i) ∧ f i ∉ J i ∧
        ((J i).colon {f i}).IsPrime ∧ J (i + 1) = J i ⊔ Ideal.span {f i}) ∧
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ I.map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) =
        ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0 := by
  obtain ⟨n, J, f, d, hmono, hstart, hend, hstep⟩ :=
    exists_homogeneous_cyclic_filtration_nat I hI
  refine ⟨n, J, f, d, hmono, hstart, hend, hstep, ?_⟩
  exact localized_cyclic_filtration_length I Q hQ J hmono hstart n hend f
    (fun i hi => (hstep i hi).2.2.2.2) (fun i hi => (hstep i hi).2.2.2.1)

end PiExponentJets.W22

end OAI

end Source018_013

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ComponentMultiplicityBound
section Source018_014


namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem component_multiplicity_bound
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) (v : σ) (hv : MvPolynomial.X v ∉ Q)
    (hdegree : (actualHP Q hQhom).natDegree = (actualHP I hI).natDegree) :
    ∃ m : ℕ,
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ I.map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m ∧
      1 ≤ actualMultiplicity Q hQhom (actualHP I hI).natDegree ∧
      (m : ℚ) * actualMultiplicity Q hQhom (actualHP I hI).natDegree ≤
        actualMultiplicity I hI (actualHP I hI).natDegree := by
  classical
  obtain ⟨n, J, f, degrees, hmono, hstart, hend, hdata, hlength⟩ :=
    exists_homogeneous_component_length_count I Q hI hQ
  let D := (actualHP I hI).natDegree
  have hJ : ∀ i, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    intro i
    by_cases hi : i < n
    · exact (hdata i hi).1
    · have heq : J i = ⊤ := by
        apply top_unique
        rw [← hend]
        exact (monotone_nat_of_le_succ hmono) (Nat.le_of_not_gt hi)
      rw [heq]
      exact Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
  have hIle : ∀ i, I ≤ J i := fun i =>
    hstart.symm.le.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  let P : Fin n → Ideal (MvPolynomial σ k) := fun i => (J i).colon {f i}
  have hP : ∀ i : Fin n, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) :=
    fun i => homogeneous_colon_singleton (J i) (hJ i) (hdata i i.isLt).2.1
  have hIP : ∀ i : Fin n, I ≤ P i := fun i =>
    (hIle i).trans (ideal_le_colon_singleton (J i) (f i))
  have hPdeg : ∀ i : Fin n, (actualHP (P i) (hP i)).natDegree ≤ D :=
    fun i => actualHP_natDegree_antitone hI (hP i) (hIP i)
  let U : ℕ → ℚ := fun i => actualMultiplicity (J i) (hJ i) D
  let V : ℕ → ℚ := fun i =>
    if hi : i < n then actualMultiplicity (P ⟨i, hi⟩) (hP ⟨i, hi⟩) D else 0
  have hUstep : ∀ i < n, U i = U (i+1) + V i := by
    intro i hi
    simp -congrConsts only [U, V, dif_pos hi]
    exact actualMultiplicity_cyclic_step (J i) (J (i+1)) (hJ i) (hJ (i+1))
      (f i) (hdata i hi).2.1 (hdata i hi).2.2.2.2 (hP ⟨i, hi⟩) D (hPdeg ⟨i, hi⟩)
  have hUzero : U 0 = actualMultiplicity I hI D :=
    actualMultiplicity_congr (hJ 0) hI hstart D
  have hUend : U n = 0 := by
    have htop := Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
    exact (actualMultiplicity_congr (hJ n) htop hend D).trans (actualMultiplicity_top htop D)
  have hsum : actualMultiplicity I hI D = ∑ i ∈ Finset.range n, V i := by
    have ht := rational_filtration_telescope U V n hUstep
    rw [hUzero, hUend, add_zero] at ht
    exact ht
  let m : ℕ := ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0
  have hm : Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m := by
    rw [hlength]
    simp -congrConsts only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpositive : 1 ≤ actualMultiplicity Q hQhom D := by
    obtain ⟨N, hN⟩ := actualHP_eventually Q hQhom
    exact W27.prime_eventual_hilbert_coefficient_ge_one Q v hv (actualHP Q hQhom)
      (N+1) D (fun t ht => (hN t (by omega)).symm) hdegree
  refine ⟨m, hm, hpositive, ?_⟩
  rw [hsum]
  have hmcast : (m : ℚ) =
      ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then (1 : ℚ) else 0 := by
    simp -congrConsts only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hmcast, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  simp -congrConsts only [V, dif_pos hin]
  by_cases heq : (J i).colon {f i} = Q
  · rw [if_pos heq, one_mul]
    exact le_of_eq (actualMultiplicity_congr (hP ⟨i, hin⟩) hQhom heq D).symm
  · rw [if_neg heq, zero_mul]
    exact actualMultiplicity_nonneg (P ⟨i, hin⟩) (hP ⟨i, hin⟩) D (hPdeg ⟨i, hin⟩)

end PiExponentJets.W22

end OAI

end Source018_014

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertDimension
section Source018_015


namespace OAI

namespace PiExponentJets.W24

section OrderLifting

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

theorem exists_chain_lift_last (f : α → β) (hs : Function.Surjective f)
    (hu : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b)
    (p : LTSeries β) :
    ∃ q : LTSeries α, q.length = p.length ∧ f q.last = p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton b =>
      obtain ⟨a, ha⟩ := hs b
      exact ⟨RelSeries.singleton _ a, rfl, ha⟩
  | snoc p b hb ih =>
      obtain ⟨q, hlen, hlast⟩ := ih
      obtain ⟨a, ha, hab⟩ := hu q.last b (hlast.symm ▸ hb)
      refine ⟨q.snoc a ha, ?_, ?_⟩
      · simp -congrConsts only [RelSeries.snoc_length, hlen]
      · simpa -congrConsts only [RelSeries.last_snoc] using hab

theorem krullDim_le_of_goingUp (f : α → β) (hs : Function.Surjective f)
    (hu : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b) :
    Order.krullDim β ≤ Order.krullDim α := by
  unfold Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨q, hlen, _⟩ := exists_chain_lift_last f hs hu p
  exact hlen ▸ le_iSup (fun q : LTSeries α => (q.length : WithBot ℕ∞)) q

end OrderLifting

section IntegralDimension

variable {A B : Type*} [CommRing A] [CommRing B]

theorem ringKrullDim_eq_of_integral_injective (f : A →+* B)
    (hf : Function.Injective f) (hi : f.IsIntegral) :
    ringKrullDim B = ringKrullDim A := by
  let : Algebra A B := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  let c : PrimeSpectrum B → PrimeSpectrum A :=
    fun p => ⟨p.asIdeal.comap f, inferInstance⟩
  have hc : StrictMono c := by
    intro p q hpq
    obtain ⟨hpq', x, hxq, hxp⟩ := SetLike.lt_iff_le_and_exists.mp (show p.asIdeal < q.asIdeal from hpq)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hpq' ⟨hxq, hxp⟩
      (Algebra.IsIntegral.isIntegral x)
  have hs : Function.Surjective c := by
    intro p
    obtain ⟨q, _, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      p.asIdeal (⊥ : Ideal B) (by
        change RingHom.ker f ≤ p.asIdeal
        rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
        exact bot_le)
    exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩
  have hu : ∀ a b, c a < b → ∃ a', a < a' ∧ c a' = b := by
    intro a b hab
    obtain ⟨q, haq, hq, hqb⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    refine ⟨⟨q, hq⟩, lt_of_le_of_ne haq ?_, PrimeSpectrum.ext hqb⟩
    intro heq
    have he : c a = b := by
      rw [heq]
      exact PrimeSpectrum.ext hqb
    exact hab.ne he
  exact le_antisymm (Order.krullDim_le_of_strictMono c hc)
    (krullDim_le_of_goingUp c hs hu)

end IntegralDimension

variable (k R : Type*) [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
  [Algebra.FiniteType k R]

theorem exists_finite_normalization_with_dimension :
    ∃ s : ℕ, ∃ g : MvPolynomial (Fin s) k →ₐ[k] R,
      Function.Injective g ∧ g.Finite ∧ ringKrullDim R = (s : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  refine ⟨s, g, hg, hfin, ?_⟩
  have hd := ringKrullDim_eq_of_integral_injective g.toRingHom hg hfin.to_isIntegral
  simpa -congrConsts only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_natCard, Nat.card_fin, zero_add, WithBot.coe_natCast] using hd

end PiExponentJets.W24

end OAI

end Source018_015

-- Source: OAI.NumberTheory.PiExponent.Geometry.NormalizationGrowth
section Source018_016


namespace OAI

namespace PiExponentJets.W24

open MvPolynomial

section Substitution

variable {k σ τ : Type*} [CommSemiring k]

theorem totalDegree_aeval_le (F : τ → MvPolynomial σ k) (D : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ D) (p : MvPolynomial τ k) :
    (aeval F p).totalDegree ≤ p.totalDegree * D := by
  classical
  have hm (d : τ →₀ ℕ) (c : k) :
      (aeval F (monomial d c)).totalDegree ≤ (d.sum fun _ e => e) * D := by
    rw [aeval_monomial, Finsupp.prod]
    calc
      (algebraMap k (MvPolynomial σ k) c *
          ∏ i ∈ d.support, F i ^ d i).totalDegree
          ≤ (∏ i ∈ d.support, F i ^ d i).totalDegree := by
            simpa -congrConsts only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add] using
              totalDegree_mul (C c) (∏ i ∈ d.support, F i ^ d i)
      _ ≤ ∑ i ∈ d.support, (F i ^ d i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow (F i) (d i)).trans (Nat.mul_le_mul_left _ (hF i))
      _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
  have he : aeval F p = ∑ d ∈ p.support, aeval F (monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [he]
  exact totalDegree_finsetSum_le fun d hd =>
    (hm d (p.coeff d)).trans (Nat.mul_le_mul_right D (le_totalDegree hd))

end Substitution

variable {k σ : Type*} [Field k] [Finite σ]

noncomputable def quotientDegreeFiltration (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ I) :=
  (restrictTotalDegree σ k n).map (Ideal.Quotient.mkₐ k I).toLinearMap

noncomputable instance quotientDegreeFiltration_finite (I : Ideal (MvPolynomial σ k))
    (n : ℕ) : Module.Finite k (quotientDegreeFiltration I n) := by
  unfold quotientDegreeFiltration
  infer_instance

omit [Finite σ] in
theorem normalization_mem_quotientDegreeFiltration {τ : Type*}
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (F : τ → MvPolynomial σ k)
    (hF : ∀ i, Ideal.Quotient.mk I (F i) = g (X i))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D)
    (n : ℕ) (p : MvPolynomial τ k) (hp : p.totalDegree ≤ n) :
    g p ∈ quotientDegreeFiltration I (n * D) := by
  have he : (Ideal.Quotient.mkₐ k I).comp (aeval F) = g := by
    ext i
    simp -congrConsts only [AlgHom.comp_apply, aeval_X]
    exact hF i
  refine Submodule.mem_map.mpr ⟨aeval F p,
    (mem_restrictTotalDegree σ _ _).mpr
      ((totalDegree_aeval_le F D hD p).trans (Nat.mul_le_mul_right D hp)), ?_⟩
  exact AlgHom.congr_fun he p

theorem normalization_lower_growth {τ : Type*} [Fintype τ]
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) :
    ∃ D : ℕ, ∀ n : ℕ,
      Module.finrank k (restrictTotalDegree τ k n) ≤
        Module.finrank k (quotientDegreeFiltration I (n * D)) := by
  classical
  choose F hF using fun i : τ => Ideal.Quotient.mk_surjective (g (X i))
  let D := Finset.univ.sup fun i => (F i).totalDegree
  have hD : ∀ i, (F i).totalDegree ≤ D := fun i =>
    Finset.le_sup (f := fun j : τ => (F j).totalDegree) (Finset.mem_univ i)
  refine ⟨D, fun n => ?_⟩
  let L : restrictTotalDegree τ k n →ₗ[k] quotientDegreeFiltration I (n * D) :=
    { toFun := fun p => ⟨g p, normalization_mem_quotientDegreeFiltration I g F hF D hD
        n p ((mem_restrictTotalDegree τ _ _).mp p.property)⟩
      map_add' := fun p q => Subtype.ext (g.map_add p q)
      map_smul' := fun c p => Subtype.ext (g.toLinearMap.map_smul c p) }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro p q hpq
  exact Subtype.ext (hg (congrArg Subtype.val hpq))

end PiExponentJets.W24

end OAI

end Source018_016

-- Source: OAI.NumberTheory.PiExponent.Geometry.FiniteNormalizationGrowth
section Source019_000


namespace OAI

namespace PiExponentJets.W29

open MvPolynomial Submodule
open scoped BigOperators

section CoefficientPieces

variable {k R τ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype τ] {m : ℕ}

noncomputable def boundedCoefficientMap (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) :
    (Fin m → restrictTotalDegree τ k n) →ₗ[k] R where
  toFun p := ∑ j, g (p j) * e j
  map_add' p q := by simp -congrConsts [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp -congrConsts [map_smul, Finset.smul_sum]

noncomputable def generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) : Submodule k R :=
  LinearMap.range (boundedCoefficientMap g e n)

omit [Fintype τ] in
lemma mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R)
    (n : ℕ) (r : R) : r ∈ generatorPiece g e n ↔
      ∃ p : Fin m → MvPolynomial τ k,
        (∀ j, (p j).totalDegree ≤ n) ∧ (∑ j, g (p j) * e j) = r := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun j => p j, fun j => (mem_restrictTotalDegree τ _ _).mp (p j).property, rfl⟩
  · rintro ⟨p, hp, hpr⟩
    exact ⟨fun j => ⟨p j, (mem_restrictTotalDegree τ _ _).mpr (hp j)⟩, hpr⟩

omit [Fintype τ] in
lemma generatorPiece_mono (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R) :
    Monotone (generatorPiece g e) := by
  intro a b hab r hr
  obtain ⟨p, hp, hpr⟩ := (mem_generatorPiece g e a r).mp hr
  exact (mem_generatorPiece g e b r).mpr ⟨p, fun j => (hp j).trans hab, hpr⟩

noncomputable instance generatorPiece_finite (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) : Module.Finite k (generatorPiece g e n) := by
  unfold generatorPiece
  infer_instance

lemma finrank_generatorPiece_le (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (n : ℕ) :
    Module.finrank k (generatorPiece g e n) ≤
      m * Module.finrank k (restrictTotalDegree τ k n) := by
  calc
    Module.finrank k (generatorPiece g e n) ≤
        Module.finrank k (Fin m → restrictTotalDegree τ k n) :=
      LinearMap.finrank_range_le (boundedCoefficientMap g e n)
    _ = m * Module.finrank k (restrictTotalDegree τ k n) := by
      rw [Module.finrank_pi_fintype]
      simp -congrConsts

omit [Fintype τ] in
lemma mul_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R) (e : Fin m → R)
    (x : R) (A : Fin m → Fin m → MvPolynomial τ k) (D : ℕ)
    (hA : ∀ j, x * e j = ∑ l, g (A j l) * e l)
    (hD : ∀ j l, (A j l).totalDegree ≤ D)
    {n : ℕ} {r : R} (hr : r ∈ generatorPiece g e n) :
    x * r ∈ generatorPiece g e (n + D) := by
  classical
  obtain ⟨p, hp, rfl⟩ := (mem_generatorPiece g e n r).mp hr
  apply (mem_generatorPiece g e (n + D) _).mpr
  refine ⟨fun l => ∑ j, p j * A j l, ?_, ?_⟩
  · intro l
    exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul (p j) (A j l)).trans (Nat.add_le_add (hp j) (hD j l))
  · simp -congrConsts only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∑ l, g (p j) * g (A j l) * e l) =
          g (p j) * (∑ l, g (A j l) * e l) := by
            simp -congrConsts only [Finset.mul_sum, mul_assoc]
      _ = x * (g (p j) * e j) := by rw [← hA j]; ring

end CoefficientPieces

section FiniteMatrices

variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Fintype σ]

theorem finite_multiplication_matrices (g : MvPolynomial τ k →ₐ[k] R)
    (hfin : g.Finite) (x : σ → R) :
    ∃ (m D E : ℕ) (e : Fin m → R)
      (A : σ → Fin m → Fin m → MvPolynomial τ k),
      (∀ i j, x i * e j = ∑ l, g (A i j l) * e l) ∧
      (∀ i j l, (A i j l).totalDegree ≤ D) ∧
      (1 : R) ∈ generatorPiece g e E := by
  classical
  let : Algebra (MvPolynomial τ k) R := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial τ k) R := hfin
  obtain ⟨m, e, he⟩ := Module.Finite.exists_fin (R := MvPolynomial τ k) (M := R)
  have hex (r : R) : ∃ p : Fin m → MvPolynomial τ k, ∑ j, g (p j) * e j = r := by
    have hr : r ∈ Submodule.span (MvPolynomial τ k) (Set.range e) := by rw [he]; trivial
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hr
    refine ⟨p, ?_⟩
    change (∑ j, g (p j) * e j) = r at hp
    exact hp
  choose A hA using fun i j => hex (x i * e j)
  obtain ⟨p, hp⟩ := hex 1
  let D := Finset.univ.sup fun i => Finset.univ.sup fun j =>
    Finset.univ.sup fun l => (A i j l).totalDegree
  let E := Finset.univ.sup fun j => (p j).totalDegree
  refine ⟨m, D, E, e, A, fun i j => (hA i j).symm, ?_, ?_⟩
  · intro i j l
    calc
      (A i j l).totalDegree
          ≤ Finset.univ.sup (fun l => (A i j l).totalDegree) :=
            Finset.le_sup (f := fun l => (A i j l).totalDegree) (Finset.mem_univ l)
      _ ≤ Finset.univ.sup (fun j => Finset.univ.sup (fun l => (A i j l).totalDegree)) :=
            Finset.le_sup (f := fun j => Finset.univ.sup
              (fun l => (A i j l).totalDegree)) (Finset.mem_univ j)
      _ ≤ D := Finset.le_sup (f := fun i => Finset.univ.sup
          (fun j => Finset.univ.sup (fun l => (A i j l).totalDegree)))
          (Finset.mem_univ i)
  · exact (mem_generatorPiece g e E 1).mpr
      ⟨p, fun j => Finset.le_sup (f := fun j => (p j).totalDegree)
        (Finset.mem_univ j), hp⟩

end FiniteMatrices

section Propagation

variable {k R σ τ : Type*} [Field k] [CommRing R] [Algebra k R]
  {m D E : ℕ}

lemma variable_pow_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    {n : ℕ} {r : R} (hr : r ∈ generatorPiece g e n) (i : σ) (a : ℕ) :
    r * f (X i) ^ a ∈ generatorPiece g e (n + a * D) := by
  induction a with
  | zero => simpa -congrConsts using hr
  | succ a ih =>
    have h := mul_mem_generatorPiece g e (f (X i)) (A i) D (hA i) (hD i) ih
    have hdeg : n + (a + 1) * D = n + a * D + D := by ring
    rw [hdeg]
    simpa -congrConsts only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma monomial_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    (h1 : (1 : R) ∈ generatorPiece g e E) (a : σ →₀ ℕ) (c : k) :
    f (monomial a c) ∈ generatorPiece g e (E + (a.sum fun _ e => e) * D) := by
  classical
  induction a using Finsupp.induction with
  | zero =>
    have h := (generatorPiece g e E).smul_mem c h1
    simpa -congrConsts only [Finsupp.sum_zero_index, zero_mul, add_zero, ← C_apply,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def, mul_one] using h
  | single_add i a b hbi ha ih =>
    have h := variable_pow_mem_generatorPiece g e f A hA hD ih i a
    have hsum : (Finsupp.single i a + b).sum (fun _ e => e) =
        a + b.sum (fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by rfl)]
    have hdeg : E + ((Finsupp.single i a + b).sum fun _ e => e) * D =
        E + (b.sum fun _ e => e) * D + a * D := by
      rw [hsum]
      ring
    rw [hdeg, monomial_single_add, map_mul, map_pow]
    simpa -congrConsts only [mul_comm] using h

lemma polynomial_mem_generatorPiece (g : MvPolynomial τ k →ₐ[k] R)
    (e : Fin m → R) (f : MvPolynomial σ k →ₐ[k] R)
    (A : σ → Fin m → Fin m → MvPolynomial τ k)
    (hA : ∀ i j, f (X i) * e j = ∑ l, g (A i j l) * e l)
    (hD : ∀ i j l, (A i j l).totalDegree ≤ D)
    (h1 : (1 : R) ∈ generatorPiece g e E) (p : MvPolynomial σ k) :
    f p ∈ generatorPiece g e (E + p.totalDegree * D) := by
  classical
  have he : f p = ∑ a ∈ p.support, f (monomial a (p.coeff a)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  exact generatorPiece_mono g e
    (Nat.add_le_add_left (Nat.mul_le_mul_right D (le_totalDegree ha)) E)
    (monomial_mem_generatorPiece g e f A hA hD h1 a (p.coeff a))

end Propagation

variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]

theorem finite_normalization_upper_growth
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial τ k →ₐ[k] (MvPolynomial σ k ⧸ I)) (hfin : g.Finite) :
    ∃ C E : ℕ, 0 < C ∧ ∀ n : ℕ,
      Module.finrank k (W24.quotientDegreeFiltration I n) ≤
        C * Module.finrank k (restrictTotalDegree τ k (C * n + E)) := by
  classical
  let f := Ideal.Quotient.mkₐ k I
  obtain ⟨m, D, E, e, A, hA, hD, h1⟩ :=
    finite_multiplication_matrices g hfin (fun i : σ => f (X i))
  let C := max (max m D) 1
  have hmC : m ≤ C := (le_max_left m D).trans (le_max_left _ _)
  have hDC : D ≤ C := (le_max_right m D).trans (le_max_left _ _)
  refine ⟨C, E, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hle : W24.quotientDegreeFiltration I n ≤ generatorPiece g e (C * n + E) := by
    rintro r ⟨p, hp, rfl⟩
    have hpdeg := (mem_restrictTotalDegree σ n p).mp hp
    apply generatorPiece_mono g e
      (show E + p.totalDegree * D ≤ C * n + E by
        have hmul := Nat.mul_le_mul hpdeg hDC
        simpa -congrConsts only [Nat.mul_comm, Nat.add_comm] using Nat.add_le_add_left hmul E)
    exact polynomial_mem_generatorPiece g e f A hA hD h1 p
  calc
    Module.finrank k (W24.quotientDegreeFiltration I n)
        ≤ Module.finrank k (generatorPiece g e (C * n + E)) :=
          Submodule.finrank_mono hle
    _ ≤ m * Module.finrank k (restrictTotalDegree τ k (C * n + E)) :=
      finrank_generatorPiece_le g e _
    _ ≤ C * Module.finrank k (restrictTotalDegree τ k (C * n + E)) :=
      Nat.mul_le_mul_right _ hmC

end PiExponentJets.W29

end OAI

end Source019_000

-- Source: OAI.NumberTheory.PiExponent.Polynomials.HomogeneousQuotientDimension
section Source019_001


namespace OAI

noncomputable section
namespace PiExponentJets.W25

open MvPolynomial
open PiExponentJets.W64
open DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

def quotientDegreeProjection (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (n : ℕ) :
    (MvPolynomial σ k ⧸ I) →ₗ[k] (MvPolynomial σ k ⧸ I) :=
  (I.restrictScalars k).liftQ
    ((Ideal.Quotient.mkₐ k I).toLinearMap.comp
      (GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule σ k) n)) (by
    intro p hp
    change Ideal.Quotient.mk I
      (GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule σ k) n p) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.IsHomogeneous.mem_iff
      (MvPolynomial.homogeneousSubmodule σ k) hI).mp hp n)

@[simp] theorem quotientDegreeProjection_mk (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (n : ℕ)
    (p : MvPolynomial σ k) :
    quotientDegreeProjection I hI n (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk I
        (GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule σ k) n p) := rfl

theorem quotientDegreeProjection_of_mem (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (n m : ℕ) (x : MvPolynomial σ k ⧸ I) (hx : x ∈ quotientSection I m) :
    quotientDegreeProjection I hI n x = if n = m then x else 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  change quotientDegreeProjection I hI n (Ideal.Quotient.mk I p) = _
  rw [quotientDegreeProjection_mk, GradedAlgebra.proj_apply]
  by_cases hnm : n = m
  · subst n
    rw [DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ k) hp]
    simp -congrConsts
  · rw [DirectSum.decompose_of_mem_ne (MvPolynomial.homogeneousSubmodule σ k) hp
      (Ne.symm hnm)]
    simp -congrConsts [hnm]

theorem quotientSection_iSupIndep (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    iSupIndep (quotientSection I) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have hcalc : quotientDegreeProjection I hI i (∑ j ∈ s, v j) = v i := by
    rw [map_sum]
    calc
      ∑ j ∈ s, quotientDegreeProjection I hI i (v j) =
          ∑ j ∈ s, if i = j then v j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact quotientDegreeProjection_of_mem I hI i j (v j) (hv j hj)
      _ = v i := by simp -congrConsts [hi]
  rw [hsum, map_zero] at hcalc
  exact hcalc.symm

theorem quotientSection_iSup_eq_top (I : Ideal (MvPolynomial σ k)) :
    (⨆ n, quotientSection I n) = ⊤ := by
  simp -congrConsts only [quotientSection, ← Submodule.map_iSup]
  rw [(DirectSum.Decomposition.isInternal
    (MvPolynomial.homogeneousSubmodule σ k)).submodule_iSup_eq_top]
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective k I)

theorem quotientSection_isInternal (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    DirectSum.IsInternal (quotientSection I) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (quotientSection_iSupIndep I hI) (quotientSection_iSup_eq_top I)

def homogeneousQuotientDirectSumEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (⨁ n : ℕ, quotientSection I n) ≃ₗ[k] (MvPolynomial σ k ⧸ I) :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (quotientSection I))
    (quotientSection_isInternal I hI)

theorem quotientSection_bounded_iSup_eq_top (I : Ideal (MvPolynomial σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    (⨆ n : Fin (B+1), quotientSection I n.val) = ⊤ := by
  rw [← quotientSection_iSup_eq_top I]
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (quotientSection I) n.val
  · apply iSup_le
    intro n
    by_cases hn : n < B+1
    · exact le_iSup (fun j : Fin (B+1) => quotientSection I j.val) ⟨n, hn⟩
    · rw [hzero n (Nat.lt_of_succ_le (Nat.le_of_not_lt hn))]
      exact bot_le

def boundedHomogeneousQuotientEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    (⨁ n : Fin (B+1), quotientSection I n.val) ≃ₗ[k] (MvPolynomial σ k ⧸ I) :=
  LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun n : Fin (B+1) => quotientSection I n.val))
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((quotientSection_iSupIndep I hI).comp Fin.val_injective)
      (quotientSection_bounded_iSup_eq_top I B hzero))

variable [Finite σ]

theorem homogeneousQuotient_finite (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    Module.Finite k (MvPolynomial σ k ⧸ I) :=
  Module.Finite.equiv (boundedHomogeneousQuotientEquiv I hI B hzero)

theorem homogeneousQuotient_finrank_eq_sum (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (B : ℕ)
    (hzero : ∀ n, B < n → quotientSection I n = ⊥) :
    Module.finrank k (MvPolynomial σ k ⧸ I) =
      ∑ n : Fin (B+1), Module.finrank k (quotientSection I n.val) := by
  rw [← (boundedHomogeneousQuotientEquiv I hI B hzero).finrank_eq,
    Module.finrank_directSum]

end PiExponentJets.W25

end

end OAI

end Source019_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CumulativeHilbertSections
section Source019_002


namespace OAI

noncomputable section
namespace PiExponentJets.W25

open MvPolynomial DirectSum
open PiExponentJets.W24 PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k]

theorem restrictTotalDegree_eq_iSup_homogeneous (n : ℕ) :
    restrictTotalDegree σ k n =
      ⨆ j : Fin (n + 1), homogeneousSubmodule σ k j.val := by
  classical
  apply le_antisymm
  · intro p hp
    have hpdegree : p.totalDegree ≤ n := (mem_restrictTotalDegree σ _ _).mp hp
    have hsum : (∑ j ∈ Finset.range (p.totalDegree + 1), homogeneousComponent j p) ∈
        ⨆ j : Fin (n + 1), homogeneousSubmodule σ k j.val := by
      apply Submodule.sum_mem
      intro j hj
      have hjdegree : j ≤ n :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hpdegree
      exact (le_iSup (fun a : Fin (n + 1) => homogeneousSubmodule σ k a.val)
        ⟨j, Nat.lt_succ_of_le hjdegree⟩) (homogeneousComponent_mem j p)
    simpa -congrConsts only [sum_homogeneousComponent] using hsum
  · apply iSup_le
    intro j p hp
    apply (mem_restrictTotalDegree σ _ _).mpr
    exact (show p.IsHomogeneous j.val from hp).totalDegree_le.trans
      (Nat.le_of_lt_succ j.isLt)

theorem quotientDegreeFiltration_eq_iSup_sections
    (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    quotientDegreeFiltration I n =
      ⨆ j : Fin (n + 1), quotientSection I j.val := by
  unfold quotientDegreeFiltration quotientSection
  rw [restrictTotalDegree_eq_iSup_homogeneous, Submodule.map_iSup]

theorem cumulativeSectionMap_injective (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Function.Injective
      (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val)) :=
  ((quotientSection_iSupIndep I hI).comp Fin.val_injective).dfinsupp_lsum_injective

theorem cumulativeSectionMap_range (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    LinearMap.range
        (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val)) =
      quotientDegreeFiltration I n := by
  rw [DirectSum.range_coeLinearMap, quotientDegreeFiltration_eq_iSup_sections]

def cumulativeHomogeneousQuotientEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    (⨁ j : Fin (n + 1), quotientSection I j.val) ≃ₗ[k]
      quotientDegreeFiltration I n :=
  (LinearEquiv.ofInjective
    (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val))
    (cumulativeSectionMap_injective I hI n)).trans
      (LinearEquiv.ofEq _ _ (cumulativeSectionMap_range I n))

@[simp] theorem cumulativeHomogeneousQuotientEquiv_apply
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ)
    (x : ⨁ j : Fin (n + 1), quotientSection I j.val) :
    (cumulativeHomogeneousQuotientEquiv I hI n x : MvPolynomial σ k ⧸ I) =
      DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val) x := rfl

variable [Finite σ]

theorem quotientDegreeFiltration_finrank_eq_sum_fin
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Module.finrank k (quotientDegreeFiltration I n) =
      ∑ j : Fin (n + 1), Module.finrank k (quotientSection I j.val) := by
  rw [← (cumulativeHomogeneousQuotientEquiv I hI n).finrank_eq,
    Module.finrank_directSum]

theorem quotientDegreeFiltration_finrank_eq_sum
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Module.finrank k (quotientDegreeFiltration I n) =
      ∑ j ∈ Finset.range (n + 1), Module.finrank k (quotientSection I j) := by
  rw [quotientDegreeFiltration_finrank_eq_sum_fin I hI n]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => Module.finrank k (quotientSection I j)) (n + 1)

end PiExponentJets.W25

end

end OAI

end Source019_002

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialCumulative
section Source019_003


namespace OAI

namespace PiExponentJets.W24

open Polynomial Finset

noncomputable def powerPrefixPolynomial (d : ℕ) : Polynomial ℚ :=
  C ((d + 1 : ℚ)⁻¹) * (Polynomial.bernoulli (d + 1) - C (_root_.bernoulli (d + 1)))

theorem powerPrefixPolynomial_eval (d n : ℕ) :
    (powerPrefixPolynomial d).eval (n : ℚ) = ∑ j ∈ range n, (j : ℚ) ^ d := by
  rw [powerPrefixPolynomial, eval_mul, eval_C, eval_sub, eval_C]
  rw [← Polynomial.sum_range_pow_eq_bernoulli_sub n d]
  have hd : (d + 1 : ℚ) ≠ 0 := by positivity
  exact inv_mul_cancel_left₀ hd _

theorem powerPrefixPolynomial_degree_le (d : ℕ) :
    (powerPrefixPolynomial d).natDegree ≤ d + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hj0 : j ≠ 0 := by omega
  simp -congrConsts only [powerPrefixPolynomial, coeff_C_mul, coeff_sub,
    Polynomial.coeff_bernoulli, if_neg (by omega : ¬j ≤ d + 1),
    coeff_C, if_neg hj0, sub_zero, mul_zero]

theorem powerPrefixPolynomial_top_coefficient (d : ℕ) :
    (powerPrefixPolynomial d).coeff (d + 1) = (d + 1 : ℚ)⁻¹ := by
  simp -congrConsts [powerPrefixPolynomial, coeff_C_mul, Polynomial.coeff_bernoulli]

noncomputable def polynomialPrefix (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * powerPrefixPolynomial i

theorem polynomialPrefix_eval (p : Polynomial ℚ) (n : ℕ) :
    (polynomialPrefix p).eval (n : ℚ) = ∑ j ∈ range n, p.eval (j : ℚ) := by
  simp -congrConsts only [polynomialPrefix, eval_finsetSum, eval_mul, eval_C,
    powerPrefixPolynomial_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (Polynomial.eval_eq_sum_range (p := p) (j : ℚ)).symm

theorem polynomialPrefix_degree_le (p : Polynomial ℚ) :
    (polynomialPrefix p).natDegree ≤ p.natDegree + 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans
    ((powerPrefixPolynomial_degree_le i).trans (by
      have hii := Finset.mem_range.mp hi
      omega))

theorem polynomialPrefix_top_coefficient (p : Polynomial ℚ) :
    (polynomialPrefix p).coeff (p.natDegree + 1) =
      p.leadingCoeff * (p.natDegree + 1 : ℚ)⁻¹ := by
  rw [polynomialPrefix, finsetSum_coeff]
  rw [Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, powerPrefixPolynomial_top_coefficient, coeff_natDegree]
  · intro i hi hne
    have hz : (powerPrefixPolynomial i).coeff (p.natDegree + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((powerPrefixPolynomial_degree_le i).trans_lt (by
        have hii := Finset.mem_range.mp hi
        omega))
    rw [coeff_C_mul, hz, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem polynomialPrefix_natDegree (p : Polynomial ℚ) (hp : p ≠ 0) :
    (polynomialPrefix p).natDegree = p.natDegree + 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (polynomialPrefix_degree_le p)
  rw [polynomialPrefix_top_coefficient]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (inv_ne_zero (by positivity))

theorem exists_eventual_cumulative_polynomial
    (values : ℕ → ℕ) (p : Polynomial ℚ) (hp0 : p ≠ 0) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = (values n : ℚ)) :
    ∃ q : Polynomial ℚ, q.natDegree = p.natDegree + 1 ∧
      ∀ n : ℕ, N ≤ n → q.eval (n : ℚ) =
        ((∑ j ∈ range (n + 1), values j : ℕ) : ℚ) := by
  let c : ℚ := (∑ j ∈ range N, (values j : ℚ)) - (polynomialPrefix p).eval (N : ℚ)
  let q : Polynomial ℚ := (polynomialPrefix p).comp (X + C 1) + C c
  have hsum (m : ℕ) (hm : N ≤ m) :
      (polynomialPrefix p).eval (m : ℚ) + c = ∑ j ∈ range m, (values j : ℚ) := by
    induction m, hm using Nat.le_induction with
    | base => simp -congrConsts [c]
    | succ m hm ih =>
        rw [polynomialPrefix_eval, Finset.sum_range_succ,
          ← polynomialPrefix_eval, hp m hm, Finset.sum_range_succ]
        linarith
  refine ⟨q, ?_, ?_⟩
  · simp -congrConsts only [q, natDegree_add_C, natDegree_comp, natDegree_X, mul_one,
      polynomialPrefix_natDegree p hp0]
  · intro n hn
    simpa -congrConsts only [q, eval_add, eval_comp, eval_X, eval_C, Nat.cast_add, Nat.cast_one,
      Nat.cast_sum] using hsum (n + 1) (by omega)

end PiExponentJets.W24

end OAI

end Source019_003

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialGrowthRanks
section Source019_004


namespace OAI

open scoped BigOperators

namespace PiExponentJets.W32

def exponentBall (d n : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range (n + 1)).biUnion fun m => (Finset.univ : Finset (Fin d)).finsuppAntidiag m

@[simp] theorem mem_exponentBall (d n : ℕ) (a : Fin d →₀ ℕ) :
    a ∈ exponentBall d n ↔ a.sum (fun _ e => e) ≤ n := by
  simp -congrConsts only [exponentBall, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  constructor
  · rintro ⟨m, hm, hsum⟩
    omega
  · intro h
    exact ⟨a.sum (fun _ e => e), by omega, rfl⟩

theorem card_exponentBall (d n : ℕ) : (exponentBall d n).card = (n + d).choose d := by
  classical
  have hdis : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun m => (Finset.univ : Finset (Fin d)).finsuppAntidiag m) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    have hi' := (Finset.mem_finsuppAntidiag'.mp hai).1
    have hj' := (Finset.mem_finsuppAntidiag'.mp haj).1
    exact hij (hi'.symm.trans hj')
  rw [exponentBall, Finset.card_biUnion hdis]
  simp_rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  exact Nat.sum_range_multichoose n d

theorem finrank_restrictTotalDegree (k : Type*) [Field k] (d n : ℕ) :
    Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) = (n + d).choose d := by
  classical
  have hs : {a : Fin d →₀ ℕ | a.sum (fun _ e => e) ≤ n} =
      (↑(exponentBall d n) : Set (Fin d →₀ ℕ)) := by
    ext a
    simp -congrConsts only [Set.mem_ofPred_eq, Finset.mem_coe, mem_exponentBall]
  change Module.finrank k (MvPolynomial.restrictSupport k
    {a : Fin d →₀ ℕ | a.sum (fun _ e => e) ≤ n}) = _
  rw [hs, ← card_exponentBall]
  let b : Module.Basis (exponentBall d n) k
      (MvPolynomial.restrictSupport k
        (↑(exponentBall d n) : Set (Fin d →₀ ℕ))) :=
    MvPolynomial.basisRestrictSupport k
      (↑(exponentBall d n) : Set (Fin d →₀ ℕ))
  exact Module.finrank_eq_card_finset_basis b

noncomputable def polynomialGrowth (d : ℕ) : Polynomial ℚ :=
  Polynomial.preHilbertPoly ℚ d 0

@[simp] theorem polynomialGrowth_eval (d n : ℕ) :
    (polynomialGrowth d).eval (n : ℚ) = ((n + d).choose d : ℚ) := by
  simpa -congrConsts [polynomialGrowth] using
    Polynomial.preHilbertPoly_eq_choose_sub_add ℚ d (k := 0) (n := n) (Nat.zero_le n)

theorem polynomialGrowth_eval_finrank (k : Type*) [Field k] (d n : ℕ) :
    (polynomialGrowth d).eval (n : ℚ) =
      (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℚ) := by
  rw [polynomialGrowth_eval, finrank_restrictTotalDegree]

@[simp] theorem polynomialGrowth_natDegree (d : ℕ) :
    (polynomialGrowth d).natDegree = d :=
  Polynomial.natDegree_preHilbertPoly ℚ d 0

theorem polynomialGrowth_leadingCoeff (d : ℕ) :
    (polynomialGrowth d).leadingCoeff = (d.factorial : ℚ)⁻¹ :=
  Polynomial.leadingCoeff_preHilbertPoly ℚ d 0

theorem polynomialGrowth_leadingCoeff_pos (d : ℕ) :
    0 < (polynomialGrowth d).leadingCoeff := by
  rw [polynomialGrowth_leadingCoeff]
  positivity

theorem exists_polynomialGrowth (k : Type*) [Field k] (d : ℕ) :
    ∃ b : Polynomial ℚ,
      (∀ n : ℕ, b.eval (n : ℚ) =
        (Module.finrank k (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℚ)) ∧
      b.natDegree = d ∧ 0 < b.leadingCoeff := by
  exact ⟨polynomialGrowth d, polynomialGrowth_eval_finrank k d,
    polynomialGrowth_natDegree d, polynomialGrowth_leadingCoeff_pos d⟩

noncomputable def scaledPolynomialGrowth (c d : ℕ) : Polynomial ℚ :=
  Polynomial.C (c : ℚ) * polynomialGrowth d

theorem scaledPolynomialGrowth_natDegree_le (c d : ℕ) :
    (scaledPolynomialGrowth c d).natDegree ≤ d := by
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (polynomialGrowth_natDegree d)

theorem scaledPolynomialGrowth_eval_finrank (k : Type*) [Field k]
    (c d n : ℕ) :
    (scaledPolynomialGrowth c d).eval (n : ℚ) =
      (c : ℚ) * (Module.finrank k
        (MvPolynomial.restrictTotalDegree (Fin d) k n) : ℚ) := by
  rw [scaledPolynomialGrowth, Polynomial.eval_C_mul, polynomialGrowth_eval_finrank k]

end PiExponentJets.W32

end OAI

end Source019_004

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertComparison
section Source019_005


namespace OAI

namespace PiExponentJets.W24

open MvPolynomial Polynomial Finset
open PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem normalization_binomial_lower_bound (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) (F : Fin s → MvPolynomial σ k)
    (hF : ∀ i, Ideal.Quotient.mk I (F i) = g (MvPolynomial.X i))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) (m : ℕ) :
    (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  let L : restrictTotalDegree (Fin s) k m →ₗ[k]
      quotientDegreeFiltration I (D * m) :=
    { toFun := fun p => ⟨g p, by
        simpa -congrConsts only [Nat.mul_comm D m] using
          normalization_mem_quotientDegreeFiltration I g F hF D hD m p
            ((mem_restrictTotalDegree _ _ _).mp p.property)⟩
      map_add' := fun p q => Subtype.ext (g.map_add p q)
      map_smul' := fun c p => Subtype.ext (g.toLinearMap.map_smul c p) }
  rw [← W32.finrank_restrictTotalDegree k s m]
  exact LinearMap.finrank_le_finrank_of_injective (f := L)
    (fun p q h => Subtype.ext (hg (congrArg Subtype.val h)))

theorem normalization_binomial_lower_growth (s : ℕ)
    (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial (Fin s) k →ₐ[k] (MvPolynomial σ k ⧸ I))
    (hg : Function.Injective g) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ,
      (m + s).choose s ≤ Module.finrank k (quotientDegreeFiltration I (D * m)) := by
  classical
  choose F hF using fun i : Fin s => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  let D := max (Finset.univ.sup fun i => (F i).totalDegree) 1
  have hD : ∀ i, (F i).totalDegree ≤ D := fun i =>
    (Finset.le_sup (f := fun j : Fin s => (F j).totalDegree)
      (Finset.mem_univ i)).trans (le_max_left _ _)
  exact ⟨D, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    normalization_binomial_lower_bound s I g hg F hF D hD⟩

theorem prime_quotientDegreeFiltration_finrank_pos
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) (n : ℕ) :
    0 < Module.finrank k (quotientDegreeFiltration P n) := by
  rw [W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  exact (W27.prime_quotientSection_finrank_pos P i hi 0).trans_le
    (Finset.single_le_sum (s := Finset.range (n + 1)) (a := 0)
      (f := fun j => Module.finrank k (quotientSection P j))
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

theorem prime_hilbert_natDegree_add_one_eq_krullDim
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P)
    (p : Polynomial ℚ) (N : ℕ)
    (hp : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
      (Module.finrank k (quotientSection P n) : ℚ)) :
    (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  have hpl : 0 < p.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos p N (by
      intro n hn
      rw [hp n hn]
      exact_mod_cast W27.prime_quotientSection_finrank_pos P i hi n)
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hpl)
  obtain ⟨q, hqd, hq⟩ := exists_eventual_cumulative_polynomial
    (fun n => Module.finrank k (quotientSection P n)) p hp0 N hp
  have hqv (n : ℕ) (hn : N ≤ n) :
      q.eval (n : ℚ) = (Module.finrank k (quotientDegreeFiltration P n) : ℚ) := by
    rw [hq n hn, W25.quotientDegreeFiltration_finrank_eq_sum P hP n]
  have hql : 0 < q.leadingCoeff :=
    W27.polynomial_leadingCoeff_pos_of_eventually_pos q N (by
      intro n hn
      rw [hqv n hn]
      exact_mod_cast prime_quotientDegreeFiltration_finrank_pos P hP i hi n)
  obtain ⟨s, g, hg, hfin, hdim⟩ :=
    exists_finite_normalization_with_dimension k (MvPolynomial σ k ⧸ P)
  obtain ⟨D, hD, hlo⟩ := normalization_binomial_lower_growth s P g hg
  obtain ⟨C, E, hC, hup⟩ := W29.finite_normalization_upper_growth P g hfin
  have hdeg : q.natDegree = s := natDegree_eq_of_polynomial_growth_bounds
      q (W32.polynomialGrowth s) (W32.scaledPolynomialGrowth C s) s
      hql (W32.polynomialGrowth_leadingCoeff_pos s)
      (W32.polynomialGrowth_natDegree s) (W32.scaledPolynomialGrowth_natDegree_le C s)
      (D : ℚ) 0 (C : ℚ) (E : ℚ) N (by
        intro n hn
        have hDn : N ≤ D * n := hn.trans (by nlinarith)
        rw [add_zero, ← Nat.cast_mul, hqv (D * n) hDn, W32.polynomialGrowth_eval]
        exact_mod_cast hlo n) (by
        intro n hn
        rw [hqv n hn, ← Nat.cast_mul, ← Nat.cast_add,
          W32.scaledPolynomialGrowth_eval_finrank k C s (C * n + E)]
        exact_mod_cast hup n)
  rw [hdim, ← hdeg, hqd]
  norm_cast

theorem exists_prime_hilbert_polynomial_with_dimension
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule σ k))
    (i : σ) (hi : MvPolynomial.X i ∉ P) :
    ∃ p : Polynomial ℚ,
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) =
        (Module.finrank k (quotientSection P n) : ℚ)) ∧
      (p.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  obtain ⟨p, N, hp⟩ := exists_homogeneous_hilbert_polynomial σ P hP
  have hp' (n : ℕ) (hn : N + 1 ≤ n) := (hp n (by omega)).symm
  exact ⟨p, ⟨N + 1, hp'⟩,
    prime_hilbert_natDegree_add_one_eq_krullDim P hP i hi p (N + 1) hp'⟩

end PiExponentJets.W24

end OAI

end Source019_005

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CompleteIntersectionComponentBound
section Source019_006


namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [Field k] [Fintype σ]

theorem actualHP_regular_sequence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualHP (Ideal.ofList rs) hI = regularSequenceHilbertPolynomial rs degrees := by
  apply actualHP_unique _ hI _
    (rationalDegreePolynomial (degreeAt degrees) rs.length).natDegree
  intro n hn
  exact regularSequenceHilbertPolynomial_eventually_exact
    (lt_of_le_of_lt (Nat.zero_le _) hlen) rs degrees hhom hreg hlen.le n hn

omit [Fintype σ] in
theorem regular_degreeAt_product_ne_zero
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs) :
    (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp -congrConsts only [degreeAt, dif_pos hi']
  exact Nat.ne_of_gt (PiExponentSiegel.W20.regular_homogeneous_degrees_pos
    rs degrees hhom hreg ⟨i, hi'⟩)

theorem actualHP_regular_sequence_natDegree
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    (actualHP (Ideal.ofList rs) hI).natDegree = Fintype.card σ - rs.length - 1 := by
  rw [actualHP_regular_sequence rs degrees hhom hreg hlen hI]
  have hp : (rationalDegreePolynomial (degreeAt degrees) rs.length).eval 1 ≠ 0 := by
    rw [rationalDegreePolynomial_eval_one]
    exact_mod_cast regular_degreeAt_product_ne_zero rs degrees hhom hreg
  exact (hilbertPolynomial_degree_and_leading _ _ (Nat.sub_pos_of_lt hlen) hp).1

theorem actualMultiplicity_regular_sequence
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (hI : (Ideal.ofList rs).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) :
    actualMultiplicity (Ideal.ofList rs) hI (actualHP (Ideal.ofList rs) hI).natDegree =
      (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
  rw [actualHP_regular_sequence_natDegree rs degrees hhom hreg hlen hI]
  unfold actualMultiplicity
  rw [actualHP_regular_sequence rs degrees hhom hreg hlen hI]
  exact regularSequenceHilbertPolynomial_multiplicity rs degrees hlen

theorem regular_sequence_component_length_le_degree_product
    (rs : List (MvPolynomial σ k)) (degrees : Fin rs.length → ℕ)
    (hhom : ∀ i : Fin rs.length, rs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial σ k) rs)
    (hlen : rs.length < Fintype.card σ)
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ (Ideal.ofList rs).minimalPrimes)
    (v : σ) (hv : MvPolynomial.X v ∉ Q)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Q) =
      (Fintype.card σ - rs.length : ℕ)) :
    ∃ m : ℕ,
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ (Ideal.ofList rs).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m ∧
      m ≤ ∏ i ∈ Finset.range rs.length, degreeAt degrees i := by
  have hI : (Ideal.ofList rs).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by
    simpa -congrConsts only [List.take_length] using
      PiExponentSiegel.W20.prefixIdeal_homogeneous rs degrees hhom rs.length
  obtain ⟨N, hN⟩ := actualHP_eventually Q hQhom
  have hQdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim
    Q hQhom v hv (actualHP Q hQhom) (N+1) (fun n hn => (hN n (by omega)).symm)
  have hQdeg : (actualHP Q hQhom).natDegree + 1 = Fintype.card σ - rs.length := by
    exact_mod_cast hQdim.trans hdim
  have hdegree : (actualHP Q hQhom).natDegree =
      (actualHP (Ideal.ofList rs) hI).natDegree := by
    rw [actualHP_regular_sequence_natDegree rs degrees hhom hreg hlen hI]
    omega
  obtain ⟨m, hm, hpositive, hbound⟩ :=
    component_multiplicity_bound (Ideal.ofList rs) Q hI hQhom hQ v hv hdegree
  refine ⟨m, hm, ?_⟩
  have hprod := actualMultiplicity_regular_sequence rs degrees hhom hreg hlen hI
  rw [hprod] at hbound
  have hsmall : (m : ℚ) ≤ (∏ i ∈ Finset.range rs.length, degreeAt degrees i : ℕ) := by
    have hmpos : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    nlinarith
  exact_mod_cast hsmall

end PiExponentJets.W22

end OAI

end Source019_006

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHypersurfaceDimension
section Source019_007


namespace OAI

namespace PiExponentJets.W24

open scoped nonZeroDivisors

section QuotientDimension

variable {R : Type*} [CommRing R]

theorem proper_prime_cut_dimension_succ_le
    (P Q : Ideal R) [P.IsPrime] (f : R)
    (hfP : f ∉ P) (hPQ : P ≤ Q) (hfQ : f ∈ Q) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  let g : (R ⧸ P) →+* (R ⧸ Q) := Ideal.Quotient.factor hPQ
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    exact fun h => hfP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hreg : Ideal.Quotient.mk P f ∈ (R ⧸ P)⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hf0
  apply ringKrullDim_succ_le_of_surjective g (Ideal.Quotient.factor_surjective hPQ) hreg
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hfQ

theorem proper_prime_cut_dimension_le
    (P Q : Ideal R) [P.IsPrime] (f : R)
    (hfP : f ∉ P) (hPQ : P ≤ Q) (hfQ : f ∈ Q)
    (s : ℕ) (hdim : ringKrullDim (R ⧸ P) = (s : WithBot ℕ∞) + 2) :
    ringKrullDim (R ⧸ Q) ≤ (s : WithBot ℕ∞) + 1 := by
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have h := proper_prime_cut_dimension_succ_le P Q f hfP hPQ hfQ
  simpa -congrConsts only [hdim, add_assoc, one_add_one_eq_two] using h

end QuotientDimension

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

theorem proper_prime_cut_relative_height_eq_one
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    (Q.map (Ideal.Quotient.mk P)).height = 1 := by
  have : Q.IsPrime := hQ.1.1
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have hfQ : f ∈ Q :=
    (Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.1.2)
  have : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rwa [Ideal.mk_ker])
  have hne : Q.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    intro h
    have hQP : Q ≤ P := by
      simpa -congrConsts only [Ideal.mk_ker] using
        (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk P)).mp h
    exact hfP (hQP hfQ)
  have hlo : 1 ≤ (Q.map (Ideal.Quotient.mk P)).height := by
    have hlt : (⊥ : Ideal (R ⧸ P)) < Q.map (Ideal.Quotient.mk P) :=
      bot_lt_iff_ne_bot.mpr hne
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    simpa -congrConsts only [Ideal.height_bot, zero_add] using h
  exact le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hQ) hlo

theorem proper_prime_cut_relative_local_dimension
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    letI : Q.IsPrime := hQ.1.1
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact le_sup_left.trans hQ.1.2)
    ringKrullDim (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) = 1 := by
  let : Q.IsPrime := hQ.1.1
  let : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact le_sup_left.trans hQ.1.2)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (Q.map (Ideal.Quotient.mk P))
      (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))),
    proper_prime_cut_relative_height_eq_one P Q f hfP hQ]
  rfl

omit [IsNoetherianRing R] in
theorem minimal_proper_prime_cut_dimension_le
    (P Q : Ideal R) [P.IsPrime] (f : R) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (s : ℕ) (hdim : ringKrullDim (R ⧸ P) = (s : WithBot ℕ∞) + 2) :
    ringKrullDim (R ⧸ Q) ≤ (s : WithBot ℕ∞) + 1 :=
  proper_prime_cut_dimension_le P Q f hfP (le_sup_left.trans hQ.1.2)
    ((Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQ.1.2)) s hdim

end PiExponentJets.W24

end OAI

end Source019_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientLocalizedLength
section Source019_008


namespace OAI

noncomputable section
namespace PiExponentSiegel.W23

theorem intrinsic_length_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Module.length R R = Module.length S S := by
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : R →ₛₗ[e.toRingHom] S :=
    { toFun := e
      map_add' := e.map_add'
      map_smul' := by
        intro r x
        exact e.map_mul' r x }
  exact PiExponentJets.W22.length_eq_of_semilinear_bijective
    e.toRingHom f e.bijective

theorem quotient_module_length_eq_intrinsic {R : Type*} [CommRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) := by
  have hq : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  exact Module.length_eq_of_surjective (M := R ⧸ I) hq

variable {A : Type*} [CommRing A] (I P : Ideal A) [P.IsPrime] (hI : I ≤ P)

theorem parameterLocalizationMap_surjective :
    Function.Surjective (parameterLocalizationMap I P hI) := by
  intro y
  obtain ⟨x, hx⟩ := (localizationQuotientParametersEquiv I P hI).surjective y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨z, hx⟩

theorem quotient_localized_length_eq :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) =
    Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
      (Localization.AtPrime (quotientParameterPrime I P hI)) := by
  calc
    Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) =
      Module.length (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P)
        (Localization.AtPrime P ⧸ parameterLocalizedIdeal I P) :=
      quotient_module_length_eq_intrinsic (parameterLocalizedIdeal I P)
    _ = Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
        (Localization.AtPrime (quotientParameterPrime I P hI)) :=
      intrinsic_length_eq_of_ringEquiv (localizationQuotientParametersEquiv I P hI)

theorem quotient_localized_length_eq_explicit :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) =
    Module.length (Localization.AtPrime (quotientParameterPrime I P hI))
      (Localization.AtPrime (quotientParameterPrime I P hI)) :=
  quotient_localized_length_eq I P hI

end PiExponentSiegel.W23

end

end OAI

end Source019_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineClosedPointLocalization
section Source019_009


namespace OAI

noncomputable section
namespace PiExponentSiegel.W23
open PiExponentSiegelAux.W09
open PiExponentJets.PolynomialLocalResidueResolution

variable (K α β : Type*) [Field K]

def affineCoefficientAlgHom :
    SplitPolynomial K α β →ₐ[K] FractionCoefficientPolynomial K α β :=
  (polynomialCoefficientLocalizationEquiv K α β).toAlgHom.comp
    (IsScalarTower.toAlgHom K (SplitPolynomial K α β)
      (PolynomialCoefficientLocalization K α β))

abbrev affineCoefficientMap :
    SplitPolynomial K α β →+* FractionCoefficientPolynomial K α β :=
  (affineCoefficientAlgHom K α β).toRingHom

@[reducible] def affineCoefficientAlgebra :
    Algebra (SplitPolynomial K α β) (FractionCoefficientPolynomial K α β) :=
  (affineCoefficientMap K α β).toAlgebra

attribute [local instance] affineCoefficientAlgebra

instance affineCoefficient_isLocalization :
    IsLocalization (coefficientDenominators K α β) (FractionCoefficientPolynomial K α β) := by
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (coefficientDenominators K α β)
    (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv).mp inferInstance

def affineMappedIdeal (P : Ideal (SplitPolynomial K α β)) :
    Ideal (FractionCoefficientPolynomial K α β) :=
  P.map (affineCoefficientMap K α β)

variable (Q : Ideal (SplitPolynomial K α β)) [Q.IsPrime]
variable (hB : IsTranscendenceBasis K (splitResidueBeta K α β Q))

theorem affineCoefficientMap_comap_closedPoint :
    (closedPolynomialIdeal K α β Q hB).comap (affineCoefficientMap K α β) = Q := by
  change ((coefficientClosedPoint K α β Q hB).map
      (polynomialCoefficientLocalizationEquiv K α β).toRingHom).comap
      ((polynomialCoefficientLocalizationEquiv K α β).toRingHom.comp
        (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β))) = Q
  rw [← Ideal.comap_comap, ← atPrimeImage_comap]
  exact coefficientClosedPoint_comap K α β Q hB

include hB in

theorem affineDenominators_disjoint (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) :
    Disjoint (coefficientDenominators K α β : Set (SplitPolynomial K α β)) (P : Set _) := by
  have hd : Disjoint (coefficientDenominators K α β : Set (SplitPolynomial K α β))
      (Q : Set _) := by
    rw [← affineCoefficientMap_comap_closedPoint K α β Q hB]
    exact (IsLocalization.disjoint_under_iff (coefficientDenominators K α β)
      (FractionCoefficientPolynomial K α β) (closedPolynomialIdeal K α β Q hB)).mpr
      (Ideal.IsMaximal.ne_top inferInstance)
  exact Set.disjoint_left.mpr fun x hx hxP => Set.disjoint_left.mp hd hx (hPQ hxP)

include hB in

theorem affineMappedIdeal_isPrime (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) : (affineMappedIdeal K α β P).IsPrime := by
  exact IsLocalization.isPrime_of_isPrime_disjoint (coefficientDenominators K α β)
    (FractionCoefficientPolynomial K α β) P inferInstance
    (affineDenominators_disjoint K α β Q hB P hPQ)

theorem affineMappedIdeal_le_closedPoint (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) :
    affineMappedIdeal K α β P ≤ closedPolynomialIdeal K α β Q hB := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [affineCoefficientMap_comap_closedPoint]
  exact hPQ

include hB in

theorem affineMappedIdeal_comap (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    (affineMappedIdeal K α β P).comap (affineCoefficientMap K α β) = P :=
  IsLocalization.under_map_of_isPrime_disjoint (coefficientDenominators K α β)
    (FractionCoefficientPolynomial K α β) inferInstance
    (affineDenominators_disjoint K α β Q hB P hPQ)

theorem originalLocalCoefficientLocalEquiv_algebraMap (a : SplitPolynomial K α β) :
    originalLocalCoefficientLocalEquiv K α β Q hB
      (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a) =
      algebraMap (SplitPolynomial K α β) (CoefficientClosedLocal K α β Q hB) a := by
  let := closedLocal_isLocalizationAtOriginal K α β Q hB
  exact (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
    (CoefficientClosedLocal K α β Q hB)).commutes a

theorem closedPointLocalEquiv_algebraMap (a : SplitPolynomial K α β) :
    polynomialPrimeClosedPointEquiv K α β Q hB
      (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a) =
      algebraMap (FractionCoefficientPolynomial K α β)
        (Localization.AtPrime (closedPolynomialIdeal K α β Q hB))
        (affineCoefficientMap K α β a) := by
  change atPrimeEquivOfRingEquiv
    (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
    (coefficientClosedPoint K α β Q hB)
    (originalLocalCoefficientLocalEquiv K α β Q hB
      (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a)) = _
  exact (congrArg (atPrimeEquivOfRingEquiv
    (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
    (coefficientClosedPoint K α β Q hB))
    (originalLocalCoefficientLocalEquiv_algebraMap K α β Q hB a)).trans
    (atPrimeEquivOfRingEquiv_algebraMap
      (polynomialCoefficientLocalizationEquiv K α β).toRingEquiv
      (coefficientClosedPoint K α β Q hB)
      (algebraMap (SplitPolynomial K α β) (PolynomialCoefficientLocalization K α β) a))

theorem closedPointLocalEquiv_map_ideal (P : Ideal (SplitPolynomial K α β)) :
    (parameterLocalizedIdeal P Q).map
      (polynomialPrimeClosedPointEquiv K α β Q hB).toRingHom =
    parameterLocalizedIdeal (affineMappedIdeal K α β P)
      (closedPolynomialIdeal K α β Q hB) := by
  unfold parameterLocalizedIdeal affineMappedIdeal
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  exact closedPointLocalEquiv_algebraMap K α β Q hB a

def affineLocalQuotientEquiv (P : Ideal (SplitPolynomial K α β)) :
    (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) ≃+*
      (Localization.AtPrime (closedPolynomialIdeal K α β Q hB) ⧸
        parameterLocalizedIdeal (affineMappedIdeal K α β P)
          (closedPolynomialIdeal K α β Q hB)) :=
  Ideal.quotientEquiv _ _ (polynomialPrimeClosedPointEquiv K α β Q hB)
    (closedPointLocalEquiv_map_ideal K α β Q hB P).symm

def affineClosedQuotientLocalEquiv (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) :
    Localization.AtPrime (quotientParameterPrime P Q hPQ) ≃+*
      Localization.AtPrime
        (R := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
        (quotientParameterPrime (affineMappedIdeal K α β P)
        (closedPolynomialIdeal K α β Q hB)
        (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)) :=
  ((localizationQuotientParametersEquiv P Q hPQ).symm.trans
    (affineLocalQuotientEquiv K α β Q hB P)).trans
    (localizationQuotientParametersEquiv (affineMappedIdeal K α β P)
      (closedPolynomialIdeal K α β Q hB)
      (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ))

def affineQuotientMap (P : Ideal (SplitPolynomial K α β)) :
    (SplitPolynomial K α β ⧸ P) →+*
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  Ideal.quotientMap _ (affineCoefficientMap K α β) Ideal.le_comap_map

@[reducible] def affineQuotientAlgebra (P : Ideal (SplitPolynomial K α β)) :
    Algebra (SplitPolynomial K α β ⧸ P)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  RingHom.toAlgebra'
    (R := SplitPolynomial K α β ⧸ P)
    (S := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
    (affineQuotientMap K α β P) (fun x y =>
      (Ideal.Quotient.commSemiring (affineMappedIdeal K α β P)).mul_comm
        (affineQuotientMap K α β P x) y)

attribute [local instance] affineQuotientAlgebra

@[simp] theorem affineQuotientMap_mk (P : Ideal (SplitPolynomial K α β))
    (a : SplitPolynomial K α β) :
    affineQuotientMap K α β P (Ideal.Quotient.mk P a) =
      Ideal.Quotient.mk _ (affineCoefficientMap K α β a) := rfl

instance affineQuotient_scalarTower (P : Ideal (SplitPolynomial K α β)) :
    IsScalarTower K (SplitPolynomial K α β ⧸ P)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) := by
  apply IsScalarTower.of_algebraMap_eq
    (R := K) (S := SplitPolynomial K α β ⧸ P)
    (A := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
  intro k
  change Ideal.Quotient.mk _ (algebraMap K (FractionCoefficientPolynomial K α β) k) =
    affineQuotientMap K α β P (Ideal.Quotient.mk P (algebraMap K (SplitPolynomial K α β) k))
  rw [affineQuotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (affineMappedIdeal K α β P))
    ((affineCoefficientAlgHom K α β).commutes k).symm

include hB in

theorem affineQuotientMap_injective (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) : Function.Injective (affineQuotientMap K α β P) :=
  Ideal.quotientMap_injective' (affineMappedIdeal_comap K α β Q hB P hPQ).le

include hB in

theorem affineQuotient_faithfulSMul (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    FaithfulSMul (SplitPolynomial K α β ⧸ P)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (affineQuotientMap_injective K α β Q hB P hPQ)

include hB in

theorem affineQuotient_isDomain (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    IsDomain (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) := by
  let := affineMappedIdeal_isPrime K α β Q hB P hPQ
  infer_instance

theorem affineQuotient_finiteType [Finite α] (P : Ideal (SplitPolynomial K α β)) :
    Algebra.FiniteType (SplitCoefficientField K β)
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) :=
  Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ (SplitCoefficientField K β) (affineMappedIdeal K α β P))
    Ideal.Quotient.mk_surjective

include hB in

theorem affineQuotient_isLocalization (P : Ideal (SplitPolynomial K α β)) [P.IsPrime]
    (hPQ : P ≤ Q) :
    IsLocalization ((coefficientDenominators K α β).map (Ideal.Quotient.mk P))
      (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P) := by
  apply (isLocalization_iff
    ((coefficientDenominators K α β).map (Ideal.Quotient.mk P))
    (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨a, ha, he⟩ := s.property
    change IsUnit (affineQuotientMap K α β P (s : SplitPolynomial K α β ⧸ P))
    rw [← he, affineQuotientMap_mk]
    exact (IsLocalization.map_units (FractionCoefficientPolynomial K α β)
      (⟨a, ha⟩ : coefficientDenominators K α β)).map
        (Ideal.Quotient.mk (affineMappedIdeal K α β P))
  · intro z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (coefficientDenominators K α β) t
    refine ⟨⟨Ideal.Quotient.mk P a,
      ⟨Ideal.Quotient.mk P (s : SplitPolynomial K α β),
        Submonoid.mem_map_of_mem (Ideal.Quotient.mk P) s.property⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ t *
      affineQuotientMap K α β P (Ideal.Quotient.mk P (s : SplitPolynomial K α β)) =
      affineQuotientMap K α β P (Ideal.Quotient.mk P a)
    rw [affineQuotientMap_mk, affineQuotientMap_mk, ← map_mul]
    exact congrArg (Ideal.Quotient.mk (affineMappedIdeal K α β P)) hs
  · intro x y hxy
    refine ⟨1, ?_⟩
    simpa -congrConsts only [Submonoid.coe_one, one_mul] using
      (affineQuotientMap_injective K α β Q hB P hPQ hxy)

theorem affineClosedQuotientLocalEquiv_mk_algebraMap
    (P : Ideal (SplitPolynomial K α β)) (hPQ : P ≤ Q) (a : SplitPolynomial K α β) :
    affineClosedQuotientLocalEquiv K α β Q hB P hPQ
      (algebraMap (SplitPolynomial K α β ⧸ P)
        (Localization.AtPrime (quotientParameterPrime P Q hPQ)) (Ideal.Quotient.mk P a)) =
      algebraMap
        (self := (inferInstance : Algebra
          (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
          (Localization.AtPrime (R := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
            (quotientParameterPrime (affineMappedIdeal K α β P)
              (closedPolynomialIdeal K α β Q hB)
              (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)))))
        (FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
        (Localization.AtPrime
        (R := FractionCoefficientPolynomial K α β ⧸ affineMappedIdeal K α β P)
        (hp := quotientParameterPrime_isPrime (affineMappedIdeal K α β P)
          (closedPolynomialIdeal K α β Q hB)
          (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ))
        (quotientParameterPrime (affineMappedIdeal K α β P)
          (closedPolynomialIdeal K α β Q hB)
          (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)))
        (affineQuotientMap K α β P (Ideal.Quotient.mk P a)) := by
  have hleft : (localizationQuotientParametersEquiv P Q hPQ).symm
      (algebraMap (SplitPolynomial K α β ⧸ P)
        (Localization.AtPrime (quotientParameterPrime P Q hPQ)) (Ideal.Quotient.mk P a)) =
      Ideal.Quotient.mk (parameterLocalizedIdeal P Q)
        (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a) := by
    apply (localizationQuotientParametersEquiv P Q hPQ).injective
    rw [RingEquiv.apply_symm_apply]
    exact (localizationQuotientParametersEquiv_mk_algebraMap P Q hPQ a).symm
  simp -congrConsts only [affineClosedQuotientLocalEquiv, RingEquiv.trans_apply]
  rw [hleft]
  change localizationQuotientParametersEquiv (affineMappedIdeal K α β P)
      (closedPolynomialIdeal K α β Q hB)
      (affineMappedIdeal_le_closedPoint K α β Q hB P hPQ)
      (Ideal.Quotient.mk _ (polynomialPrimeClosedPointEquiv K α β Q hB
        (algebraMap (SplitPolynomial K α β) (Localization.AtPrime Q) a))) = _
  rw [closedPointLocalEquiv_algebraMap,
    localizationQuotientParametersEquiv_mk_algebraMap, affineQuotientMap_mk]

end PiExponentSiegel.W23

end

end OAI

end Source019_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineTranscendenceDimension
section Source019_010


namespace OAI

namespace PiExponentJets.W24

section Normalization

variable (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]

theorem normalization_trdeg_toNat (s : ℕ)
    (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hg : Function.Injective g) (hi : g.IsIntegral) :
    (Algebra.trdeg k B).toNat = s := by
  let : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨hi⟩
  have : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) B :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  have ht := congrArg Cardinal.toNat
    (lift_trdeg_add_eq k (MvPolynomial (Fin s) k) B)
  simpa -congrConsts [trdeg_eq_zero] using ht.symm

theorem finiteType_domain_krullDim_eq_trdeg [Algebra.FiniteType k B] :
    ringKrullDim B = ((Algebra.trdeg k B).toNat : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin, hdim⟩ := exists_finite_normalization_with_dimension k B
  rw [hdim, normalization_trdeg_toNat k B s g hg hfin.to_isIntegral]

end Normalization

section AlgebraicTower

variable (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
  [IsScalarTower k B C] [FaithfulSMul B C]

theorem trdeg_toNat_eq_of_algebraic_tower [Algebra.IsAlgebraic B C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k B C)
  simpa -congrConsts only [trdeg_eq_zero, Cardinal.lift_zero, add_zero, Cardinal.toNat_lift] using ht

theorem localization_trdeg_toNat_eq (M : Submonoid B) [IsLocalization M C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have : Algebra.IsAlgebraic B C := IsLocalization.isAlgebraic C M
  exact trdeg_toNat_eq_of_algebraic_tower k B C

end AlgebraicTower

variable (k F B C : Type*) [Field k] [Field F] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k F] [Algebra k B] [Algebra k C]
  [Algebra B C] [Algebra F C] [IsScalarTower k B C] [IsScalarTower k F C]
  [FaithfulSMul B C] [Algebra.FiniteType k B] [Algebra.FiniteType F C]

theorem coefficient_localization_dimension
    (M : Submonoid B) [IsLocalization M C]
    (hF : Algebra.trdeg k F < Cardinal.aleph0) :
    ringKrullDim C + ((Algebra.trdeg k F).toNat : WithBot ℕ∞) = ringKrullDim B := by
  have hFC : Algebra.trdeg F C < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType (R := F) (S := C)
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k F C)
  rw [Cardinal.toNat_lift_add_lift hF hFC, Cardinal.toNat_lift] at ht
  have hl := localization_trdeg_toNat_eq k B C M
  rw [finiteType_domain_krullDim_eq_trdeg F C,
    finiteType_domain_krullDim_eq_trdeg k B, hl, ← ht, Nat.cast_add]
  exact add_comm _ _

end PiExponentJets.W24

end OAI

end Source019_010

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.AffineResidueTranscendence
section Source019_011


namespace OAI

noncomputable section
namespace PiExponentJets.W24
open scoped nonZeroDivisors

theorem trdeg_lt_aleph0_of_algebraic_tower
    (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
    [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] [FaithfulSMul B C] [Algebra.IsAlgebraic B C]
    (hB : Algebra.trdeg k B < Cardinal.aleph0) :
    Algebra.trdeg k C < Cardinal.aleph0 := by
  have ht := lift_trdeg_add_eq k B C
  simp -congrConsts only [trdeg_eq_zero, Cardinal.lift_zero, add_zero] at ht
  have hlt := Cardinal.lift_lt_aleph0.mpr hB
  rw [ht] at hlt
  exact Cardinal.lift_lt_aleph0.mp hlt

theorem affine_prime_quotient_dimension_eq_residue_trdeg
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime] :
    ringKrullDim (A ⧸ Q) = ((Algebra.trdeg k Q.ResidueField).toNat : WithBot ℕ∞) := by
  have : FaithfulSMul (A ⧸ Q) Q.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      Q.injective_algebraMap_quotient_residueField
  rw [finiteType_domain_krullDim_eq_trdeg k (A ⧸ Q),
    localization_trdeg_toNat_eq k (A ⧸ Q) Q.ResidueField (nonZeroDivisors (A ⧸ Q))]

theorem affine_prime_quotient_dimension_eq_basis_card
    (k A β : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime]
    (b : β → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    ringKrullDim (A ⧸ Q) = (Nat.card β : WithBot ℕ∞) := by
  have ht := congrArg Cardinal.toNat hb.lift_cardinalMk_eq_trdeg
  simp -congrConsts only [Cardinal.toNat_lift] at ht
  rw [affine_prime_quotient_dimension_eq_residue_trdeg k A Q, ← ht]
  rfl

theorem rational_coefficient_trdeg_toNat (k β : Type*) [Field k] :
    (Algebra.trdeg k (FractionRing (MvPolynomial β k))).toNat = Nat.card β := by
  rw [← localization_trdeg_toNat_eq k (MvPolynomial β k)
    (FractionRing (MvPolynomial β k)) (nonZeroDivisors (MvPolynomial β k))]
  simp -congrConsts only [MvPolynomial.trdeg_of_isDomain, Cardinal.toNat_lift, Nat.card]

theorem rational_coefficient_trdeg_lt_aleph0
    (k β : Type*) [Field k] [Finite β] :
    Algebra.trdeg k (FractionRing (MvPolynomial β k)) < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (MvPolynomial β k) (FractionRing (MvPolynomial β k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial β k))
  apply trdeg_lt_aleph0_of_algebraic_tower k (MvPolynomial β k)
    (FractionRing (MvPolynomial β k))
  simp -congrConsts only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lt_aleph0,
    Cardinal.mk_lt_aleph0]

theorem coefficient_trdeg_eq_prime_quotient_dimension
    (k A β : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime]
    (b : β → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    ((Algebra.trdeg k (FractionRing (MvPolynomial β k))).toNat : WithBot ℕ∞) =
      ringKrullDim (A ⧸ Q) := by
  rw [rational_coefficient_trdeg_toNat k β,
    affine_prime_quotient_dimension_eq_basis_card k A β Q b hb]

end PiExponentJets.W24

end

end OAI

end Source019_011

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialMaximalHeight
section Source019_012


namespace OAI

noncomputable section
namespace PiExponentSiegelAux.W09

variable (K : Type*) [Field K]

theorem polynomialMaximal_height (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] :
    m.height = (n : ℕ∞) := by
  induction n with
  | zero =>
      let e := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
      let p : Ideal K := m.comap e.symm.toRingHom
      let : p.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
      have hp : p = ⊥ := p.eq_bot_or_top.resolve_right (Ideal.IsMaximal.ne_top (inferInstance : p.IsMaximal))
      calc
        m.height = p.height := (e.symm.toRingEquiv.height_comap m).symm
        _ = (0 : ℕ∞) := by rw [hp, Ideal.height_bot]
  | succ n ih =>
      let e := MvPolynomial.finSuccEquiv K n
      let P : Ideal (Polynomial (MvPolynomial (Fin n) K)) :=
        m.comap e.symm.toRingHom
      let : P.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
      let p : Ideal (MvPolynomial (Fin n) K) := P.comap Polynomial.C
      let : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
      let : P.LiesOver p := ⟨rfl⟩
      calc
        m.height = P.height := (e.symm.toRingEquiv.height_comap m).symm
        _ = p.height + 1 := Polynomial.height_eq_height_add_one p P
        _ = ((n + 1 : ℕ) : ℕ∞) := by rw [ih p]; simp -congrConsts

theorem maximal_height_of_polynomial_equiv {A : Type*} [CommRing A]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin n) K)
    (m : Ideal A) [m.IsMaximal] : m.height = (n : ℕ∞) := by
  let : (m.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
  calc
    m.height = (m.map e).height := (e.height_map m).symm
    _ = (n : ℕ∞) := polynomialMaximal_height K n (m.map e)

theorem localized_maximal_comap_height {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin n) K)
    (m : Ideal A) [m.IsMaximal] :
    (m.comap (algebraMap R A)).height = (n : ℕ∞) := by
  rw [IsLocalization.height_under S m]
  exact maximal_height_of_polynomial_equiv K n e m

theorem prime_height_of_localized_polynomial_maximal {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A]
    (n : ℕ) (e : A ≃+* MvPolynomial (Fin n) K)
    (p : Ideal R) [p.IsPrime]
    (hdisj : Disjoint (S : Set R) (p : Set R))
    [(p.map (algebraMap R A)).IsMaximal] : p.height = (n : ℕ∞) := by
  calc
    p.height = (p.map (algebraMap R A)).height :=
      (IsLocalization.height_map_of_disjoint S p hdisj).symm
    _ = (n : ℕ∞) := maximal_height_of_polynomial_equiv K n e _

end PiExponentSiegelAux.W09

end

end OAI

end Source019_012

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ClosedPointLocalDimension
section Source020_000


namespace OAI

namespace PiExponentJets.W29

section GoingDownHeight

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.HasGoingDown A B]

theorem under_height_le_of_goingDown (P : Ideal B) [P.IsPrime] :
    (P.under A).height ≤ P.height := by
  rw [PrimeSpectrum.height_eq_orderHeight (⟨P.under A, inferInstance⟩ : PrimeSpectrum A),
    PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum B)]
  apply Order.height_le
  intro l hl
  let : P.LiesOver l.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hl⟩
  obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  have h : (L.length : ℕ∞) ≤ Order.height (⟨P, inferInstance⟩ : PrimeSpectrum B) :=
    Order.length_le_height (le_of_eq hlast)
  simpa -congrConsts only [hlen] using h

end GoingDownHeight

variable (k B : Type*) [Field k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]

include k

theorem affineDomain_maximal_height (m : Ideal B) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim B := by
  obtain ⟨d, g, hg, hfin, hdim⟩ := W24.exists_finite_normalization_with_dimension k B
  let A := MvPolynomial (Fin d) k
  let : Algebra A B := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hfin.to_isIntegral⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hg
  have : IsIntegrallyClosed A := inferInstance
  have : Algebra.HasGoingDown A B := inferInstance
  let p : Ideal A := m.under A
  have : p.IsMaximal := by
    dsimp [p]
    infer_instance
  have hp : p.height = (d : ℕ∞) :=
    PiExponentSiegelAux.W09.polynomialMaximal_height k d p
  have hlo : (d : ℕ∞) ≤ m.height := by
    rw [← hp]
    exact under_height_le_of_goingDown m
  apply le_antisymm
  · exact Ideal.height_le_ringKrullDim_of_ne_top
      (Ideal.IsMaximal.ne_top (inferInstance : m.IsMaximal))
  · rw [hdim]
    exact WithBot.coe_le_coe.mpr hlo

theorem closedPoint_local_dimension (m : Ideal B) [m.IsMaximal] :
    ringKrullDim (Localization.AtPrime m) = ringKrullDim B := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact affineDomain_maximal_height k B m

end PiExponentJets.W29

end OAI

end Source020_000

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.AffinePrimeDimensionBridge
section Source020_001


namespace OAI

noncomputable section
namespace PiExponentJets.W24

theorem affine_prime_dimension_of_closedPoint_presentation
    (k B β C : Type*) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Finite β]
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra B C]
    [Algebra (FractionRing (MvPolynomial β k)) C]
    [IsScalarTower k B C]
    [IsScalarTower k (FractionRing (MvPolynomial β k)) C]
    [FaithfulSMul B C]
    [Algebra.FiniteType (FractionRing (MvPolynomial β k)) C]
    (q : Ideal B) [q.IsPrime]
    (b : β → q.ResidueField) (hb : IsTranscendenceBasis k b)
    (M : Submonoid B) [IsLocalization M C]
    (m : Ideal C) [m.IsMaximal]
    (e : Localization.AtPrime q ≃+* Localization.AtPrime m) :
    (q.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q) = ringKrullDim B := by
  have he : (q.height : WithBot ℕ∞) = ringKrullDim C := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
      e.ringKrullDim, W29.closedPoint_local_dimension (FractionRing (MvPolynomial β k)) C m]
  have hd := coefficient_localization_dimension k (FractionRing (MvPolynomial β k)) B C M
    (rational_coefficient_trdeg_lt_aleph0 k β)
  rw [coefficient_trdeg_eq_prime_quotient_dimension k B β q b hb] at hd
  exact he.symm ▸ hd

end PiExponentJets.W24

end

end OAI

end Source020_001

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateBasisSplitting
section Source020_002


namespace OAI

noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution

variable {n : ℕ} {T : Type*} (j : T → Fin n) (hj : Function.Injective j)

abbrev RemainingCoordinate := {i : Fin n // i ∉ Set.range j}

def coordinateIndexSplitting : RemainingCoordinate j ⊕ T ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective j hj)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i : Fin n => i ∈ Set.range j)))

@[simp] theorem coordinateIndexSplitting_inr (a : T) :
    coordinateIndexSplitting j hj (Sum.inr a) = j a := rfl

@[simp] theorem coordinateIndexSplitting_symm_selected (a : T) :
    (coordinateIndexSplitting j hj).symm (j a) = Sum.inr a := by
  rw [← coordinateIndexSplitting_inr j hj a, Equiv.symm_apply_apply]

def coordinateBasisRenaming (K : Type*) [Field K] : MvPolynomial (Fin n) K ≃ₐ[K]
    MvPolynomial (RemainingCoordinate j ⊕ T) K :=
  MvPolynomial.renameEquiv K (coordinateIndexSplitting j hj).symm

variable (K : Type*) [Field K] (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
variable (t : Set Q.ResidueField) (j : t → Fin n) (hj : Function.Injective j)
variable (hcoord : ∀ a, residueCoordinate K n Q (j a) = (a : Q.ResidueField))
variable (ht : IsTranscendenceBasis K ((↑) : t → Q.ResidueField))

abbrev coordinateSplitPrime := Q.map (coordinateBasisRenaming j hj K).toRingHom

include hcoord ht in

theorem coordinateSplitPrime_basis :
    IsTranscendenceBasis K
      (splitResidueBeta K (RemainingCoordinate j) t (coordinateSplitPrime K Q t j hj)) := by
  have hb := primeResidueAlgEquiv_transcendenceBasis
    (coordinateBasisRenaming j hj K) Q ((↑) : t → Q.ResidueField) ht
  have he : splitResidueBeta K (RemainingCoordinate j) t (coordinateSplitPrime K Q t j hj) =
      fun a : t => primeResidueAlgEquiv (coordinateBasisRenaming j hj K) Q (a : Q.ResidueField) := by
    funext a
    rw [← hcoord a]
    change algebraMap (MvPolynomial (RemainingCoordinate j ⊕ t) K)
      (coordinateSplitPrime K Q t j hj).ResidueField (MvPolynomial.X (Sum.inr a)) =
      primeResidueAlgEquiv (coordinateBasisRenaming j hj K) Q
        (algebraMap (MvPolynomial (Fin n) K) Q.ResidueField (MvPolynomial.X (j a)))
    rw [primeResidueAlgEquiv_algebraMap]
    change algebraMap _ (coordinateSplitPrime K Q t j hj).ResidueField (MvPolynomial.X (Sum.inr a)) =
      algebraMap _ (coordinateSplitPrime K Q t j hj).ResidueField
        (MvPolynomial.rename (coordinateIndexSplitting j hj).symm (MvPolynomial.X (j a)))
    rw [MvPolynomial.rename_X, coordinateIndexSplitting_symm_selected]
  rw [he]
  exact hb

def coordinateBasisLocalEquiv : Localization.AtPrime Q ≃+*
    Localization.AtPrime (coordinateSplitPrime K Q t j hj) :=
  PiExponentSiegel.W23.atPrimeEquivOfRingEquiv (coordinateBasisRenaming j hj K).toRingEquiv Q

def coordinateBasisClosedPointEquiv : Localization.AtPrime Q ≃+*
    Localization.AtPrime
      (closedPolynomialIdeal K (RemainingCoordinate j) t (coordinateSplitPrime K Q t j hj)
        (coordinateSplitPrime_basis K Q t j hj hcoord ht)) :=
  (coordinateBasisLocalEquiv K Q t j hj).trans
    (polynomialPrimeClosedPointEquiv K (RemainingCoordinate j) t
      (coordinateSplitPrime K Q t j hj)
      (coordinateSplitPrime_basis K Q t j hj hcoord ht))

end PiExponentJets.PolynomialLocalResidueResolution

end

end OAI

end Source020_002

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.QuotientPrimeResidueBasis
section Source020_003


namespace OAI

noncomputable section
namespace PiExponentJets.W24

section Surjective

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

def surjective_prime_residueAlgEquiv
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hPQ : P = Q.comap f.toRingHom) : P.ResidueField ≃ₐ[k] Q.ResidueField :=
  AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ P Q f hPQ)
    ((RingHom.surjectiveOnStalks_of_surjective hf).residueFieldMap_bijective P Q hPQ)

@[simp] theorem surjective_prime_residueAlgEquiv_algebraMap
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hPQ : P = Q.comap f.toRingHom) (a : A) :
    surjective_prime_residueAlgEquiv f hf P Q hPQ (algebraMap A P.ResidueField a) =
      algebraMap B Q.ResidueField (f a) :=
  Ideal.ResidueField.map_algebraMap P Q f.toRingHom hPQ a

theorem surjective_prime_residueAlgEquiv_basis
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hPQ : P = Q.comap f.toRingHom)
    {ι : Type*} (b : ι → P.ResidueField) (hb : IsTranscendenceBasis k b) :
    IsTranscendenceBasis k (fun i => surjective_prime_residueAlgEquiv f hf P Q hPQ (b i)) :=
  (surjective_prime_residueAlgEquiv f hf P Q hPQ).isTranscendenceBasis hb

end Surjective

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

theorem quotient_prime_comap (P Q : Ideal A) (hPQ : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change Q ⊔ RingHom.ker (Ideal.Quotient.mk P) = Q
  rw [Ideal.mk_ker, sup_eq_left.mpr hPQ]

def quotientPrimeResidueAlgEquiv
    (P Q : Ideal A) [Q.IsPrime] (hPQ : P ≤ Q) :
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hPQ)
    Q.ResidueField ≃ₐ[k] (Q.map (Ideal.Quotient.mk P)).ResidueField := by
  letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hPQ)
  exact surjective_prime_residueAlgEquiv (Ideal.Quotient.mkₐ k P)
    Ideal.Quotient.mk_surjective Q (Q.map (Ideal.Quotient.mk P))
    (quotient_prime_comap P Q hPQ).symm

theorem quotientPrimeResidueAlgEquiv_basis
    (P Q : Ideal A) [Q.IsPrime] (hPQ : P ≤ Q)
    {ι : Type*} (b : ι → Q.ResidueField) (hb : IsTranscendenceBasis k b) :
    letI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hPQ)
    IsTranscendenceBasis k (fun i => quotientPrimeResidueAlgEquiv (k := k) P Q hPQ (b i)) := by
  exact (quotientPrimeResidueAlgEquiv (k := k) P Q hPQ).isTranscendenceBasis hb

end PiExponentJets.W24

end

end OAI

end Source020_003

-- Source: OAI.NumberTheory.PiExponent.Polynomials.PolynomialPrimeDimension
section Source020_004


namespace OAI

noncomputable section
namespace PiExponentJets.W24
open PiExponentSiegel.W23 PiExponentSiegelAux.W09
open PiExponentJets.PolynomialLocalResidueResolution

section Equivalence
variable {A B : Type*} [CommRing A] [CommRing B]

local instance imagePrime_isPrime (e : A ≃+* B) (Q : Ideal A) [Q.IsPrime] :
    (Q.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e

theorem ringEquiv_localizedIdeal_map (e : A ≃+* B)
    (P Q : Ideal A) [Q.IsPrime] :
    (parameterLocalizedIdeal P Q).map (atPrimeEquivOfRingEquiv e Q).toRingHom =
      parameterLocalizedIdeal (P.map e.toRingHom) (Q.map e.toRingHom) := by
  unfold parameterLocalizedIdeal
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  exact atPrimeEquivOfRingEquiv_algebraMap e Q a

def ringEquiv_localQuotient (e : A ≃+* B) (P Q : Ideal A) [Q.IsPrime] :
    (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) ≃+*
      (Localization.AtPrime (Q.map e.toRingHom) ⧸
        parameterLocalizedIdeal (P.map e.toRingHom) (Q.map e.toRingHom)) :=
  Ideal.quotientEquiv _ _ (atPrimeEquivOfRingEquiv e Q)
    (ringEquiv_localizedIdeal_map e P Q).symm

end Equivalence

section Split
variable (k α β : Type*) [Field k] [Finite α] [Finite β]
variable (P Q : Ideal (SplitPolynomial k α β)) [P.IsPrime] [Q.IsPrime]

theorem split_polynomial_prime_pair_local_dimension
    (hPQ : P ≤ Q)
    (hB : IsTranscendenceBasis k (splitResidueBeta k α β Q)) :
    ringKrullDim (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) +
      ringKrullDim (SplitPolynomial k α β ⧸ Q) =
        ringKrullDim (SplitPolynomial k α β ⧸ P) := by
  let C := FractionCoefficientPolynomial k α β ⧸ affineMappedIdeal k α β P
  let q := quotientParameterPrime P Q hPQ
  let m := quotientParameterPrime (affineMappedIdeal k α β P)
    (closedPolynomialIdeal k α β Q hB)
    (affineMappedIdeal_le_closedPoint k α β Q hB P hPQ)
  let := affineCoefficientAlgebra k α β
  let := affineQuotientAlgebra k α β P
  let := affineQuotient_scalarTower k α β P
  let := affineQuotient_faithfulSMul k α β Q hB P hPQ
  let := affineQuotient_isDomain k α β Q hB P hPQ
  let := affineQuotient_finiteType k α β P
  let := affineQuotient_isLocalization k α β Q hB P hPQ
  let b : β → q.ResidueField :=
    fun i => quotientPrimeResidueAlgEquiv (k := k) P Q hPQ (splitResidueBeta k α β Q i)
  have hb : IsTranscendenceBasis k b :=
    quotientPrimeResidueAlgEquiv_basis P Q hPQ (splitResidueBeta k α β Q) hB
  have hd := affine_prime_dimension_of_closedPoint_presentation k
    (SplitPolynomial k α β ⧸ P) β C q b hb
    ((coefficientDenominators k α β).map (Ideal.Quotient.mk P)) m
    (affineClosedQuotientLocalEquiv k α β Q hB P hPQ)
  have hlocal := (localizationQuotientParametersEquiv P Q hPQ).ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (quotientParameterPrime P Q hPQ) (Localization.AtPrime (quotientParameterPrime P Q hPQ))] at hlocal
  have hquot := @ringKrullDim_eq_of_ringEquiv
    ((SplitPolynomial k α β ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P))
    (SplitPolynomial k α β ⧸ Q)
    (inferInstance : CommRing ((SplitPolynomial k α β ⧸ P) ⧸
      Q.map (Ideal.Quotient.mk P))).toCommSemiring
    (inferInstance : CommRing (SplitPolynomial k α β ⧸ Q)).toCommSemiring
    (DoubleQuot.quotQuotEquivQuotOfLE hPQ)
  change ringKrullDim ((SplitPolynomial k α β ⧸ P) ⧸ q) =
    ringKrullDim (SplitPolynomial k α β ⧸ Q) at hquot
  rw [← hlocal, hquot] at hd
  exact hd

end Split

section FinVariables
variable (k : Type*) [Field k] (n : ℕ)
variable (P Q : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] [Q.IsPrime]

theorem fin_polynomial_prime_pair_local_dimension (hPQ : P ≤ Q) :
    ringKrullDim (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) +
      ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) =
        ringKrullDim (MvPolynomial (Fin n) k ⧸ P) := by
  classical
  obtain ⟨t, j, hfin, hj, hcoord, ht⟩ := exists_coordinate_basis_indices k n Q
  let : Finite t := hfin.to_subtype
  let e := coordinateBasisRenaming j hj k
  let P' := P.map e.toRingHom
  let Q' := Q.map e.toRingHom
  have : P'.IsPrime := Ideal.map_isPrime_of_equiv e
  have : Q'.IsPrime := Ideal.map_isPrime_of_equiv e
  have hpq : P' ≤ Q' := Ideal.map_mono hPQ
  have hb : IsTranscendenceBasis k (splitResidueBeta k (RemainingCoordinate j) t Q') :=
    coordinateSplitPrime_basis k Q t j hj hcoord ht
  have hd := split_polynomial_prime_pair_local_dimension k (RemainingCoordinate j) t P' Q' hpq hb
  have hl := (ringEquiv_localQuotient e.toRingEquiv P Q).ringKrullDim
  have hp := (Ideal.quotientEquiv P P' e.toRingEquiv rfl).ringKrullDim
  have hq := (Ideal.quotientEquiv Q Q' e.toRingEquiv rfl).ringKrullDim
  rw [← hl, ← hp, ← hq] at hd
  exact hd

end FinVariables

variable (k σ : Type*) [Field k] [Finite σ]
variable (P Q : Ideal (MvPolynomial σ k)) [P.IsPrime] [Q.IsPrime]

theorem polynomial_prime_pair_local_dimension (hPQ : P ≤ Q) :
    ringKrullDim (Localization.AtPrime Q ⧸ parameterLocalizedIdeal P Q) +
      ringKrullDim (MvPolynomial σ k ⧸ Q) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  classical
  let := Fintype.ofFinite σ
  let e : MvPolynomial σ k ≃ₐ[k] MvPolynomial (Fin (Fintype.card σ)) k :=
    MvPolynomial.renameEquiv k (Fintype.equivFin σ)
  let P' := P.map e.toRingHom
  let Q' := Q.map e.toRingHom
  have : P'.IsPrime := Ideal.map_isPrime_of_equiv e
  have : Q'.IsPrime := Ideal.map_isPrime_of_equiv e
  have hd := fin_polynomial_prime_pair_local_dimension k (Fintype.card σ) P' Q'
    (Ideal.map_mono hPQ)
  have hl := (ringEquiv_localQuotient e.toRingEquiv P Q).ringKrullDim
  have hp := (Ideal.quotientEquiv P P' e.toRingEquiv rfl).ringKrullDim
  have hq := (Ideal.quotientEquiv Q Q' e.toRingEquiv rfl).ringKrullDim
  rw [← hl, ← hp, ← hq] at hd
  exact hd

theorem polynomial_prime_pair_dimension (hPQ : P ≤ Q) :
    ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) +
      ringKrullDim (MvPolynomial σ k ⧸ Q) = ringKrullDim (MvPolynomial σ k ⧸ P) := by
  have hd := polynomial_prime_pair_local_dimension k σ P Q hPQ
  have hl := (localizationQuotientParametersEquiv P Q hPQ).ringKrullDim
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (quotientParameterPrime P Q hPQ) (Localization.AtPrime (quotientParameterPrime P Q hPQ))] at hl
  rw [hl] at hd
  exact hd


end PiExponentJets.W24

end

end OAI

end Source020_004

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHypersurfaceEquidimension
section Source020_005


namespace OAI

namespace PiExponentJets.W24

variable (k σ : Type*) [Field k] [Finite σ]

theorem minimal_prime_hypersurface_dimension
    (P Q : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (s : ℕ)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ P) = ((s + 2 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial σ k ⧸ Q) = ((s + 1 : ℕ) : WithBot ℕ∞) := by
  let : Q.IsPrime := hQ.1.1
  have hd := polynomial_prime_pair_dimension k σ P Q (le_sup_left.trans hQ.1.2)
  rw [proper_prime_cut_relative_height_eq_one P Q f hfP hQ] at hd
  have he : ringKrullDim (MvPolynomial σ k ⧸ Q) + 1 =
      ((s + 1 : ℕ) : WithBot ℕ∞) + 1 := by
    calc
      ringKrullDim (MvPolynomial σ k ⧸ Q) + 1 =
          1 + ringKrullDim (MvPolynomial σ k ⧸ Q) := add_comm _ _
      _ = ringKrullDim (MvPolynomial σ k ⧸ P) := hd
      _ = ((s + 2 : ℕ) : WithBot ℕ∞) := hdim
      _ = ((s + 1 : ℕ) : WithBot ℕ∞) + 1 := by
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
  exact ENat.WithBot.add_one_cancel.mp he

end PiExponentJets.W24

end OAI

end Source020_005

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.HilbertDifferenceDegree
section Source020_006


namespace OAI

namespace PiExponentJets.W27
open Polynomial

theorem difference_taylor_coefficient (p : Polynomial ℚ) (s : ℕ)
    (hp : p.natDegree = s+1) (a : ℚ) :
    (p - Polynomial.taylor a p).coeff s = -a * (s+1 : ℚ) * p.leadingCoeff := by
  have hd : (Polynomial.hasseDeriv s p).natDegree ≤ 1 := by
    simpa -congrConsts [hp] using Polynomial.natDegree_hasseDeriv_le p s
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hd
  have h0 : (Polynomial.hasseDeriv s p).coeff 0 = p.coeff s := by
    simp -congrConsts [Polynomial.hasseDeriv_coeff]
  have h1 : (Polynomial.hasseDeriv s p).coeff 1 = (s+1 : ℚ) * p.leadingCoeff := by
    rw [Polynomial.hasseDeriv_coeff]
    simp -congrConsts only [Nat.add_comm 1 s, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
    rw [← hp, Polynomial.coeff_natDegree]
  rw [Polynomial.coeff_sub, Polynomial.taylor_coeff, hlin]
  simp -congrConsts only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [h0, h1]
  ring

theorem difference_taylor_natDegree_le (p : Polynomial ℚ) (s : ℕ)
    (hp : p.natDegree = s+1) (a : ℚ) :
    (p - Polynomial.taylor a p).natDegree ≤ s := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [Polynomial.coeff_sub]
  by_cases he : n = s+1
  · subst n
    rw [← hp, Polynomial.coeff_natDegree, Polynomial.coeff_taylor_natDegree, sub_self]
  · have hlt : p.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa -congrConsts using hlt), sub_self]

theorem backward_difference_degree_and_leading
    (p : Polynomial ℚ) (s : ℕ) (hp : p.natDegree = s+1)
    (d : ℚ) (hd : d ≠ 0) :
    (p - Polynomial.taylor (-d) p).natDegree = s ∧
      (p - Polynomial.taylor (-d) p).leadingCoeff = d * (s+1 : ℚ) * p.leadingCoeff := by
  have hp0 : p ≠ 0 := by
    intro hz
    simp -congrConsts [hz] at hp
  have hs : (s+1 : ℚ) ≠ 0 := by positivity
  have hc : (p - Polynomial.taylor (-d) p).coeff s =
      d * (s+1 : ℚ) * p.leadingCoeff := by
    simpa -congrConsts using difference_taylor_coefficient p s hp (-d)
  have hcn : (p - Polynomial.taylor (-d) p).coeff s ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero hd hs) (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (difference_taylor_natDegree_le p s hp (-d)) hcn
  refine ⟨hdeg, ?_⟩
  simpa -congrConsts only [Polynomial.leadingCoeff, hdeg] using hc

theorem backward_difference_multiplicity
    (p : Polynomial ℚ) (s : ℕ) (hp : p.natDegree = s+1)
    (d : ℚ) (hd : d ≠ 0) :
    (p - Polynomial.taylor (-d) p).leadingCoeff *
        ((p - Polynomial.taylor (-d) p).natDegree.factorial : ℚ) =
      d * (p.leadingCoeff * (p.natDegree.factorial : ℚ)) := by
  obtain ⟨hdeg, hl⟩ := backward_difference_degree_and_leading p s hp d hd
  rw [hl, hdeg, hp, Nat.factorial_succ]
  push_cast
  ring

theorem backward_difference_eq_comp (p : Polynomial ℚ) (d : ℚ) :
    p - Polynomial.taylor (-d) p = p - p.comp (Polynomial.X - Polynomial.C d) := by
  simp -congrConsts only [Polynomial.taylor_apply, Polynomial.C_neg, sub_eq_add_neg]

end PiExponentJets.W27

end OAI

end Source020_006

-- Source: OAI.NumberTheory.PiExponent.Geometry.ProperHypersurfaceHilbert
section Source020_007


namespace OAI

namespace PiExponentJets.W64

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k] [Finite σ]

omit [Finite σ] in
theorem prime_quotient_right_regular (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (f : MvPolynomial σ k) (hfP : f ∉ P) :
    IsRightRegular (Ideal.Quotient.mk P f) := by
  have hf0 : Ideal.Quotient.mk P f ≠ 0 := by
    intro hz
    exact hfP (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  intro x y hxy
  exact mul_right_cancel₀ hf0 hxy

theorem regular_hypersurface_polynomial_eventually
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hreg : IsRightRegular (Ideal.Quotient.mk I f))
    (p : Polynomial ℚ) (N : ℕ)
    (hP : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection I n) : ℚ) = p.eval (n : ℚ)) :
    ∀ n : ℕ, N+d < n →
      (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) =
        (p-shiftHilbertPolynomial p d).eval (n : ℚ) := by
  intro n hn
  have hdn : d ≤ n := by omega
  have hnP : N < n := by omega
  have hnshift : N < n-d := by omega
  have h := regular_hilbert_step I hI f hf hreg (n-d)
  rw [Nat.sub_add_cancel hdn] at h
  have hc : (Module.finrank k (quotientSection (Ideal.span {f} ⊔ I) n) : ℚ) +
      (Module.finrank k (quotientSection I (n-d)) : ℚ) =
      (Module.finrank k (quotientSection I n) : ℚ) := by
    exact_mod_cast h
  rw [hP n hnP, hP (n-d) hnshift] at hc
  rw [Polynomial.eval_sub, shiftHilbertPolynomial_eval p d n hdn]
  exact eq_sub_of_add_eq hc

theorem prime_hypersurface_actual_hilbert_degree
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d)
    (p : Polynomial ℚ) (N s : ℕ)
    (hp : ∀ n : ℕ, N < n →
      (Module.finrank k (quotientSection P n) : ℚ) = p.eval (n : ℚ))
    (hdegree : p.natDegree = s+1) :
    ∃ q : Polynomial ℚ,
      (∃ M : ℕ, ∀ n : ℕ, M < n →
        (Module.finrank k (quotientSection (Ideal.span {f} ⊔ P) n) : ℚ) = q.eval (n : ℚ)) ∧
      q.natDegree = s ∧
      q.leadingCoeff * (q.natDegree.factorial : ℚ) =
        (d : ℚ) * (p.leadingCoeff * (p.natDegree.factorial : ℚ)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  refine ⟨p-Polynomial.taylor (-(d : ℚ)) p, ⟨N+d, ?_⟩,
    (PiExponentJets.W27.backward_difference_degree_and_leading p s hdegree (d : ℚ) hdq).1,
    PiExponentJets.W27.backward_difference_multiplicity p s hdegree (d : ℚ) hdq⟩
  intro n hn
  rw [PiExponentJets.W27.backward_difference_eq_comp]
  exact regular_hypersurface_polynomial_eventually P hP f hf
    (prime_quotient_right_regular P f hfP) p N hp n hn

end PiExponentJets.W64

end OAI

end Source020_007

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.ComponentMultiplicitySum
section Source020_008


namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra

theorem distinct_selected_factor_weight_le
    {τ β : Type*} [Fintype τ] (Q : τ → β) (hQinj : Function.Injective Q)
    (P : β) (W : τ → ℚ) (V : ℚ) (hV : 0 ≤ V)
    (hmatch : ∀ a, P = Q a → W a = V) :
    (∑ a, if P = Q a then W a else 0) ≤ V := by
  classical
  by_cases hex : ∃ a, P = Q a
  · obtain ⟨a, ha⟩ := hex
    have hsum : (∑ b, if P = Q b then W b else 0) = W a := by
      rw [Finset.sum_eq_single a]
      · simp -congrConsts only [if_pos ha]
      · intro b _ hba
        have hb : P ≠ Q b := by
          intro hb
          exact hba (hQinj (hb.symm.trans ha))
        exact if_neg hb
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ a))
    rw [hsum, hmatch a ha]
  · have hzero : (∑ a, if P = Q a then W a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact if_neg (fun ha => hex ⟨a, ha⟩)
    rw [hzero]
    exact hV

theorem grouped_count_weighted_sum_eq
    {τ β : Type*} [Fintype τ] (n : ℕ) (P : ℕ → β) (Q : τ → β) (W : τ → ℚ) :
    (∑ a, ((∑ i ∈ Finset.range n, if P i = Q a then 1 else 0 : ℕ) : ℚ) * W a) =
      ∑ i ∈ Finset.range n, ∑ a, if P i = Q a then W a else 0 := by
  classical
  simp -congrConsts only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  exact Finset.sum_comm

variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]

theorem component_multiplicity_sum_bound
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (Q : τ → Ideal (MvPolynomial σ k)) [∀ a, (Q a).IsPrime]
    (hQinj : Function.Injective Q)
    (hQhom : ∀ a, (Q a).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : ∀ a, Q a ∈ I.minimalPrimes)
    (v : τ → σ) (hv : ∀ a, MvPolynomial.X (v a) ∉ Q a)
    (hdegree : ∀ a, (actualHP (Q a) (hQhom a)).natDegree = (actualHP I hI).natDegree) :
    ∃ m : τ → ℕ,
      (∀ a, Module.length (Localization.AtPrime (Q a))
        (Localization.AtPrime (Q a) ⧸ I.map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (Q a)))) = m a) ∧
      (∀ a, 1 ≤ actualMultiplicity (Q a) (hQhom a) (actualHP I hI).natDegree) ∧
      (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a)
        (actualHP I hI).natDegree) ≤ actualMultiplicity I hI (actualHP I hI).natDegree := by
  classical
  obtain ⟨n, J, f, degrees, hmono, hstart, hend, hdata⟩ :=
    exists_homogeneous_cyclic_filtration_nat I hI
  let D := (actualHP I hI).natDegree
  have hJ : ∀ i, (J i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    intro i
    by_cases hi : i < n
    · exact (hdata i hi).1
    · have heq : J i = ⊤ := by
        apply top_unique
        rw [← hend]
        exact (monotone_nat_of_le_succ hmono) (Nat.le_of_not_gt hi)
      rw [heq]
      exact Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
  have hIle : ∀ i, I ≤ J i := fun i =>
    hstart.symm.le.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  let P : Fin n → Ideal (MvPolynomial σ k) := fun i => (J i).colon {f i}
  have hP : ∀ i : Fin n, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) :=
    fun i => homogeneous_colon_singleton (J i) (hJ i) (hdata i i.isLt).2.1
  have hIP : ∀ i : Fin n, I ≤ P i := fun i =>
    (hIle i).trans (ideal_le_colon_singleton (J i) (f i))
  have hPdeg : ∀ i : Fin n, (actualHP (P i) (hP i)).natDegree ≤ D :=
    fun i => actualHP_natDegree_antitone hI (hP i) (hIP i)
  let U : ℕ → ℚ := fun i => actualMultiplicity (J i) (hJ i) D
  let V : ℕ → ℚ := fun i =>
    if hi : i < n then actualMultiplicity (P ⟨i, hi⟩) (hP ⟨i, hi⟩) D else 0
  have hUstep : ∀ i < n, U i = U (i+1) + V i := by
    intro i hi
    simp -congrConsts only [U, V, dif_pos hi]
    exact actualMultiplicity_cyclic_step (J i) (J (i+1)) (hJ i) (hJ (i+1))
      (f i) (hdata i hi).2.1 (hdata i hi).2.2.2.2 (hP ⟨i, hi⟩) D (hPdeg ⟨i, hi⟩)
  have hUzero : U 0 = actualMultiplicity I hI D :=
    actualMultiplicity_congr (hJ 0) hI hstart D
  have hUend : U n = 0 := by
    have htop := Ideal.IsHomogeneous.top (MvPolynomial.homogeneousSubmodule σ k)
    exact (actualMultiplicity_congr (hJ n) htop hend D).trans (actualMultiplicity_top htop D)
  have hsum : actualMultiplicity I hI D = ∑ i ∈ Finset.range n, V i := by
    have ht := rational_filtration_telescope U V n hUstep
    rw [hUzero, hUend, add_zero] at ht
    exact ht
  let m : τ → ℕ := fun a =>
    ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q a then 1 else 0
  have hm : ∀ a, Module.length (Localization.AtPrime (Q a))
      (Localization.AtPrime (Q a) ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime (Q a)))) = m a := by
    intro a
    have hlength := localized_cyclic_filtration_length I (Q a) (hQ a)
      J hmono hstart n hend f
      (fun i hi => (hdata i hi).2.2.2.2) (fun i hi => (hdata i hi).2.2.2.1)
    rw [hlength]
    simp -congrConsts only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpositive : ∀ a, 1 ≤ actualMultiplicity (Q a) (hQhom a) D := by
    intro a
    obtain ⟨N, hN⟩ := actualHP_eventually (Q a) (hQhom a)
    exact W27.prime_eventual_hilbert_coefficient_ge_one (Q a) (v a) (hv a)
      (actualHP (Q a) (hQhom a)) (N+1) D
      (fun t ht => (hN t (by omega)).symm) (hdegree a)
  refine ⟨m, hm, hpositive, ?_⟩
  change (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a) D) ≤
    actualMultiplicity I hI D
  rw [hsum]
  have hgroup := grouped_count_weighted_sum_eq n
    (fun i => (J i).colon {f i}) Q (fun a => actualMultiplicity (Q a) (hQhom a) D)
  change (∑ a, (m a : ℚ) * actualMultiplicity (Q a) (hQhom a) D) = _ at hgroup
  rw [hgroup]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  have hnonneg : 0 ≤ V i := by
    simp -congrConsts only [V, dif_pos hin]
    exact actualMultiplicity_nonneg (P ⟨i, hin⟩) (hP ⟨i, hin⟩) D (hPdeg ⟨i, hin⟩)
  apply distinct_selected_factor_weight_le Q hQinj ((J i).colon {f i})
    (fun a => actualMultiplicity (Q a) (hQhom a) D) (V i) hnonneg
  intro a heq
  simp -congrConsts only [V, dif_pos hin]
  exact (actualMultiplicity_congr (hP ⟨i, hin⟩) (hQhom a) heq D).symm

end PiExponentJets.W22

end OAI

end Source020_008

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeCutBudget
section Source020_009


namespace OAI

namespace PiExponentJets.W22

open PiExponentJets.W64
open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ τ : Type*} [Field k] [Fintype σ] [Fintype τ]

noncomputable def actualLocalLength (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] : ℕ :=
  (Module.length (Localization.AtPrime Q)
    (Localization.AtPrime Q ⧸ I.map
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q)))).toNat

theorem actualLocalLength_spec
    (I Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : Q ∈ I.minimalPrimes) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = actualLocalLength I Q := by
  obtain ⟨n, J, f, d, hmono, hstart, hend, hdata, hlength⟩ :=
    exists_homogeneous_component_length_count I Q hI hQ
  let m : ℕ := ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0
  have hm : Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime Q))) = m := by
    rw [hlength]
    simp -congrConsts only [m, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp -congrConsts only [actualLocalLength, hm, ENat.toNat_natCast]

omit [Fintype σ] in
theorem primeCut_isHomogeneous
    (P : Ideal (MvPolynomial σ k))
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d) :
    (Ideal.span {f} ⊔ P).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  have hsingle : (Ideal.span {f}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
    apply Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule σ k)
    intro x hx
    have hxf : x = f := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨d, hf⟩
  exact hsingle.sup hP

theorem actualHP_prime_cut_degree_multiplicity
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d) (s : ℕ)
    (hdegree : (actualHP P hP).natDegree = s+1) :
    (actualHP (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf)).natDegree = s ∧
      actualMultiplicity (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf) s =
        (d : ℚ) * actualMultiplicity P hP (s+1) := by
  obtain ⟨N, hN⟩ := actualHP_eventually P hP
  obtain ⟨q, ⟨M, hM⟩, hqdegree, hqmult⟩ :=
    prime_hypersurface_actual_hilbert_degree P hP f hf hfP hd
      (actualHP P hP) N s hN hdegree
  have hq : actualHP (Ideal.span {f} ⊔ P) (primeCut_isHomogeneous P hP f hf) = q :=
    actualHP_unique _ _ q M hM
  refine ⟨by rw [hq]; exact hqdegree, ?_⟩
  unfold actualMultiplicity
  rw [hq]
  simpa -congrConsts only [Polynomial.leadingCoeff, hqdegree, hdegree] using hqmult

theorem prime_cut_component_budget
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} (f : MvPolynomial σ k) (hf : f.IsHomogeneous d)
    (hfP : f ∉ P) (hd : 0 < d) (s : ℕ)
    (hdegree : (actualHP P hP).natDegree = s+1)
    (Q : τ → Ideal (MvPolynomial σ k)) [∀ a, (Q a).IsPrime]
    (hQinj : Function.Injective Q)
    (hQhom : ∀ a, (Q a).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hQ : ∀ a, Q a ∈ (Ideal.span {f} ⊔ P).minimalPrimes)
    (v : τ → σ) (hv : ∀ a, MvPolynomial.X (v a) ∉ Q a)
    (hchildDegree : ∀ a, (actualHP (Q a) (hQhom a)).natDegree = s) :
    (∑ a, (actualLocalLength (Ideal.span {f} ⊔ P) (Q a) : ℚ) *
      actualMultiplicity (Q a) (hQhom a) s) ≤
      (d : ℚ) * actualMultiplicity P hP (s+1) := by
  have hI := primeCut_isHomogeneous P hP f hf
  obtain ⟨hIdegree, hImult⟩ := actualHP_prime_cut_degree_multiplicity
    P hP f hf hfP hd s hdegree
  obtain ⟨m, hm, hpositive, hbudget⟩ := component_multiplicity_sum_bound
    (Ideal.span {f} ⊔ P) hI Q hQinj hQhom hQ v hv
      (fun a => (hchildDegree a).trans hIdegree.symm)
  have hmactual : ∀ a, actualLocalLength (Ideal.span {f} ⊔ P) (Q a) = m a := by
    intro a
    unfold actualLocalLength
    rw [hm a, ENat.toNat_natCast]
  simpa -congrConsts only [hIdegree, hmactual, hImult] using hbudget

theorem actualHP_natDegree_of_prime_dimension
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQ : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ Q) (s : ℕ)
    (hdim : ringKrullDim (MvPolynomial σ k ⧸ Q) = (s+1 : ℕ)) :
    (actualHP Q hQ).natDegree = s := by
  obtain ⟨N, hN⟩ := actualHP_eventually Q hQ
  have h := W24.prime_hilbert_natDegree_add_one_eq_krullDim Q hQ v hv
    (actualHP Q hQ) (N+1) (fun n hn => (hN n (by omega)).symm)
  have heq : (actualHP Q hQ).natDegree + 1 = s+1 := by exact_mod_cast h.trans hdim
  omega

end PiExponentJets.W22

end OAI

end Source020_009

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedIntersectionCycles
section Source020_010


namespace OAI

namespace PiExponentJets.W22

open scoped BigOperators Classical
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v w

def ProjectiveComponent (k : Type u) (σ : Type v) [Field k] :=
  {P : Ideal (MvPolynomial σ k) // P.IsPrime ∧
    P.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) ∧
    ∃ i : σ, MvPolynomial.X i ∉ P}

namespace ProjectiveComponent

variable {k : Type u} {σ : Type v} [Field k]

instance (P : ProjectiveComponent k σ) : P.val.IsPrime := P.property.1

theorem homogeneous (P : ProjectiveComponent k σ) :
    P.val.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := P.property.2.1

noncomputable def coordinate (P : ProjectiveComponent k σ) : σ :=
  P.property.2.2.choose

theorem coordinate_not_mem (P : ProjectiveComponent k σ) :
    MvPolynomial.X P.coordinate ∉ P.val := P.property.2.2.choose_spec

variable [Fintype σ]

noncomputable def hilbertDegree (P : ProjectiveComponent k σ) : ℚ :=
  actualMultiplicity P.val P.homogeneous (actualHP P.val P.homogeneous).natDegree

theorem hilbertDegree_ge_one (P : ProjectiveComponent k σ) : 1 ≤ P.hilbertDegree := by
  obtain ⟨N, hN⟩ := actualHP_eventually P.val P.homogeneous
  exact W27.prime_eventual_hilbert_coefficient_ge_one P.val P.coordinate P.coordinate_not_mem
    (actualHP P.val P.homogeneous) (N+1) (actualHP P.val P.homogeneous).natDegree
    (fun n hn => (hN n (by omega)).symm) rfl

end ProjectiveComponent

structure RetainedPrimeCycle (k : Type u) (σ : Type v) [Field k] where
  Index : Type w
  finiteIndex : Fintype Index
  component : Index → ProjectiveComponent k σ
  coefficient : Index → ℕ

namespace RetainedPrimeCycle

variable {k : Type u} {σ : Type v} [Field k] [Fintype σ]

instance (C : RetainedPrimeCycle.{u,v,w} k σ) : Fintype C.Index := C.finiteIndex

noncomputable def degree (C : RetainedPrimeCycle.{u,v,w} k σ) : ℚ :=
  ∑ a, (C.coefficient a : ℚ) * (C.component a).hilbertDegree

noncomputable def coefficientAt (C : RetainedPrimeCycle.{u,v,w} k σ)
    (P : ProjectiveComponent k σ) : ℕ :=
  ∑ a, if C.component a = P then C.coefficient a else 0

theorem degree_nonneg (C : RetainedPrimeCycle.{u,v,w} k σ) : 0 ≤ C.degree := by
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num)
    (ProjectiveComponent.hilbertDegree_ge_one (C.component a)))

theorem coefficientAt_le_degree (C : RetainedPrimeCycle.{u,v,w} k σ)
    (P : ProjectiveComponent k σ) : (C.coefficientAt P : ℚ) ≤ C.degree := by
  unfold coefficientAt degree
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : C.component a = P
  · simp -congrConsts only [if_pos h]
    have hc : (0 : ℚ) ≤ C.coefficient a := Nat.cast_nonneg _
    have hd := (C.component a).hilbertDegree_ge_one
    nlinarith
  · simp -congrConsts only [if_neg h, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num)
      (C.component a).hilbertDegree_ge_one)

structure ProperCut (C : RetainedPrimeCycle.{u,v,w} k σ) where
  polynomial : MvPolynomial σ k
  polynomialDegree : ℕ
  positiveDegree : 0 < polynomialDegree
  homogeneous : polynomial.IsHomogeneous polynomialDegree
  avoidsParent : ∀ a, polynomial ∉ (C.component a).val
  dimensionIndex : ℕ
  parentDegree : ∀ a,
    (actualHP (C.component a).val (C.component a).homogeneous).natDegree = dimensionIndex+1
  Child : C.Index → Type w
  finiteChild : ∀ a, Fintype (Child a)
  child : ∀ a, Child a → ProjectiveComponent k σ
  distinctChild : ∀ a, Function.Injective (child a)
  minimalChild : ∀ a b,
    (child a b).val ∈ (Ideal.span {polynomial} ⊔ (C.component a).val).minimalPrimes
  childDegree : ∀ a b,
    (actualHP (child a b).val (child a b).homogeneous).natDegree = dimensionIndex

namespace ProperCut

variable {C : RetainedPrimeCycle.{u,v,w} k σ}

instance (F : ProperCut C) (a : C.Index) : Fintype (F.Child a) := F.finiteChild a

noncomputable def cutLength (F : ProperCut C) (a : C.Index) (b : F.Child a) : ℕ :=
  actualLocalLength (Ideal.span {F.polynomial} ⊔ (C.component a).val) (F.child a b).val

theorem cutLength_spec (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    Module.length (Localization.AtPrime (F.child a b).val)
      (Localization.AtPrime (F.child a b).val ⧸
        (Ideal.span {F.polynomial} ⊔ (C.component a).val).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (F.child a b).val))) =
      F.cutLength a b :=
  actualLocalLength_spec _ _
    (primeCut_isHomogeneous _ (C.component a).homogeneous F.polynomial F.homogeneous)
    (F.minimalChild a b)

noncomputable def next (F : ProperCut C) : RetainedPrimeCycle.{u,v,w} k σ where
  Index := Σ a : C.Index, F.Child a
  finiteIndex := inferInstance
  component := fun x => F.child x.1 x.2
  coefficient := fun x => C.coefficient x.1 * F.cutLength x.1 x.2

@[simp] theorem next_component (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    F.next.component ⟨a,b⟩ = F.child a b := rfl

@[simp] theorem next_coefficient (F : ProperCut C) (a : C.Index) (b : F.Child a) :
    F.next.coefficient ⟨a,b⟩ = C.coefficient a * F.cutLength a b := rfl

def CoversBelow (F : ProperCut C) (T : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ a Q, Q ∈ (Ideal.span {F.polynomial} ⊔ (C.component a).val).minimalPrimes →
    Q ≤ T → ∃ b, (F.child a b).val = Q

theorem parent_budget (F : ProperCut C) (a : C.Index) :
    (∑ b, (F.cutLength a b : ℚ) * (F.child a b).hilbertDegree) ≤
      (F.polynomialDegree : ℚ) * (C.component a).hilbertDegree := by
  have hinj : Function.Injective (fun b : F.Child a => (F.child a b).val) := by
    intro b c h
    exact F.distinctChild a (Subtype.ext h)
  have h := prime_cut_component_budget (C.component a).val (C.component a).homogeneous
    F.polynomial F.homogeneous (F.avoidsParent a) F.positiveDegree F.dimensionIndex
    (F.parentDegree a) (fun b : F.Child a => (F.child a b).val) hinj
    (fun b => (F.child a b).homogeneous) (F.minimalChild a)
    (fun b => (F.child a b).coordinate) (fun b => (F.child a b).coordinate_not_mem)
    (F.childDegree a)
  simpa -congrConsts only [cutLength, ProjectiveComponent.hilbertDegree, F.childDegree, F.parentDegree] using h

theorem degree_next_le (F : ProperCut C) :
    F.next.degree ≤ (F.polynomialDegree : ℚ) * C.degree := by
  change (∑ x : Σ a : C.Index, F.Child a,
    ((C.coefficient x.1 * F.cutLength x.1 x.2 : ℕ) : ℚ) *
      (F.child x.1 x.2).hilbertDegree) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ a, (C.coefficient a : ℚ) *
        ((F.polynomialDegree : ℚ) * (C.component a).hilbertDegree) := by
      apply Finset.sum_le_sum
      intro a _
      simpa -congrConsts only [Nat.cast_mul, mul_assoc, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (F.parent_budget a) (Nat.cast_nonneg (C.coefficient a))
    _ = (F.polynomialDegree : ℚ) * C.degree := by
      rw [degree, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

end ProperCut

inductive ProperCutHistory (C₀ : RetainedPrimeCycle.{u,v,w} k σ) :
    RetainedPrimeCycle.{u,v,w} k σ → ℕ → Prop
  | nil : ProperCutHistory C₀ C₀ 1
  | step {C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
      (previous : ProperCutHistory C₀ C e) (F : ProperCut C) :
      ProperCutHistory C₀ F.next (e * F.polynomialDegree)

theorem ProperCutHistory.degree_bound
    {C₀ C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
    (h : ProperCutHistory C₀ C e) : C.degree ≤ (e : ℚ) * C₀.degree := by
  induction h with
  | nil => simp -congrConsts
  | @step C e previous F ih =>
    calc
      F.next.degree ≤ (F.polynomialDegree : ℚ) * C.degree := F.degree_next_le
      _ ≤ (F.polynomialDegree : ℚ) * ((e : ℚ) * C₀.degree) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg F.polynomialDegree)
      _ = ((e * F.polynomialDegree : ℕ) : ℚ) * C₀.degree := by
        rw [Nat.cast_mul]
        ring

theorem ProperCutHistory.coefficient_bound
    {C₀ C : RetainedPrimeCycle.{u,v,w} k σ} {e : ℕ}
    (h : ProperCutHistory C₀ C e) (P : ProjectiveComponent k σ) :
    (C.coefficientAt P : ℚ) ≤ (e : ℚ) * C₀.degree :=
  (C.coefficientAt_le_degree P).trans h.degree_bound

end RetainedPrimeCycle
end PiExponentJets.W22

end OAI

end Source020_010

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.RetainedMinimalPrimeFamily
section Source020_011


namespace OAI

namespace PiExponentJets.W22

open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {k σ : Type u} [Field k] [Fintype σ]

def RetainedMinimalPrime (I T : Ideal (MvPolynomial σ k)) :=
  {Q : Ideal (MvPolynomial σ k) // Q ∈ I.minimalPrimes ∧ Q ≤ T}

namespace RetainedMinimalPrime

variable {I T : Ideal (MvPolynomial σ k)}

noncomputable instance finiteFamily (I T : Ideal (MvPolynomial σ k)) :
    Fintype (RetainedMinimalPrime I T) := by
  have hfinite : {Q : Ideal (MvPolynomial σ k) | Q ∈ I.minimalPrimes ∧ Q ≤ T}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) I).subset
      (fun _ h => h.1)
  exact hfinite.fintype

instance (Q : RetainedMinimalPrime I T) : Q.val.IsPrime := Q.property.1.1.1

noncomputable def toComponent
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    ProjectiveComponent k σ :=
  ⟨Q.val, Q.property.1.1.1,
    PiExponentSiegel.W17.ConeLocalLength.minimalPrime_isHomogeneous I Q.val hI Q.property.1,
    v, fun h => hv (Q.property.2 h)⟩

omit [Fintype σ] in
@[simp] theorem toComponent_val
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) (Q : RetainedMinimalPrime I T) :
    (toComponent hI v hv Q).val = Q.val := rfl

omit [Fintype σ] in
theorem toComponent_injective
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (v : σ) (hv : MvPolynomial.X v ∉ T) :
    Function.Injective (toComponent hI v hv : RetainedMinimalPrime I T → ProjectiveComponent k σ) := by
  intro Q R h
  exact Subtype.ext (congrArg (fun P : ProjectiveComponent k σ => P.val) h)

end RetainedMinimalPrime

namespace RetainedPrimeCycle

noncomputable def canonicalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) : ProperCut C where
  polynomial := f
  polynomialDegree := d
  positiveDegree := hd
  homogeneous := hf
  avoidsParent := havoid
  dimensionIndex := s
  parentDegree := hparent
  Child := fun a => RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T
  finiteChild := fun _ => inferInstance
  child := fun a => RetainedMinimalPrime.toComponent
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  distinctChild := fun a => RetainedMinimalPrime.toComponent_injective
    (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv
  minimalChild := fun _ Q => Q.property.1
  childDegree := fun a Q => actualHP_natDegree_of_prime_dimension Q.val
    (RetainedMinimalPrime.toComponent
      (primeCut_isHomogeneous _ (C.component a).homogeneous f hf) v hv Q).homogeneous
    v (fun h => hv (Q.property.2 h)) s (hchildDim a Q)

theorem canonicalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    (canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).CoversBelow T := by
  intro a Q hQ hQT
  exact ⟨⟨Q, hQ, hQT⟩, rfl⟩

theorem canonicalRetainedCut_next_le_target
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T)
    (hchildDim : ∀ a
      (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T),
      ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ)) :
    ∀ x, ((canonicalRetainedCut C f d hd hf havoid s hparent T v hv hchildDim).next.component x).val ≤ T := by
  intro x
  exact x.2.property.2

end RetainedPrimeCycle
end PiExponentJets.W22

end OAI

end Source020_011

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.EquidimensionalRetainedCut
section Source020_012


namespace OAI

namespace PiExponentJets.W22.RetainedPrimeCycle

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k] [Fintype σ]

theorem retainedChild_dimension
    (C : RetainedPrimeCycle.{u,u,u} k σ) (f : MvPolynomial σ k)
    (havoid : ∀ a, f ∉ (C.component a).val) (s : ℕ)
    (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (a : C.Index)
    (Q : RetainedMinimalPrime (Ideal.span {f} ⊔ (C.component a).val) T) :
    ringKrullDim (MvPolynomial σ k ⧸ Q.val) = (s+1 : ℕ) := by
  obtain ⟨N, hN⟩ := actualHP_eventually (C.component a).val (C.component a).homogeneous
  have hPdim := W24.prime_hilbert_natDegree_add_one_eq_krullDim (C.component a).val
    (C.component a).homogeneous (C.component a).coordinate (C.component a).coordinate_not_mem
    (actualHP (C.component a).val (C.component a).homogeneous) (N+1)
    (fun n hn => (hN n (by omega)).symm)
  have hdim : ringKrullDim (MvPolynomial σ k ⧸ (C.component a).val) = (s+2 : ℕ) := by
    calc
      _ = ((actualHP (C.component a).val (C.component a).homogeneous).natDegree + 1 :
          WithBot ℕ∞) := hPdim.symm
      _ = ((s+2 : ℕ) : WithBot ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (by rw [hparent a])
  exact W24.minimal_prime_hypersurface_dimension k σ (C.component a).val Q.val f
    (havoid a) (by simpa -congrConsts only [sup_comm] using Q.property.1) s hdim

noncomputable def equidimensionalRetainedCut
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) : ProperCut C :=
  canonicalRetainedCut C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)

theorem equidimensionalRetainedCut_covers
    (C : RetainedPrimeCycle.{u,u,u} k σ)
    (f : MvPolynomial σ k) (d : ℕ) (hd : 0 < d) (hf : f.IsHomogeneous d)
    (havoid : ∀ a, f ∉ (C.component a).val)
    (s : ℕ) (hparent : ∀ a,
      (actualHP (C.component a).val (C.component a).homogeneous).natDegree = s+1)
    (T : Ideal (MvPolynomial σ k)) (v : σ) (hv : MvPolynomial.X v ∉ T) :
    (equidimensionalRetainedCut C f d hd hf havoid s hparent T v hv).CoversBelow T :=
  canonicalRetainedCut_covers C f d hd hf havoid s hparent T v hv
    (retainedChild_dimension C f havoid s hparent T)

end PiExponentJets.W22.RetainedPrimeCycle

end OAI

end Source020_012

-- Source: OAI.NumberTheory.PiExponent.Cohomology.EndomorphismEulerAdditivity
section Source020_013


namespace OAI

namespace PiExponentJets.EndomorphismEuler

section InducedMaps

variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

def kernelMap (u : M →ₗ[A] M) (v : N →ₗ[A] N) (f : M →ₗ[A] N)
    (comm : f.comp u = v.comp f) : LinearMap.ker u →ₗ[A] LinearMap.ker v :=
  (f.domRestrict (LinearMap.ker u)).codRestrict (LinearMap.ker v) (by
    intro x
    change v (f x) = 0
    rw [← show f (u x) = v (f x) from DFunLike.congr_fun comm (x : M),
      show u x = 0 from x.property, map_zero])

@[simp] theorem kernelMap_apply (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (x : LinearMap.ker u) :
    (kernelMap u v f comm x : N) = f x := rfl

theorem kernelMap_injective (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (hf : Function.Injective f) :
    Function.Injective (kernelMap u v f comm) := by
  intro x y h
  apply Subtype.ext
  apply hf
  exact congrArg Subtype.val h

def cokernelMap (u : M →ₗ[A] M) (v : N →ₗ[A] N) (f : M →ₗ[A] N)
    (comm : f.comp u = v.comp f) :
    (M ⧸ LinearMap.range u) →ₗ[A] (N ⧸ LinearMap.range v) :=
  Submodule.mapQ (LinearMap.range u) (LinearMap.range v) f (by
    rintro x ⟨y, rfl⟩
    exact ⟨f y, (DFunLike.congr_fun comm y).symm⟩)

@[simp] theorem cokernelMap_mk (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (x : M) :
    cokernelMap u v f comm ((LinearMap.range u).mkQ x) =
      (LinearMap.range v).mkQ (f x) := rfl

theorem cokernelMap_surjective (u : M →ₗ[A] M) (v : N →ₗ[A] N)
    (f : M →ₗ[A] N) (comm : f.comp u = v.comp f) (hf : Function.Surjective f) :
    Function.Surjective (cokernelMap u v f comm) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range v) y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨(LinearMap.range u).mkQ x, rfl⟩

end InducedMaps

section ActualSnake

variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]

variable (u₁ : M₁ →ₗ[A] M₁) (u₂ : M₂ →ₗ[A] M₂) (u₃ : M₃ →ₗ[A] M₃)
  (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hExact : Function.Exact f g)
  (hleft : f.comp u₁ = u₂.comp f) (hright : g.comp u₂ = u₃.comp g)
  (hf : Function.Injective f) (hg : Function.Surjective g)

include hExact hf in

theorem kernelMap_exact :
    Function.Exact (kernelMap u₁ u₂ f hleft) (kernelMap u₂ u₃ g hright) := by
  intro x
  constructor
  · intro hx
    have hgx : g x = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (hExact x).mp hgx
    have huy : u₁ y = 0 := by
      apply hf
      calc
        f (u₁ y) = u₂ (f y) := DFunLike.congr_fun hleft y
        _ = 0 := by rw [hy]; exact x.property
        _ = f 0 := (map_zero f).symm
    exact ⟨⟨y, huy⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact hExact.apply_apply_eq_zero (y : M₁)

include hExact hg in

theorem cokernelMap_exact :
    Function.Exact (cokernelMap u₁ u₂ f hleft) (cokernelMap u₂ u₃ g hright) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range u₂) x
  constructor
  · intro hx
    change (LinearMap.range u₃).mkQ (g x) = 0 at hx
    have hmem : g x ∈ LinearMap.range u₃ := (Submodule.Quotient.mk_eq_zero (LinearMap.range u₃)).mp hx
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨y, hy⟩ := hg z
    have hxy : g (x - u₂ y) = 0 := by
      rw [map_sub, show g (u₂ y) = u₃ (g y) from DFunLike.congr_fun hright y,
        hy, hz, sub_self]
    obtain ⟨w, hw⟩ := (hExact (x - u₂ y)).mp hxy
    refine ⟨(LinearMap.range u₁).mkQ w, ?_⟩
    change (LinearMap.range u₂).mkQ (f w) = (LinearMap.range u₂).mkQ x
    rw [hw, map_sub]
    have hz₂ : (LinearMap.range u₂).mkQ (u₂ y) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂)).mpr ⟨y, rfl⟩
    rw [hz₂, sub_zero]
  · rintro ⟨y, hy⟩
    rw [← hy]
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range u₁) y
    change (LinearMap.range u₃).mkQ (g (f y)) = 0
    rw [hExact.apply_apply_eq_zero, map_zero]

noncomputable def connecting :
    LinearMap.ker u₃ →ₗ[A] (M₁ ⧸ LinearMap.range u₁) :=
  SnakeLemma.δ' u₁ u₂ u₃ f g hExact f g hExact hleft hright
    (LinearMap.ker u₃).subtype (LinearMap.exact_subtype_ker_map u₃)
    (LinearMap.range u₁).mkQ (LinearMap.exact_map_mkQ_range u₁) hg hf

theorem exact_kernel_connecting :
    Function.Exact (kernelMap u₂ u₃ g hright)
      (connecting u₁ u₂ u₃ f g hExact hleft hright hf hg) := by
  exact SnakeLemma.exact_δ'_right
    (i₁ := u₁) (i₂ := u₂) (i₃ := u₃)
    (f₁ := f) (f₂ := g) (hf := hExact) (g₁ := f) (g₂ := g) (hg := hExact)
    (h₁ := hleft) (h₂ := hright)
    (ι₂ := (LinearMap.ker u₂).subtype) (hι₂ := LinearMap.exact_subtype_ker_map u₂)
    (ι₃ := (LinearMap.ker u₃).subtype) (hι₃ := LinearMap.exact_subtype_ker_map u₃)
    (π₁ := (LinearMap.range u₁).mkQ) (hπ₁ := LinearMap.exact_map_mkQ_range u₁)
    hg hf (kernelMap u₂ u₃ g hright) (by ext x; rfl)
    (Submodule.subtype_injective _)

theorem exact_connecting_cokernel :
    Function.Exact (connecting u₁ u₂ u₃ f g hExact hleft hright hf hg)
      (cokernelMap u₁ u₂ f hleft) := by
  exact SnakeLemma.exact_δ'_left
    (i₁ := u₁) (i₂ := u₂) (i₃ := u₃)
    (f₁ := f) (f₂ := g) (hf := hExact) (g₁ := f) (g₂ := g) (hg := hExact)
    (h₁ := hleft) (h₂ := hright)
    (ι₃ := (LinearMap.ker u₃).subtype) (hι₃ := LinearMap.exact_subtype_ker_map u₃)
    (π₁ := (LinearMap.range u₁).mkQ) (hπ₁ := LinearMap.exact_map_mkQ_range u₁)
    (π₂ := (LinearMap.range u₂).mkQ) (hπ₂ := LinearMap.exact_map_mkQ_range u₂)
    hg hf (cokernelMap u₁ u₂ f hleft) (by ext x; rfl)
    (Submodule.mkQ_surjective _)

end ActualSnake

section LengthAlgebra

variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem length_eq_kernel_add_range (f : M →ₗ[A] N) :
    Module.length A M = Module.length A (LinearMap.ker f) +
      Module.length A (LinearMap.range f) := by
  calc
    Module.length A M = Module.length A (LinearMap.ker f) +
        Module.length A (M ⧸ LinearMap.ker f) :=
      Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
        (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
        (LinearMap.exact_subtype_mkQ _)
    _ = _ := by rw [(LinearMap.quotKerEquivRange f).length_eq]

end LengthAlgebra

section SixTerm

variable {A X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [CommRing A]
  [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₂] [Module A X₂]
  [AddCommGroup X₃] [Module A X₃] [AddCommGroup X₄] [Module A X₄]
  [AddCommGroup X₅] [Module A X₅] [AddCommGroup X₆] [Module A X₆]

theorem six_term_length_cross_add
    (a : X₁ →ₗ[A] X₂) (b : X₂ →ₗ[A] X₃) (c : X₃ →ₗ[A] X₄)
    (d : X₄ →ₗ[A] X₅) (e : X₅ →ₗ[A] X₆)
    (ha : Function.Injective a) (he : Function.Surjective e)
    (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hcd : Function.Exact c d) (hde : Function.Exact d e) :
    Module.length A X₅ + Module.length A X₁ + Module.length A X₃ =
      Module.length A X₂ + Module.length A X₄ + Module.length A X₆ := by
  have h₁ : Module.length A X₁ = Module.length A (LinearMap.range a) :=
    (LinearEquiv.ofInjective a ha).length_eq
  have h₂ : Module.length A X₂ = Module.length A (LinearMap.range a) +
      Module.length A (LinearMap.range b) := by
    rw [length_eq_kernel_add_range b, ← LinearMap.exact_iff.mp hab]
  have h₃ : Module.length A X₃ = Module.length A (LinearMap.range b) +
      Module.length A (LinearMap.range c) := by
    rw [length_eq_kernel_add_range c, ← LinearMap.exact_iff.mp hbc]
  have h₄ : Module.length A X₄ = Module.length A (LinearMap.range c) +
      Module.length A (LinearMap.range d) := by
    rw [length_eq_kernel_add_range d, ← LinearMap.exact_iff.mp hcd]
  have h₅ : Module.length A X₅ = Module.length A (LinearMap.range d) +
      Module.length A (LinearMap.range e) := by
    rw [length_eq_kernel_add_range e, ← LinearMap.exact_iff.mp hde]
  have h₆ : Module.length A (LinearMap.range e) = Module.length A X₆ := by
    rw [LinearMap.range_eq_top.mpr he]
    exact Module.length_top
  rw [h₁, h₂, h₃, h₄, h₅, ← h₆]
  ac_rfl

end SixTerm

section Euler

variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]

theorem endomorphism_euler_cross_add
    (u₁ : M₁ →ₗ[A] M₁) (u₂ : M₂ →ₗ[A] M₂) (u₃ : M₃ →ₗ[A] M₃)
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hExact : Function.Exact f g)
    (hleft : f.comp u₁ = u₂.comp f) (hright : g.comp u₂ = u₃.comp g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.length A (M₂ ⧸ LinearMap.range u₂) +
        Module.length A (LinearMap.ker u₁) + Module.length A (LinearMap.ker u₃) =
      Module.length A (LinearMap.ker u₂) + Module.length A (M₁ ⧸ LinearMap.range u₁) +
        Module.length A (M₃ ⧸ LinearMap.range u₃) := by
  exact six_term_length_cross_add
    (kernelMap u₁ u₂ f hleft) (kernelMap u₂ u₃ g hright)
    (connecting u₁ u₂ u₃ f g hExact hleft hright hf hg)
    (cokernelMap u₁ u₂ f hleft) (cokernelMap u₂ u₃ g hright)
    (kernelMap_injective u₁ u₂ f hleft hf) (cokernelMap_surjective u₂ u₃ g hright hg)
    (kernelMap_exact (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (f := f) (g := g)
      (hExact := hExact) (hleft := hleft) (hright := hright) (hf := hf))
    (exact_kernel_connecting u₁ u₂ u₃ f g hExact hleft hright hf hg)
    (exact_connecting_cokernel u₁ u₂ u₃ f g hExact hleft hright hf hg)
    (cokernelMap_exact (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (f := f) (g := g)
      (hExact := hExact) (hleft := hleft) (hright := hright) (hg := hg))

end Euler

end PiExponentJets.EndomorphismEuler

end OAI

end Source020_013

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionTransport
section Source020_014


namespace OAI

namespace PiExponentJets.W28.LocalIntersection

variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem map_scalar_kernel (e : M ≃ₗ[A] N) (x : A) :
    (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))).map e.toLinearMap =
      LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N)) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change x • e z = 0
    change x • z = 0 at hz
    rw [← map_smul, hz, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change x • e.symm y = 0
    change x • y = 0 at hy
    rw [← map_smul, hy, map_zero]

theorem map_scalar_range (e : M ≃ₗ[A] N) (x : A) :
    (LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))).map e.toLinearMap =
      LinearMap.range (x • (LinearMap.id : N →ₗ[A] N)) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    refine ⟨e w, ?_⟩
    change x • e w = e (x • w)
    exact (map_smul e x w).symm
  · rintro ⟨z, rfl⟩
    refine ⟨x • e.symm z, ⟨e.symm z, rfl⟩, ?_⟩
    change e (x • e.symm z) = x • z
    rw [map_smul, e.apply_symm_apply]

noncomputable def scalarKernelEquiv (e : M ≃ₗ[A] N) (x : A) :
    LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M)) ≃ₗ[A]
      LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N)) :=
  e.ofSubmodules _ _ (map_scalar_kernel e x)

noncomputable def scalarCokernelEquiv (e : M ≃ₗ[A] N) (x : A) :
    (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) ≃ₗ[A]
      (N ⧸ LinearMap.range (x • (LinearMap.id : N →ₗ[A] N))) :=
  Submodule.Quotient.equiv _ _ e (map_scalar_range e x)

theorem scalar_kernel_length_eq (e : M ≃ₗ[A] N) (x : A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) =
      Module.length A (LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N))) :=
  (scalarKernelEquiv e x).length_eq

theorem scalar_cokernel_length_eq (e : M ≃ₗ[A] N) (x : A) :
    Module.length A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) =
      Module.length A (N ⧸ LinearMap.range (x • (LinearMap.id : N →ₗ[A] N))) :=
  (scalarCokernelEquiv e x).length_eq

theorem cyclic_factor_kernel_length (I : Ideal A) (f x : A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id :
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) →ₗ[A]
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f}))))) =
    Module.length A (((I.colon {f}).colon {x}) ⧸
      (I.colon {f}).submoduleOf ((I.colon {f}).colon {x})) := by
  rw [scalar_kernel_length_eq (W22.cyclicFactorEquiv I f).symm x]
  exact kernel_length_eq_colon (I.colon {f}) x

theorem cyclic_factor_cokernel_length (I : Ideal A) (f x : A) :
    Module.length A
      ((↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) ⧸
        LinearMap.range (x • (LinearMap.id :
          (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) →ₗ[A]
          (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f}))))) =
      Module.length A (A ⧸ ((I.colon {f}) ⊔ Ideal.span {x})) := by
  rw [scalar_cokernel_length_eq (W22.cyclicFactorEquiv I f).symm x]
  exact cokernel_length_eq_cut (I.colon {f}) x

end PiExponentJets.W28.LocalIntersection

end OAI

end Source020_014

-- Source: OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionExactStep
section Source020_015


namespace OAI

namespace PiExponentJets.W28.LocalIntersection

variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]

theorem scalar_euler_cross_add (x : A)
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (hExact : Function.Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    Module.length A (M₂ ⧸ LinearMap.range (x • (LinearMap.id : M₂ →ₗ[A] M₂))) +
        Module.length A (LinearMap.ker (x • (LinearMap.id : M₁ →ₗ[A] M₁))) +
        Module.length A (LinearMap.ker (x • (LinearMap.id : M₃ →ₗ[A] M₃))) =
      Module.length A (LinearMap.ker (x • (LinearMap.id : M₂ →ₗ[A] M₂))) +
        Module.length A (M₁ ⧸ LinearMap.range (x • (LinearMap.id : M₁ →ₗ[A] M₁))) +
        Module.length A (M₃ ⧸ LinearMap.range (x • (LinearMap.id : M₃ →ₗ[A] M₃))) := by
  apply EndomorphismEuler.endomorphism_euler_cross_add
    (x • LinearMap.id) (x • LinearMap.id) (x • LinearMap.id) f g hExact
  · ext m
    exact map_smul f x m
  · ext m
    exact map_smul g x m
  · exact hf
  · exact hg

theorem cyclic_ideal_step_cross_add (I : Ideal A) (f x : A) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) +
        Module.length A (((I.colon {f}).colon {x}) ⧸
          (I.colon {f}).submoduleOf ((I.colon {f}).colon {x})) +
        Module.length A (((I ⊔ Ideal.span {f}).colon {x}) ⧸
          (I ⊔ Ideal.span {f}).submoduleOf ((I ⊔ Ideal.span {f}).colon {x})) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) +
        Module.length A (A ⧸ ((I.colon {f}) ⊔ Ideal.span {x})) +
        Module.length A (A ⧸ ((I ⊔ Ideal.span {f}) ⊔ Ideal.span {x})) := by
  let J : Ideal A := I ⊔ Ideal.span {f}
  let T : Submodule A (A ⧸ I) := Submodule.map I.mkQ J
  let eT : (A ⧸ I.colon {f}) ≃ₗ[A] T :=
    (W22.cyclicFactorEquiv I f).trans (W22.subquotientEquivImage I J)
  let eQ : ((A ⧸ I) ⧸ T) ≃ₗ[A] (A ⧸ J) :=
    Submodule.quotientQuotientEquivQuotient I J le_sup_left
  have h := scalar_euler_cross_add x T.subtype T.mkQ
    (LinearMap.exact_subtype_mkQ T) (Submodule.subtype_injective T)
    (Submodule.mkQ_surjective T)
  rw [scalar_kernel_length_eq eT.symm x, scalar_kernel_length_eq eQ x,
    scalar_cokernel_length_eq eT.symm x, scalar_cokernel_length_eq eQ x] at h
  change Module.length A ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) +
      Module.length A (LinearMap.ker (quotientMul (I.colon {f}) x)) +
      Module.length A (LinearMap.ker (quotientMul J x)) =
    Module.length A (LinearMap.ker (quotientMul I x)) +
      Module.length A ((A ⧸ I.colon {f}) ⧸ LinearMap.range (quotientMul (I.colon {f}) x)) +
      Module.length A ((A ⧸ J) ⧸ LinearMap.range (quotientMul J x)) at h
  simpa -congrConsts only [cokernel_length_eq_cut, kernel_length_eq_colon, J] using h

end PiExponentJets.W28.LocalIntersection

end OAI

end Source020_015

end OpenProofs.Lib.PiExponentImported
