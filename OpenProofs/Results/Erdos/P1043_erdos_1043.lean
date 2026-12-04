import FormalConjectures.ErdosProblems.«1043»
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `Erdos1043.erdos_1043`

Upstream: `Erdos1043.erdos_1043` (category research solved), `FormalConjectures/ErdosProblems/1043.lean` line 59.
Proof idea: Take the monic degree-3 polynomial `f(z) = z^3 - 1`. Its sublevel set `E = {z : ‖z^3 - 1‖ ≤ 1}` is star-shaped about `0` (hence path-connected) and invariant under complex conjugation and multiplication by the cube root of unity `ω = -1/2 + (√3/2)i`. Moreover, `z₁ = 2^(1/3)` and `z₂ = -2^(-1/3)(1 + i)` both lie in `E` (`z₁^3 - 1 = 1` and `z₂^3 - 1 = -i`). For any unit vector `u ∈ ℂ`, multiplying by `±ω^k` and optionally conjugating reduces `u` to a unit vector `v` with `v.re ≥ √3/2` and `0 ≤ v.im ≤ 1/2`. Along `v`, `v.re ≥ 1 - (3/10) v.im` gives `⟪v, z₁⟫ - ⟪v, z₂⟫ = (2^(1/3) + 2^(-1/3)) v.re + 2^(-1/3) v.im ≥ 41/20 > 2`. Pulling `z₁, z₂` back by the symmetries yields `w₁, w₂ ∈ E` with `|⟪u, w₁⟫ - ⟪u, w₂⟫| ≥ 41/20`. Because `E` is connected, the orthogonal projection of `E` onto `ℝ ∙ u` contains an isometric copy of a closed interval of length `≥ 41/20`, whose 1-dimensional Lebesgue measure exceeds `2`.
-/

open MeasureTheory Polynomial
open Erdos1043

namespace OpenProofs.Erdos1043

private noncomputable def p1043Poly : ℂ[X] := X ^ 3 - 1

private noncomputable def p1043Omega : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩

private lemma p1043Omega_pow_three : p1043Omega ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, p1043Omega, Complex.mul_re, Complex.mul_im,
      Complex.one_re]
    nlinarith [hsq]
  · simp only [pow_succ, pow_zero, one_mul, p1043Omega, Complex.mul_re, Complex.mul_im,
      Complex.one_im]
    linear_combination -(Real.sqrt 3 / 8) * hsq

private lemma p1043Omega_norm : ‖p1043Omega‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : ‖p1043Omega‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [p1043Omega]
    nlinarith [hsq]
  nlinarith [norm_nonneg p1043Omega]

private lemma p1043_levelSet_connected : IsConnected {z : ℂ | ‖p1043Poly.eval z‖ ≤ 1} := by
  let E : Set ℂ := {z : ℂ | ‖p1043Poly.eval z‖ ≤ 1}
  have h0 : (0 : ℂ) ∈ E := by
    simp [E, p1043Poly]
  have hpc : IsPathConnected E := by
    refine ⟨0, h0, fun z hz => ?_⟩
    refine ⟨⟨⟨fun t : unitInterval => (t : ℝ) • z,
      continuous_subtype_val.smul continuous_const⟩, by simp, by simp⟩, fun t => ?_⟩
    change ‖p1043Poly.eval ((t : ℝ) • z)‖ ≤ 1
    simp only [p1043Poly, eval_sub, eval_pow, eval_X, eval_one, Complex.real_smul]
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have ht3_nn : (0 : ℝ) ≤ (t : ℝ) ^ 3 := pow_nonneg ht0 3
    have ht3_le : (t : ℝ) ^ 3 ≤ 1 := by
      calc (t : ℝ) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ ht0 ht1 3
        _ = 1 := one_pow 3
    have hz' : ‖z ^ 3 - 1‖ ≤ 1 := by simpa [E, p1043Poly] using hz
    have hdecomp : (((t : ℝ) : ℂ) * z) ^ 3 - 1 =
        (((t : ℝ) ^ 3 : ℝ) : ℂ) * (z ^ 3 - 1) + ((((t : ℝ) ^ 3 - 1 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hdecomp]
    calc ‖(((t : ℝ) ^ 3 : ℝ) : ℂ) * (z ^ 3 - 1) + ((((t : ℝ) ^ 3 - 1 : ℝ) : ℂ))‖
        ≤ ‖(((t : ℝ) ^ 3 : ℝ) : ℂ) * (z ^ 3 - 1)‖ + ‖((((t : ℝ) ^ 3 - 1 : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = (t : ℝ) ^ 3 * ‖z ^ 3 - 1‖ + (1 - (t : ℝ) ^ 3) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht3_nn, Real.norm_of_nonpos (by linarith)]
          ring
      _ ≤ (t : ℝ) ^ 3 * 1 + (1 - (t : ℝ) ^ 3) := by nlinarith
      _ = 1 := by ring
  exact hpc.isConnected

private lemma p1043_symm_mul_omega {z : ℂ} (hz : ‖p1043Poly.eval z‖ ≤ 1) (k : ℕ) :
    ‖p1043Poly.eval (starRingEnd ℂ (p1043Omega ^ k) * z)‖ ≤ 1 := by
  simp only [p1043Poly, eval_sub, eval_pow, eval_X, eval_one] at hz ⊢
  have h1 : (starRingEnd ℂ (p1043Omega ^ k)) ^ 3 = 1 := by
    rw [← map_pow, ← pow_mul, mul_comm k 3, pow_mul, p1043Omega_pow_three, one_pow, map_one]
  rw [mul_pow, h1, one_mul]
  exact hz

private lemma p1043_symm_conj {z : ℂ} (hz : ‖p1043Poly.eval z‖ ≤ 1) :
    ‖p1043Poly.eval (starRingEnd ℂ z)‖ ≤ 1 := by
  simp only [p1043Poly, eval_sub, eval_pow, eval_X, eval_one] at hz ⊢
  have h1 : starRingEnd ℂ z ^ 3 - 1 = starRingEnd ℂ (z ^ 3 - 1) := by
    simp
  rw [h1, Complex.norm_conj]
  exact hz

private lemma p1043_rotate_to_sector {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ (s : ℝ) (k : ℕ), (s = 1 ∨ s = -1) ∧
      Real.sqrt 3 / 2 ≤ ((s : ℂ) * p1043Omega ^ k * u).re := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hre : Real.sqrt 3 / 2 ≤ |u.re|
  · rcases le_or_gt 0 u.re with hge | hlt
    · refine ⟨1, 0, Or.inl rfl, ?_⟩
      simpa [abs_of_nonneg hge] using hre
    · refine ⟨-1, 0, Or.inr rfl, ?_⟩
      simpa [abs_of_neg hlt] using hre
  · push Not at hre
    have hre_sq : u.re ^ 2 < 3 / 4 := by
      have h1 : |u.re| ^ 2 < (Real.sqrt 3 / 2) ^ 2 :=
        pow_lt_pow_left₀ hre (abs_nonneg _) (by decide)
      rw [sq_abs] at h1
      nlinarith [hsq3]
    have him_sq : 1 / 4 < u.im ^ 2 := by linarith
    have him_abs : 1 / 2 < |u.im| := by
      by_contra hle
      push Not at hle
      have : |u.im| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs] at this
      linarith
    have hcomb_sq : (3 / 4 : ℝ) ≤ (1 / 2 * |u.re| + Real.sqrt 3 / 2 * |u.im|) ^ 2 := by
      have hdiff : (1 / 2 * |u.re| + Real.sqrt 3 / 2 * |u.im|) ^ 2 - 3 / 4 * (|u.re| ^ 2 + |u.im| ^ 2) =
          1 / 2 * |u.re| * (Real.sqrt 3 * |u.im| - |u.re|) := by
        nlinarith [hsq3]
      have hpos_f : 0 ≤ Real.sqrt 3 * |u.im| - |u.re| := by nlinarith
      have hsum : |u.re| ^ 2 + |u.im| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hu2
      nlinarith [abs_nonneg u.re]
    have hcomb : Real.sqrt 3 / 2 ≤ 1 / 2 * |u.re| + Real.sqrt 3 / 2 * |u.im| := by
      have hpos : 0 ≤ 1 / 2 * |u.re| + Real.sqrt 3 / 2 * |u.im| := by positivity
      have hsq_le : (Real.sqrt 3 / 2) ^ 2 ≤ (1 / 2 * |u.re| + Real.sqrt 3 / 2 * |u.im|) ^ 2 := by
        nlinarith [hsq3, hcomb_sq]
      nlinarith
    have hω1 : (p1043Omega ^ 1 * u).re = -(1 / 2) * u.re - Real.sqrt 3 / 2 * u.im := by
      simp [p1043Omega, Complex.mul_re]
    have hω2 : (p1043Omega ^ 2 * u).re = -(1 / 2) * u.re + Real.sqrt 3 / 2 * u.im := by
      simp only [sq, p1043Omega, Complex.mul_re, Complex.mul_im]
      linear_combination -(u.re / 4) * hsq3
    rcases le_or_gt 0 u.re with hrx | hrx <;> rcases le_or_gt 0 u.im with hiy | hiy
    · refine ⟨-1, 1, Or.inr rfl, ?_⟩
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, Complex.neg_re, hω1]
      rw [abs_of_nonneg hrx, abs_of_nonneg hiy] at hcomb
      linarith
    · refine ⟨-1, 2, Or.inr rfl, ?_⟩
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, Complex.neg_re, hω2]
      rw [abs_of_nonneg hrx, abs_of_neg hiy] at hcomb
      linarith
    · refine ⟨1, 2, Or.inl rfl, ?_⟩
      simp only [Complex.ofReal_one, one_mul, hω2]
      rw [abs_of_neg hrx, abs_of_nonneg hiy] at hcomb
      linarith
    · refine ⟨1, 1, Or.inl rfl, ?_⟩
      simp only [Complex.ofReal_one, one_mul, hω1]
      rw [abs_of_neg hrx, abs_of_neg hiy] at hcomb
      linarith

private lemma p1043_exists_wide_pair {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ w₁ w₂ : ℂ, ‖p1043Poly.eval w₁‖ ≤ 1 ∧ ‖p1043Poly.eval w₂‖ ≤ 1 ∧
      (41 / 20 : ℝ) ≤ |inner ℝ u w₁ - inner ℝ u w₂| := by
  obtain ⟨s, k, hs, hv₀_re⟩ := p1043_rotate_to_sector hu
  let v₀ : ℂ := (s : ℂ) * p1043Omega ^ k * u
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hs_abs : |s| = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    simp [v₀, hs_abs, p1043Omega_norm, hu]
  let a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_cube : a ^ 3 = 2 := by
    unfold a
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have ha_gt : (5 / 4 : ℝ) < a := by
    by_contra hle
    push Not at hle
    have h3 : a ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt ha_pos) hle 3
    rw [ha_cube] at h3
    norm_num at h3
  have ha_lt : a < (4 / 3 : ℝ) := by
    by_contra hge
    push Not at hge
    have h3 : (4 / 3 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    rw [ha_cube] at h3
    norm_num at h3
  have hainv_gt : (3 / 4 : ℝ) < a⁻¹ := by
    rw [← one_div, lt_div_iff₀ ha_pos]
    linarith
  have hasum_gt : (41 / 20 : ℝ) < a + a⁻¹ := by
    have hmul : (41 / 20 : ℝ) * a < a * a + 1 := by nlinarith
    have h1 : (41 / 20 : ℝ) < (a * a + 1) / a := (lt_div_iff₀ ha_pos).mpr hmul
    have h2 : (a * a + 1) / a = a + a⁻¹ := by field_simp
    linarith
  let z₁ : ℂ := (a : ℂ)
  let z₂ : ℂ := -((a⁻¹ : ℝ) : ℂ) * (1 + Complex.I)
  have hz₁ : ‖p1043Poly.eval z₁‖ ≤ 1 := by
    simp only [p1043Poly, eval_sub, eval_pow, eval_X, eval_one, z₁]
    rw [← Complex.ofReal_pow, ha_cube]
    norm_num
  have hz₂ : ‖p1043Poly.eval z₂‖ ≤ 1 := by
    simp only [p1043Poly, eval_sub, eval_pow, eval_X, eval_one, z₂]
    have h1I : (1 + Complex.I) ^ 3 = -2 + 2 * Complex.I := by
      apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num
    have hainv3 : (a⁻¹ : ℝ) ^ 3 = 1 / 2 := by
      rw [inv_pow, ha_cube, one_div]
    have hval : (-((a⁻¹ : ℝ) : ℂ) * (1 + Complex.I)) ^ 3 - 1 = -Complex.I := by
      rw [mul_pow, neg_pow, h1I, ← Complex.ofReal_pow, hainv3]
      push_cast
      ring
    rw [hval, norm_neg, Complex.norm_I]
  have hbound : ∀ v : ℂ, ‖v‖ = 1 → Real.sqrt 3 / 2 ≤ v.re → 0 ≤ v.im →
      (41 / 20 : ℝ) ≤ inner ℝ v z₁ - inner ℝ v z₂ := by
    intro v hv hvre hvim
    have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hv
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hre_pos : 0 ≤ v.re := le_trans (by positivity) hvre
    have him_le : v.im ≤ 1 / 2 := by
      have hre2 : (3 / 4 : ℝ) ≤ v.re ^ 2 := by
        have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ v.re ^ 2 := pow_le_pow_left₀ (by positivity) hvre 2
        nlinarith [hsq3]
      nlinarith
    have hsec : 1 - (3 / 10 : ℝ) * v.im ≤ v.re := by
      have h1 : (1 - (3 / 10 : ℝ) * v.im) ^ 2 ≤ v.re ^ 2 := by nlinarith
      nlinarith
    have hinner : inner ℝ v z₁ - inner ℝ v z₂ = (a + a⁻¹) * v.re + a⁻¹ * v.im := by
      simp only [Complex.inner, z₁, z₂, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
    rw [hinner]
    nlinarith
  have hpull : ∀ (z : ℂ), inner ℝ v₀ z = s * inner ℝ u (starRingEnd ℂ (p1043Omega ^ k) * z) := by
    intro z
    have hmul_eq : z * starRingEnd ℂ v₀ =
        (s : ℂ) * ((starRingEnd ℂ (p1043Omega ^ k) * z) * starRingEnd ℂ u) := by
      simp only [v₀, map_mul, Complex.conj_ofReal]
      ring
    simp only [Complex.inner, hmul_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  by_cases him : 0 ≤ v₀.im
  · refine ⟨starRingEnd ℂ (p1043Omega ^ k) * z₁, starRingEnd ℂ (p1043Omega ^ k) * z₂,
      p1043_symm_mul_omega hz₁ k, p1043_symm_mul_omega hz₂ k, ?_⟩
    have hge := hbound v₀ hv₀_norm hv₀_re him
    have hdiff : inner ℝ v₀ z₁ - inner ℝ v₀ z₂ =
        s * (inner ℝ u (starRingEnd ℂ (p1043Omega ^ k) * z₁) -
          inner ℝ u (starRingEnd ℂ (p1043Omega ^ k) * z₂)) := by
      rw [hpull z₁, hpull z₂]; ring
    rw [hdiff] at hge
    rcases hs with rfl | rfl
    · rw [one_mul] at hge
      exact le_trans hge (le_abs_self _)
    · rw [neg_one_mul] at hge
      exact le_trans hge (neg_le_abs _)
  · push Not at him
    let v : ℂ := starRingEnd ℂ v₀
    have hv_norm : ‖v‖ = 1 := by simp [v, hv₀_norm]
    have hv_re : Real.sqrt 3 / 2 ≤ v.re := by
      change Real.sqrt 3 / 2 ≤ (starRingEnd ℂ v₀).re
      rw [Complex.conj_re]
      exact hv₀_re
    have hv_im : 0 ≤ v.im := by simp [v]; linarith
    have hge := hbound v hv_norm hv_re hv_im
    have hconj_inner : ∀ z : ℂ, inner ℝ v z = inner ℝ v₀ (starRingEnd ℂ z) := by
      intro z
      simp only [v, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    refine ⟨starRingEnd ℂ (p1043Omega ^ k) * starRingEnd ℂ z₁,
      starRingEnd ℂ (p1043Omega ^ k) * starRingEnd ℂ z₂,
      p1043_symm_mul_omega (p1043_symm_conj hz₁) k,
      p1043_symm_mul_omega (p1043_symm_conj hz₂) k, ?_⟩
    have hdiff : inner ℝ v z₁ - inner ℝ v z₂ =
        s * (inner ℝ u (starRingEnd ℂ (p1043Omega ^ k) * starRingEnd ℂ z₁) -
          inner ℝ u (starRingEnd ℂ (p1043Omega ^ k) * starRingEnd ℂ z₂)) := by
      rw [hconj_inner z₁, hconj_inner z₂, hpull (starRingEnd ℂ z₁), hpull (starRingEnd ℂ z₂)]
      ring
    rw [hdiff] at hge
    rcases hs with rfl | rfl
    · rw [one_mul] at hge
      exact le_trans hge (le_abs_self _)
    · rw [neg_one_mul] at hge
      exact le_trans hge (neg_le_abs _)

theorem erdos_1043 :
    ¬ ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
      ∃ (u : ℂ), ‖u‖ = 1 ∧
      volume ((ℝ ∙ u).orthogonalProjectionOnto '' levelSet f) ≤ 2 := by
  intro hall
  have hmonic : p1043Poly.Monic := by
    have : p1043Poly = X ^ 3 - C 1 := by simp [p1043Poly]
    rw [this]
    exact Polynomial.monic_X_pow_sub_C 1 (by decide)
  have hdeg : p1043Poly.degree ≥ 1 := by
    have : p1043Poly = X ^ 3 - C 1 := by simp [p1043Poly]
    rw [this, Polynomial.degree_X_pow_sub_C (by decide : 0 < 3) (1 : ℂ)]
    decide
  obtain ⟨u, hu, hvol⟩ := hall p1043Poly hmonic hdeg
  change volume ((ℝ ∙ u).orthogonalProjectionOnto '' {z : ℂ | ‖p1043Poly.eval z‖ ≤ 1}) ≤ 2 at hvol
  let E : Set ℂ := {z : ℂ | ‖p1043Poly.eval z‖ ≤ 1}
  obtain ⟨w₁, w₂, hw₁, hw₂, hwide⟩ := p1043_exists_wide_pair hu
  let L : Submodule ℝ ℂ := ℝ ∙ u
  have huL : u ∈ L := Submodule.mem_span_singleton_self u
  let e : ℝ ≃ₗᵢ[ℝ] L :=
    { toFun := fun t => ⟨t • u, Submodule.smul_mem L t huL⟩
      invFun := fun x => inner ℝ u (x : ℂ)
      map_add' := fun a b => by ext; simp [add_smul]
      map_smul' := fun r a => by ext; simp [mul_smul]
      left_inv := fun t => by
        dsimp only
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hu]
        ring
      right_inv := fun ⟨x, hx⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        ext
        dsimp only
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hu]
        simp
      norm_map' := fun t => by
        change ‖t • u‖ = ‖t‖
        rw [norm_smul, hu, mul_one] }
  have he_proj : ∀ z : ℂ, L.orthogonalProjectionOnto z = e (inner ℝ u z) := by
    intro z
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change inner ℝ u (L.orthogonalProjectionOnto z : ℂ) = inner ℝ u z
    exact L.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, huL⟩ z
  let tlo : ℝ := min (inner ℝ u w₁) (inner ℝ u w₂)
  let thi : ℝ := max (inner ℝ u w₁) (inner ℝ u w₂)
  have hlen : (41 / 20 : ℝ) ≤ thi - tlo := by
    have h1 : thi - tlo = |inner ℝ u w₁ - inner ℝ u w₂| := by
      dsimp only [thi, tlo]
      rcases le_total (inner ℝ u w₁) (inner ℝ u w₂) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
    linarith
  have hproj_cont : Continuous (fun z : ℂ => inner ℝ u z) :=
    continuous_const.inner continuous_id
  have himg_conn : IsPreconnected ((fun z : ℂ => inner ℝ u z) '' E) :=
    p1043_levelSet_connected.isPreconnected.image _ hproj_cont.continuousOn
  have htlo_mem : tlo ∈ (fun z : ℂ => inner ℝ u z) '' E := by
    dsimp only [tlo]
    rcases min_cases (inner ℝ u w₁) (inner ℝ u w₂) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact ⟨w₁, hw₁, rfl⟩
    · rw [h]; exact ⟨w₂, hw₂, rfl⟩
  have hthi_mem : thi ∈ (fun z : ℂ => inner ℝ u z) '' E := by
    dsimp only [thi]
    rcases max_cases (inner ℝ u w₁) (inner ℝ u w₂) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact ⟨w₁, hw₁, rfl⟩
    · rw [h]; exact ⟨w₂, hw₂, rfl⟩
  have hIcc_sub : Set.Icc tlo thi ⊆ (fun z : ℂ => inner ℝ u z) '' E :=
    himg_conn.ordConnected.out htlo_mem hthi_mem
  have heIcc_sub : e '' Set.Icc tlo thi ⊆ L.orthogonalProjectionOnto '' E := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hzE, rfl⟩ := hIcc_sub ht
    exact ⟨z, hzE, he_proj z⟩
  have hvol_Icc : volume (e '' Set.Icc tlo thi) = ENNReal.ofReal (thi - tlo) := by
    have hpre : e '' Set.Icc tlo thi = e.symm ⁻¹' Set.Icc tlo thi :=
      e.toEquiv.image_eq_preimage_symm (Set.Icc tlo thi)
    rw [hpre, e.symm.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
  have hge_vol : ENNReal.ofReal (41 / 20) ≤ volume (L.orthogonalProjectionOnto '' E) := by
    calc ENNReal.ofReal (41 / 20)
        ≤ ENNReal.ofReal (thi - tlo) := ENNReal.ofReal_le_ofReal hlen
      _ = volume (e '' Set.Icc tlo thi) := hvol_Icc.symm
      _ ≤ volume (L.orthogonalProjectionOnto '' E) := measure_mono heIcc_sub
  have hlt2 : (2 : ENNReal) < ENNReal.ofReal (41 / 20) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hle2 : ENNReal.ofReal (41 / 20) ≤ 2 := le_trans hge_vol hvol
  exact not_lt_of_ge hle2 hlt2

end OpenProofs.Erdos1043
