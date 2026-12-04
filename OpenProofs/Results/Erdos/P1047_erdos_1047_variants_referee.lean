import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `Erdos1047.erdos_1047.variants.referee`

Upstream: `Erdos1047.erdos_1047.variants.referee` (category research solved), `FormalConjectures/ErdosProblems/1047.lean` line 115.
Proof idea: Let `f(z) = z (z^5 - 1)`, `ρ = 6^(-1/5)`, and `c = 5 · 6^(-6/5) = (5/6) ρ`. Define six pairwise disjoint open regions: the open disk `O_0 = {‖z‖ < ρ}` around `0` and the five open Voronoi sectors `O_{k+1} = {‖z‖ > ρ ∧ ∀ j ≠ k, ‖z - ζ_k‖ < ‖z - ζ_j‖}` around the fifth roots of unity `ζ_k = exp(2πik/5)`. Any point `z` with `‖f(z)‖ < c` cannot lie on the circle `‖z‖ = ρ` (where `‖f(z)‖ ≥ ρ(1 - ρ^5) = c`) nor on the Voronoi boundaries outside the circle (where `z^5 = -‖z‖^5`, giving `‖f(z)‖ = ‖z‖(‖z‖^5 + 1) ≥ (7/6)ρ > c`). Thus for any `0 < t ≤ c`, the open strict sublevel set `{‖f(z)‖ < t}` is covered by the six disjoint open sets `O_0, ..., O_5`. By the maximum modulus principle applied to `1 / f` on each bounded open connected component `U` of `{‖f(z)‖ < t}`, every component contains a root of `f`; since each `O_i` contains a unique root of `f`, the connected components of `{‖f(z)‖ < t}` are precisely `{‖f(z)‖ < t} ∩ O_i` (`i : Fin 6`), giving `6` components. Finally, the points `z₁ = 69/100` and `z₂ = (69/100) ζ_1` both lie in `{‖f(z)‖ < c} ∩ O_0`, whereas their midpoint `m = (69/100) cos(π/5) exp(iπ/5)` satisfies `‖f(m)‖ > 0.588 > c`, so the component containing `0` is not convex.
-/

open Polynomial Finset
open Erdos1047

namespace OpenProofs.Erdos1047

noncomputable def refPoly : ℂ[X] := X * (X ^ 5 - 1)

noncomputable def refRho : ℝ := (6 : ℝ) ^ (-(1 : ℝ) / 5)

noncomputable def refC : ℝ := 5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)

noncomputable def refZeta (k : Fin 5) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 5)

noncomputable def refRoot : Fin 6 → ℂ :=
  Fin.cons 0 refZeta

def refRegion : Fin 6 → Set ℂ :=
  Fin.cons {z : ℂ | ‖z‖ < refRho} fun k =>
    {z : ℂ | refRho < ‖z‖ ∧ ∀ j : Fin 5, j ≠ k → ‖z - refZeta k‖ < ‖z - refZeta j‖}

lemma refRho_pos : 0 < refRho := Real.rpow_pos_of_pos (by norm_num) _

lemma refRho_pow_five : refRho ^ 5 = 1 / 6 := by
  unfold refRho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  have h : -(1 : ℝ) / 5 * (5 : ℕ) = -1 := by norm_num
  rw [h, Real.rpow_neg_one, one_div]

lemma refC_eq : refC = (5 / 6 : ℝ) * refRho := by
  unfold refC refRho
  have hexp : -(6 : ℝ) / 5 = (-1 : ℝ) + (-(1 : ℝ) / 5) := by norm_num
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_neg_one]
  ring

lemma refC_pos : 0 < refC := by
  rw [refC_eq]
  have := refRho_pos
  positivity

lemma refC_pow_five : refC ^ 5 = 3125 / 46656 := by
  rw [refC_eq, mul_pow, refRho_pow_five]
  norm_num

lemma refZeta_norm (k : Fin 5) : ‖refZeta k‖ = 1 := by
  unfold refZeta
  have hre : (2 * Real.pi * Complex.I * (k : ℂ) / 5).re = 0 := by
    have h : 2 * Real.pi * Complex.I * (k : ℂ) / 5 =
        (((2 * Real.pi * (k.val : ℝ) / 5) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma refZeta_pow_five (k : Fin 5) : refZeta k ^ 5 = 1 := by
  unfold refZeta
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / 5) =
      (k.val : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

lemma refZeta_injective : Function.Injective refZeta := by
  intro k₁ k₂ h
  unfold refZeta at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt Real.pi_pos))
      Complex.I_ne_zero
  have hmul : (2 * Real.pi * Complex.I) * ((k₁ : ℂ) - (k₂ : ℂ) - 5 * (m : ℂ)) = 0 := by
    have h5 := congrArg ((5 : ℂ) * ·) hm
    linear_combination h5
  have hzero : (k₁ : ℂ) - (k₂ : ℂ) - 5 * (m : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left h2pi_ne
  have hre := congrArg Complex.re hzero
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, sub_zero, Complex.zero_re] at hre
  have hint : (k₁.val : ℤ) - (k₂.val : ℤ) = 5 * m := by
    have hr : ((k₁.val : ℤ) - (k₂.val : ℤ) : ℝ) = ((5 * m : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  have hk1 := k₁.isLt
  have hk2 := k₂.isLt
  exact Fin.ext (by omega)

lemma refRoot_injective : Function.Injective refRoot := by
  intro i₁ i₂
  refine Fin.cases ?_ (fun k₁ => ?_) i₁
  · refine Fin.cases (fun _ => rfl) (fun k₂ h0 => ?_) i₂
    exfalso
    have hnorm := congrArg norm h0
    simp only [refRoot, Fin.cons_zero, Fin.cons_succ, norm_zero, refZeta_norm] at hnorm
    norm_num at hnorm
  · refine Fin.cases (fun h0 => ?_) (fun k₂ hk => ?_) i₂
    · exfalso
      have hnorm := congrArg norm h0
      simp only [refRoot, Fin.cons_zero, Fin.cons_succ, norm_zero, refZeta_norm] at hnorm
      norm_num at hnorm
    · simp only [refRoot, Fin.cons_succ] at hk
      exact congrArg Fin.succ (refZeta_injective hk)

lemma refPoly_eval (z : ℂ) : refPoly.eval z = z * (z ^ 5 - 1) := by
  simp [refPoly]

lemma refPoly_eval_eq_zero_iff (z : ℂ) : refPoly.eval z = 0 ↔ ∃ i : Fin 6, z = refRoot i := by
  rw [refPoly_eval, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | hpow)
    · exact ⟨0, rfl⟩
    · have hnorm : ‖z‖ = 1 := by
        have h1 : ‖z‖ ^ 5 = 1 := by rw [← norm_pow, hpow, norm_one]
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖z‖ ^ 5 < 1 := by
            calc ‖z‖ ^ 5 ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one hnn (le_of_lt hlt) (by decide)
              _ < 1 := by simpa using hlt
          linarith
        · have : 1 < ‖z‖ ^ 5 := one_lt_pow₀ hgt (by decide)
          linarith
      have hz_exp : z = Complex.exp (z.arg * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I z
        rw [hnorm, Complex.ofReal_one, one_mul] at h
        exact h.symm
      have hexp1 : Complex.exp (((5 : ℕ) : ℂ) * (z.arg * Complex.I)) = 1 := by
        rw [Complex.exp_nat_mul, ← hz_exp, hpow]
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨m, hm⟩ := hexp1
      have him := congrArg Complex.im hm
      simp only [Nat.cast_ofNat, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, mul_zero, mul_one, zero_mul, add_zero, sub_zero] at him
      have hmod_nn : 0 ≤ m % 5 := Int.emod_nonneg m (by decide)
      have hmod_lt : m % 5 < 5 := Int.emod_lt_of_pos m (by decide)
      let k : Fin 5 := ⟨(m % 5).toNat, by omega⟩
      let q : ℤ := m / 5
      have hmq : m = (k.val : ℤ) + 5 * q := by
        have hdiv := Int.emod_add_mul_ediv m 5
        have hk : (k.val : ℤ) = m % 5 := Int.toNat_of_nonneg hmod_nn
        linarith
      refine ⟨k.succ, ?_⟩
      simp only [refRoot, Fin.cons_succ, refZeta]
      rw [hz_exp]
      have harg : (z.arg : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (k : ℂ) / 5 + (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hz_r : z.arg = (m : ℝ) * (2 * Real.pi) / 5 := by linarith
        have hmq_c : (m : ℂ) = (k : ℂ) + 5 * (q : ℂ) := by exact_mod_cast hmq
        rw [hz_r]
        push_cast
        rw [hmq_c]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · left; rfl
    · right; exact refZeta_pow_five k

lemma refRegion_isOpen (i : Fin 6) : IsOpen (refRegion i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact isOpen_lt continuous_norm continuous_const
  · simp only [refRegion, Fin.cons_succ]
    have h1 : IsOpen {z : ℂ | refRho < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen (⋂ j ∈ (Finset.univ.erase k : Finset (Fin 5)),
        {z : ℂ | ‖z - refZeta k‖ < ‖z - refZeta j‖}) :=
      isOpen_biInter_finset fun j _ =>
        isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
          (continuous_norm.comp (continuous_id.sub continuous_const))
    have heq : {z : ℂ | refRho < ‖z‖ ∧ ∀ j : Fin 5, j ≠ k → ‖z - refZeta k‖ < ‖z - refZeta j‖} =
        {z : ℂ | refRho < ‖z‖} ∩
          ⋂ j ∈ (Finset.univ.erase k : Finset (Fin 5)),
            {z : ℂ | ‖z - refZeta k‖ < ‖z - refZeta j‖} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase,
        Finset.mem_univ, and_true]
    rw [heq]
    exact h1.inter h2

lemma refRegion_pairwise_disjoint :
    Set.Pairwise (Set.univ : Set (Fin 6)) (fun i j => Disjoint (refRegion i) (refRegion j)) := by
  intro i _ j _
  dsimp only
  refine Fin.cases ?_ (fun k₁ => ?_) i
  · refine Fin.cases (fun h => absurd rfl h) (fun k₂ _ => ?_) j
    rw [Set.disjoint_left]
    intro z hzi hzj
    simp only [refRegion, Fin.cons_zero, Fin.cons_succ, Set.mem_ofPred_eq] at hzi hzj
    linarith [hzj.1]
  · refine Fin.cases (fun _ => ?_) (fun k₂ hne => ?_) j
    · rw [Set.disjoint_left]
      intro z hzi hzj
      simp only [refRegion, Fin.cons_zero, Fin.cons_succ, Set.mem_ofPred_eq] at hzi hzj
      linarith [hzi.1]
    · rw [Set.disjoint_left]
      intro z hzi hzj
      simp only [refRegion, Fin.cons_succ, Set.mem_ofPred_eq] at hzi hzj
      have hk : k₁ ≠ k₂ := fun h => hne (congrArg Fin.succ h)
      have h1 := hzi.2 k₂ hk.symm
      have h2 := hzj.2 k₁ hk
      linarith

lemma refRoot_mem_refRegion (i : Fin 6) : refRoot i ∈ refRegion i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [refRoot, refRegion, Fin.cons_zero, Set.mem_ofPred_eq, norm_zero]
    exact refRho_pos
  · simp only [refRoot, refRegion, Fin.cons_succ, Set.mem_ofPred_eq, refZeta_norm]
    refine ⟨?_, fun j hjk => ?_⟩
    · by_contra hle
      push Not at hle
      have h5 : (1 : ℝ) ≤ refRho ^ 5 := by
        calc (1 : ℝ) = 1 ^ 5 := by norm_num
          _ ≤ refRho ^ 5 := pow_le_pow_left₀ (by norm_num) hle 5
      rw [refRho_pow_five] at h5
      norm_num at h5
    · rw [sub_self, norm_zero]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hjk (refZeta_injective h.symm))

private lemma refZeta_mul_conj (k j : Fin 5) :
    refZeta j / refZeta k = refZeta (j - k) := by
  unfold refZeta
  rw [← Complex.exp_sub]
  have hmod : ((j - k : Fin 5).val : ℤ) = (j.val : ℤ) - (k.val : ℤ) +
      (if k.val ≤ j.val then 0 else 5) := by
    have hsum : ((j - k : Fin 5).val + k.val) % 5 = j.val := by
      rw [← Fin.val_add, sub_add_cancel]
    have hjk_lt := (j - k : Fin 5).isLt
    have hj_lt := j.isLt
    have hk_lt := k.isLt
    split_ifs with hkj <;> omega
  let q : ℤ := if k.val ≤ j.val then 0 else 1
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) / 5 - 2 * Real.pi * Complex.I * (k : ℂ) / 5 =
      2 * Real.pi * Complex.I * ((j - k : Fin 5) : ℂ) / 5 - (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : (((j - k : Fin 5).val : ℤ) : ℂ) =
        (j.val : ℂ) - (k.val : ℂ) + 5 * (q : ℂ) := by
      have : ((j - k : Fin 5).val : ℤ) = (j.val : ℤ) - (k.val : ℤ) + 5 * q := by
        dsimp [q]; split_ifs at hmod ⊢ <;> omega
      exact_mod_cast this
    have hjk_c : (((j - k : Fin 5) : ℂ)) = (j : ℂ) - (k : ℂ) + 5 * (q : ℂ) := by
      simpa using hcast
    rw [hjk_c]
    ring
  rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

lemma ref_mem_iUnion_refRegion_of_lt {z : ℂ} (hz : ‖refPoly.eval z‖ < refC) :
    ∃ i : Fin 6, z ∈ refRegion i := by
  rw [refPoly_eval, norm_mul] at hz
  by_cases hlt : ‖z‖ < refRho
  · exact ⟨0, hlt⟩
  push Not at hlt
  have hgt : refRho < ‖z‖ := by
    refine lt_of_le_of_ne hlt fun heq => ?_
    have htri : 1 - ‖z ^ 5‖ ≤ ‖z ^ 5 - 1‖ := by
      have h1 := norm_sub_le (z ^ 5) (z ^ 5 - 1)
      rw [sub_sub_cancel, norm_one] at h1
      linarith
    rw [norm_pow, ← heq, refRho_pow_five] at htri
    have hge : refC ≤ ‖z‖ * ‖z ^ 5 - 1‖ := by
      rw [refC_eq, ← heq]
      have hpos := refRho_pos
      nlinarith
    linarith
  -- Pick `k : Fin 5` minimizing `‖z - refZeta k‖`.
  obtain ⟨k, _, hk_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin 5 => ‖z - refZeta i‖) ⟨0, Finset.mem_univ _⟩
  by_cases huniq : ∀ j : Fin 5, j ≠ k → ‖z - refZeta k‖ < ‖z - refZeta j‖
  · exact ⟨k.succ, hgt, huniq⟩
  exfalso
  push Not at huniq
  obtain ⟨j, hjk, hle⟩ := huniq
  have heq_dist : ‖z - refZeta k‖ = ‖z - refZeta j‖ :=
    le_antisymm (hk_min j (Finset.mem_univ j)) hle
  -- Rotate by `(refZeta k)⁻¹` so `w = z / refZeta k`, `w ^ 5 = z ^ 5`, `‖w‖ = ‖z‖`.
  let w : ℂ := z / refZeta k
  have hzk_norm : ‖refZeta k‖ = 1 := refZeta_norm k
  have hzk_ne : refZeta k ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_norm : ‖w‖ = ‖z‖ := by simp [w, hzk_norm]
  have hw_pow : w ^ 5 = z ^ 5 := by simp [w, div_pow, refZeta_pow_five]
  have hw_dist : ∀ i : Fin 5, ‖w - refZeta i‖ = ‖z - refZeta (i + k)‖ := by
    intro i
    have hdiv : refZeta (i + k) / refZeta k = refZeta i := by
      rw [refZeta_mul_conj]; simp
    have h1 : w - refZeta i = (z - refZeta (i + k)) / refZeta k := by
      simp only [w, ← hdiv, sub_div]
    rw [h1, norm_div, hzk_norm, div_one]
  -- Minimality of `i = 0` translates to maximality of `Re(w * conj (refZeta i))`.
  let φ : Fin 5 → ℝ := fun i => (w * star (refZeta i)).re
  have hdist_sq : ∀ i : Fin 5, ‖w - refZeta i‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * φ i := by
    intro i
    have h1 : ‖w - refZeta i‖ ^ 2 =
        (w.re - (refZeta i).re) ^ 2 + (w.im - (refZeta i).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : (refZeta i).re ^ 2 + (refZeta i).im ^ 2 = 1 := by
      have := congrArg (· ^ 2) (refZeta_norm i)
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    have h4 : φ i = w.re * (refZeta i).re + w.im * (refZeta i).im := by
      simp [φ, Complex.mul_re]
    linarith
  have hφ_max : ∀ i : Fin 5, φ i ≤ φ 0 := by
    intro i
    have hle_d : ‖w - refZeta 0‖ ≤ ‖w - refZeta i‖ := by
      rw [hw_dist 0, hw_dist i, zero_add]
      exact hk_min (i + k) (Finset.mem_univ _)
    have hle_sq : ‖w - refZeta 0‖ ^ 2 ≤ ‖w - refZeta i‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_d 2
    rw [hdist_sq 0, hdist_sq i] at hle_sq
    linarith
  let d : Fin 5 := j - k
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hjk
  have hφ_eq : φ d = φ 0 := by
    have h1 : ‖w - refZeta 0‖ = ‖w - refZeta d‖ := by
      rw [hw_dist 0, hw_dist d, zero_add]
      have hdk : d + k = j := sub_add_cancel j k
      rw [hdk]
      exact heq_dist
    have hsq := congrArg (· ^ 2) h1
    rw [hdist_sq 0, hdist_sq d] at hsq
    linarith
  -- Express `φ i` in terms of `α = π / 5`.
  let α : ℝ := Real.pi / 5
  have hα_def : α = Real.pi / 5 := rfl
  have hα_pos : 0 < α := by positivity
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα_def], by linarith [Real.pi_pos, hα_def]⟩
  have hsinα_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos, hα_def])
  have hcos2α_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα_def], by linarith [Real.pi_pos, hα_def]⟩
  have hsin2α_pos : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos, hα_def])
  have hcosα_gt : Real.cos (2 * α) < Real.cos α :=
    Real.strictAntiOn_cos ⟨le_of_lt hα_pos, by linarith [Real.pi_pos, hα_def]⟩
      ⟨by linarith, by linarith [Real.pi_pos, hα_def]⟩ (by linarith)
  have hcosα_lt1 : Real.cos α < 1 := by
    have := Real.cos_sq_add_sin_sq α
    nlinarith [sq_pos_of_pos hsinα_pos]
  have hcos2α_lt1 : Real.cos (2 * α) < 1 := by linarith
  have hzeta_re_im : ∀ i : Fin 5,
      (refZeta i).re = Real.cos (2 * (i.val : ℝ) * α) ∧
      (refZeta i).im = Real.sin (2 * (i.val : ℝ) * α) := by
    intro i
    unfold refZeta
    have harg : 2 * Real.pi * Complex.I * (i : ℂ) / 5 =
        ((2 * (i.val : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      simp only [α]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_add, neg_zero, and_self]
  have hφ_formula : ∀ i : Fin 5,
      φ i = w.re * Real.cos (2 * (i.val : ℝ) * α) + w.im * Real.sin (2 * (i.val : ℝ) * α) := by
    intro i
    have ⟨hre, him⟩ := hzeta_re_im i
    simp [φ, Complex.mul_re, hre, him]
  have hφ0 : φ 0 = w.re := by simp [hφ_formula 0]
  -- Useful trig reductions for multiples of `α = π / 5`.
  have hcos4 : Real.cos (4 * α) = -Real.cos α := by
    have : 4 * α = Real.pi - α := by simp only [α]; ring
    rw [this, Real.cos_pi_sub]
  have hsin4 : Real.sin (4 * α) = Real.sin α := by
    have : 4 * α = Real.pi - α := by simp only [α]; ring
    rw [this, Real.sin_pi_sub]
  have hcos6 : Real.cos (6 * α) = -Real.cos α := by
    have : 6 * α = α + Real.pi := by simp only [α]; ring
    rw [this, Real.cos_add_pi]
  have hsin6 : Real.sin (6 * α) = -Real.sin α := by
    have : 6 * α = α + Real.pi := by simp only [α]; ring
    rw [this, Real.sin_add_pi]
  have hcos8 : Real.cos (8 * α) = Real.cos (2 * α) := by
    have : 8 * α = 2 * Real.pi - 2 * α := by simp only [α]; ring
    rw [this, Real.cos_two_pi_sub]
  have hsin8 : Real.sin (8 * α) = -Real.sin (2 * α) := by
    have : 8 * α = 2 * Real.pi - 2 * α := by simp only [α]; ring
    rw [this, Real.sin_two_pi_sub]
  -- Show `z ^ 5 = -(‖z‖ ^ 5 : ℂ)` (or reach contradiction with `hφ_max`).
  have hz5_neg : z ^ 5 = -((‖z‖ ^ 5 : ℝ) : ℂ) := by
    rw [← hw_pow, ← hw_norm]
    have hcos2_def : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq α]; ring
    have hsin2_def : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
    have hφ1 := hφ_formula 1
    have hφ2 := hφ_formula 2
    have hφ3 := hφ_formula 3
    have hφ4 := hφ_formula 4
    simp only [Fin.val_one, Nat.cast_one, mul_one] at hφ1
    have h2v : (2 : Fin 5).val = 2 := rfl
    have h3v : (3 : Fin 5).val = 3 := rfl
    have h4v : (4 : Fin 5).val = 4 := rfl
    rw [h2v] at hφ2; norm_num at hφ2
    rw [h3v] at hφ3; norm_num at hφ3
    rw [h4v] at hφ4; norm_num at hφ4
    have hφ2' : φ 2 = -w.re * Real.cos α + w.im * Real.sin α := by
      rw [hφ2, hcos4, hsin4]; ring
    have hφ3' : φ 3 = -w.re * Real.cos α - w.im * Real.sin α := by
      rw [hφ3, hcos6, hsin6]; ring
    have hφ4' : φ 4 = w.re * Real.cos (2 * α) - w.im * Real.sin (2 * α) := by
      rw [hφ4, hcos8, hsin8]; ring
    have hmax1 : φ 1 ≤ w.re := hφ0 ▸ hφ_max 1
    have hmax2 : φ 2 ≤ w.re := hφ0 ▸ hφ_max 2
    have hmax3 : φ 3 ≤ w.re := hφ0 ▸ hφ_max 3
    have hmax4 : φ 4 ≤ w.re := hφ0 ▸ hφ_max 4
    have hw_ne0 : 0 < w.re ^ 2 + w.im ^ 2 := by
      have : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (by linarith only [hgt, hw_norm, refRho_pos])
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith only [this]
    have hexp_eval : ∀ (t : ℝ) (s : ℝ), s = 1 ∨ s = -1 → 0 < t →
        w = (t : ℂ) * Complex.exp ((s * α : ℝ) * Complex.I) →
        w ^ 5 = -((‖w‖ ^ 5 : ℝ) : ℂ) := by
      intro t s hs ht hw_eq
      have hwn : ‖w‖ = t := by
        rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hwn, hw_eq, mul_pow, ← Complex.exp_nat_mul]
      have hexp5 : Complex.exp (((5 : ℕ) : ℂ) * ((s * α : ℝ) * Complex.I)) = -1 := by
        rcases hs with rfl | rfl
        · have : ((5 : ℕ) : ℂ) * ((1 * α : ℝ) * Complex.I) = Real.pi * Complex.I := by
            simp only [α]; push_cast; ring
          rw [this, Complex.exp_pi_mul_I]
        · have : ((5 : ℕ) : ℂ) * ((-1 * α : ℝ) * Complex.I) = -(Real.pi * Complex.I) := by
            simp only [α]; push_cast; ring
          rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
      rw [hexp5, ← Complex.ofReal_pow]
      ring
    suffices hcases : ∀ d' : Fin 5, d' ≠ 0 → φ d' = φ 0 → w ^ 5 = -((‖w‖ ^ 5 : ℝ) : ℂ) from
      hcases d hd_ne hφ_eq
    intro d' hd_ne' hφ_eq'
    fin_cases d'
    · exact absurd rfl hd_ne'
    · -- d = 1: `φ 1 = w.re` gives `w.re * sin α = w.im * cos α`.
      change φ 1 = φ 0 at hφ_eq'
      rw [hφ1, hφ0] at hφ_eq'
      have hrel : w.re * Real.sin α = w.im * Real.cos α := by
        have h1 : 2 * Real.sin α * (w.im * Real.cos α - w.re * Real.sin α) = 0 := by
          linear_combination hφ_eq' - w.re * hcos2_def - w.im * hsin2_def
        have h2 : 2 * Real.sin α ≠ 0 := by positivity
        have h3 := (mul_eq_zero.mp h1).resolve_left h2
        linarith only [h3]
      let t : ℝ := w.re / Real.cos α
      have hw_re : w.re = t * Real.cos α := (div_mul_cancel₀ _ (ne_of_gt hcosα_pos)).symm
      have hw_im : w.im = t * Real.sin α := by
        have h1 : w.im * Real.cos α = (t * Real.sin α) * Real.cos α := by
          rw [← hrel, hw_re]; ring
        exact mul_right_cancel₀ (ne_of_gt hcosα_pos) h1
      have ht_pos : 0 < t := by
        have h3 : φ 3 ≤ w.re := hmax3
        rw [hφ3', hw_re, hw_im] at h3
        have hcs := Real.cos_sq_add_sin_sq α
        have ht_nn : 0 ≤ t := by nlinarith only [h3, hcs, hcosα_pos]
        by_contra h0
        have ht0 : t = 0 := by linarith only [ht_nn, h0]
        rw [ht0, zero_mul] at hw_re hw_im
        rw [hw_re, hw_im] at hw_ne0
        norm_num at hw_ne0
      apply hexp_eval t 1 (Or.inl rfl) ht_pos
      apply Complex.ext
      · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [one_mul, Complex.mul_re, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hw_re]
        ring
      · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [one_mul, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hw_im]
        ring
    · -- d = 2: `φ 2 = w.re` gives contradiction with `max (φ 1, φ 3) ≤ w.re`.
      exfalso
      change φ 2 = φ 0 at hφ_eq'
      rw [hφ2', hφ0] at hφ_eq'
      have hdiff1 : φ 1 - w.re = 2 * w.re * (Real.cos α + Real.cos (2 * α)) := by
        have hcs := Real.cos_sq_add_sin_sq α
        rw [hφ1]
        linear_combination w.im * hsin2_def + 2 * Real.cos α * hφ_eq' - w.re * hcos2_def + 2 * w.re * hcs
      have hdiff3 : φ 3 - w.re = -2 * w.re * (1 + Real.cos α) := by
        rw [hφ3']; linarith only [hφ_eq']
      have hw_re0 : w.re = 0 := by nlinarith only [hmax1, hdiff1, hmax3, hdiff3, hcosα_pos, hcos2α_pos]
      rw [hw_re0, neg_zero, zero_mul, zero_add] at hφ_eq'
      have hw_im0 : w.im = 0 := (mul_eq_zero.mp hφ_eq').resolve_right (ne_of_gt hsinα_pos)
      rw [hw_re0, hw_im0] at hw_ne0
      norm_num at hw_ne0
    · -- d = 3: symmetric to d = 2.
      exfalso
      change φ 3 = φ 0 at hφ_eq'
      rw [hφ3', hφ0] at hφ_eq'
      have hdiff4 : φ 4 - w.re = 2 * w.re * (Real.cos α + Real.cos (2 * α)) := by
        have hcs := Real.cos_sq_add_sin_sq α
        rw [hφ4']
        linear_combination -w.im * hsin2_def + 2 * Real.cos α * hφ_eq' - w.re * hcos2_def + 2 * w.re * hcs
      have hdiff2 : φ 2 - w.re = -2 * w.re * (1 + Real.cos α) := by
        rw [hφ2']; linarith only [hφ_eq']
      have hw_re0 : w.re = 0 := by nlinarith only [hmax4, hdiff4, hmax2, hdiff2, hcosα_pos, hcos2α_pos]
      rw [hw_re0, neg_zero, zero_mul, zero_sub, neg_eq_zero] at hφ_eq'
      have hw_im0 : w.im = 0 := (mul_eq_zero.mp hφ_eq').resolve_right (ne_of_gt hsinα_pos)
      rw [hw_re0, hw_im0] at hw_ne0
      norm_num at hw_ne0
    · -- d = 4: `φ 4 = w.re` gives `w.re * sin α = -w.im * cos α`.
      change φ 4 = φ 0 at hφ_eq'
      rw [hφ4', hφ0] at hφ_eq'
      have hrel : w.re * Real.sin α = -w.im * Real.cos α := by
        have h1 : 2 * Real.sin α * (w.im * Real.cos α + w.re * Real.sin α) = 0 := by
          linear_combination -hφ_eq' + w.re * hcos2_def - w.im * hsin2_def
        have h2 : 2 * Real.sin α ≠ 0 := by positivity
        have h3 := (mul_eq_zero.mp h1).resolve_left h2
        linarith only [h3]
      let t : ℝ := w.re / Real.cos α
      have hw_re : w.re = t * Real.cos α := (div_mul_cancel₀ _ (ne_of_gt hcosα_pos)).symm
      have hw_im : w.im = -t * Real.sin α := by
        have h1 : w.im * Real.cos α = (-t * Real.sin α) * Real.cos α := by
          rw [hw_re] at hrel; linarith only [hrel]
        exact mul_right_cancel₀ (ne_of_gt hcosα_pos) h1
      have ht_pos : 0 < t := by
        have h2 : φ 2 ≤ w.re := hmax2
        rw [hφ2', hw_re, hw_im] at h2
        have hcs := Real.cos_sq_add_sin_sq α
        have ht_nn : 0 ≤ t := by nlinarith only [h2, hcs, hcosα_pos]
        by_contra h0
        have ht0 : t = 0 := by linarith only [ht_nn, h0]
        rw [ht0, zero_mul] at hw_re
        rw [ht0, neg_zero, zero_mul] at hw_im
        rw [hw_re, hw_im] at hw_ne0
        norm_num at hw_ne0
      apply hexp_eval t (-1) (Or.inr rfl) ht_pos
      apply Complex.ext
      · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [neg_mul, one_mul, Real.cos_neg, Real.sin_neg, Complex.mul_re, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hw_re]
        ring
      · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [neg_mul, one_mul, Real.cos_neg, Real.sin_neg, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hw_im]
        ring
  -- Now `z ^ 5 = -‖z‖ ^ 5` gives `‖z‖ * ‖z ^ 5 - 1‖ = ‖z‖ * (‖z‖ ^ 5 + 1) > refC`.
  have hnorm_sub : ‖z ^ 5 - 1‖ = ‖z‖ ^ 5 + 1 := by
    rw [hz5_neg]
    have h : -((‖z‖ ^ 5 : ℝ) : ℂ) - 1 = -(((‖z‖ ^ 5 + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [h, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_sub] at hz
  have hpow_gt : 1 / 6 < ‖z‖ ^ 5 := by
    rw [← refRho_pow_five]
    exact pow_lt_pow_left₀ hgt (le_of_lt refRho_pos) (by decide)
  have hge : refC < ‖z‖ * (‖z‖ ^ 5 + 1) := by
    rw [refC_eq]
    have := refRho_pos
    nlinarith
  linarith

lemma refStrict_component_has_root {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1)
    {z₀ : ℂ} (hz₀ : ‖refPoly.eval z₀‖ < t) :
    ∃ r ∈ connectedComponentIn {z : ℂ | ‖refPoly.eval z‖ < t} z₀, refPoly.eval r = 0 := by
  let S : Set ℂ := {z : ℂ | ‖refPoly.eval z‖ < t}
  let U : Set ℂ := connectedComponentIn S z₀
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_norm.comp refPoly.continuous) continuous_const
  have hU_open : IsOpen U := hS_open.connectedComponentIn
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hz5 : (32 : ℝ) ≤ ‖z‖ ^ 5 := by
      have : (2 : ℝ) ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (by norm_num) (le_of_lt hgt) 5
      norm_num at this; exact this
    have htri : ‖z‖ ^ 5 - 1 ≤ ‖z ^ 5 - 1‖ := by
      have h1 := norm_add_le (z ^ 5 - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one, norm_pow] at h1
      linarith
    have hbig : (62 : ℝ) ≤ ‖refPoly.eval z‖ := by
      rw [refPoly_eval, norm_mul]
      nlinarith
    have hlt : ‖refPoly.eval z‖ < t := hz
    linarith
  have hU_bdd : Bornology.IsBounded U := hS_bdd.subset (connectedComponentIn_subset S z₀)
  have hfrontier_ge : ∀ w ∈ frontier U, t ≤ ‖refPoly.eval w‖ := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hwS : w ∈ S := hlt
    have hcomp_open : IsOpen (connectedComponentIn S w) := hS_open.connectedComponentIn
    have hw_mem : w ∈ connectedComponentIn S w := mem_connectedComponentIn hwS
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hw.1 (connectedComponentIn S w) hcomp_open hw_mem
    have heq : U = connectedComponentIn S w :=
      (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
    have hwU : w ∈ U := heq.symm ▸ hw_mem
    exact hw.2 (hU_open.interior_eq.symm ▸ hwU)
  by_contra hnoroot
  push Not at hnoroot
  have hne_cl : ∀ w ∈ closure U, refPoly.eval w ≠ 0 := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact hnoroot w hwU
    · have hw_fr : w ∈ frontier U := ⟨hw, fun h => hwU (interior_subset h)⟩
      have hge := hfrontier_ge w hw_fr
      intro h0
      rw [h0, norm_zero] at hge
      linarith
  let g : ℂ → ℂ := fun w => (refPoly.eval w)⁻¹
  have hg_diff : DifferentiableOn ℂ g (closure U) := fun w hw =>
    (refPoly.differentiableAt.inv (hne_cl w hw)).differentiableWithinAt
  have hg_dcl : DiffContOnCl ℂ g U :=
    ⟨hg_diff.mono subset_closure, hg_diff.continuousOn⟩
  have hg_fr : ∀ w ∈ frontier U, ‖g w‖ ≤ t⁻¹ := by
    intro w hw
    simp only [g, norm_inv]
    exact inv_anti₀ ht_pos (hfrontier_ge w hw)
  have hz0_cl : z₀ ∈ closure U := subset_closure (mem_connectedComponentIn hz₀)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dcl hg_fr hz0_cl
  simp only [g, norm_inv] at hle
  have hz0_ne : refPoly.eval z₀ ≠ 0 := hne_cl z₀ hz0_cl
  have hpos_val : 0 < ‖refPoly.eval z₀‖ := norm_pos_iff.mpr hz0_ne
  have hge : t ≤ ‖refPoly.eval z₀‖ := (inv_le_inv₀ hpos_val ht_pos).mp hle
  linarith

lemma refStrict_connectedComponentIn_eq {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ refC)
    (i : Fin 6) {z : ℂ} (hz : z ∈ {w : ℂ | ‖refPoly.eval w‖ < t} ∩ refRegion i) :
    connectedComponentIn {w : ℂ | ‖refPoly.eval w‖ < t} z =
      {w : ℂ | ‖refPoly.eval w‖ < t} ∩ refRegion i := by
  let S : Set ℂ := {w : ℂ | ‖refPoly.eval w‖ < t}
  have ht1 : t ≤ 1 := by
    have hrho1 : refRho < 1 := by
      by_contra hge
      push Not at hge
      have h5 : (1 : ℝ) ≤ refRho ^ 5 := by
        calc (1 : ℝ) = 1 ^ 5 := by norm_num
          _ ≤ refRho ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
      rw [refRho_pow_five] at h5
      norm_num at h5
    rw [refC_eq] at ht_le
    linarith
  have hsub_reg : ∀ w ∈ S, ∀ j : Fin 6, w ∈ refRegion j →
      connectedComponentIn S w ⊆ S ∩ refRegion j := by
    intro w hw j hwj
    have hcomp_sub : connectedComponentIn S w ⊆ refRegion j := by
      let U : Set ℂ := refRegion j
      let V : Set ℂ := ⋃ k ∈ (Finset.univ.erase j : Finset (Fin 6)), refRegion k
      have hU_open : IsOpen U := refRegion_isOpen j
      have hV_open : IsOpen V := isOpen_biUnion fun k _ => refRegion_isOpen k
      have hcover : connectedComponentIn S w ⊆ U ∪ V := by
        intro x hx
        have hxS : x ∈ S := connectedComponentIn_subset S w hx
        have hx_lt : ‖refPoly.eval x‖ < refC := lt_of_lt_of_le hxS ht_le
        obtain ⟨k, hxk⟩ := ref_mem_iUnion_refRegion_of_lt hx_lt
        by_cases hkj : k = j
        · subst hkj; exact Or.inl hxk
        · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) hxk)
      have hdisj : Disjoint U V := by
        rw [Set.disjoint_iUnion₂_right]
        intro k hk
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        exact refRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ k) hjk
      have hconn : IsPreconnected (connectedComponentIn S w) := isPreconnected_connectedComponentIn
      rcases hconn.subset_or_subset hU_open hV_open hdisj hcover with hsubU | hsubV
      · exact hsubU
      · exfalso
        exact Set.disjoint_left.mp hdisj hwj (hsubV (mem_connectedComponentIn hw))
    exact Set.subset_inter (connectedComponentIn_subset S w) hcomp_sub
  have hmem_root : ∀ w ∈ S ∩ refRegion i, refRoot i ∈ connectedComponentIn S w := by
    intro w hw
    obtain ⟨r, hr_comp, hr_zero⟩ := refStrict_component_has_root ht_pos ht1 hw.1
    obtain ⟨j, rfl⟩ := (refPoly_eval_eq_zero_iff r).mp hr_zero
    have hr_reg_i : refRoot j ∈ refRegion i := (hsub_reg w hw.1 i hw.2 hr_comp).2
    have hr_reg_j : refRoot j ∈ refRegion j := refRoot_mem_refRegion j
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp
        (refRegion_pairwise_disjoint (Set.mem_univ j) (Set.mem_univ i) hne) hr_reg_j hr_reg_i
    rwa [← hij]
  apply Set.Subset.antisymm
  · exact hsub_reg z hz.1 i hz.2
  · intro w hw
    have h1 : refRoot i ∈ connectedComponentIn S z := hmem_root z hz
    have h2 : refRoot i ∈ connectedComponentIn S w := hmem_root w hw
    have heq : connectedComponentIn S z = connectedComponentIn S w :=
      (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    rw [heq]
    exact mem_connectedComponentIn hw.1

lemma ref_witness_nonconvex {t : ℝ} (ht_lo : (69 / 100 : ℝ) * (1 - (69 / 100 : ℝ) ^ 5) < t)
    (ht_hi : t ≤ refC) {A : Set ℂ}
    (hA_sub : A ⊆ {z : ℂ | ‖refPoly.eval z‖ ≤ t})
    (hA_sup : {z : ℂ | ‖refPoly.eval z‖ < t} ∩ refRegion 0 ⊆ A) :
    ¬ Convex ℝ A := by
  intro hconv
  let r0 : ℝ := 69 / 100
  have hr0_lt_rho : r0 < refRho := by
    by_contra hge
    push Not at hge
    have h5 : refRho ^ 5 ≤ r0 ^ 5 := pow_le_pow_left₀ (le_of_lt refRho_pos) hge 5
    rw [refRho_pow_five] at h5
    norm_num [r0] at h5
  let z₁ : ℂ := (r0 : ℂ)
  let z₂ : ℂ := (r0 : ℂ) * refZeta 1
  have hz₁_mem : z₁ ∈ A := by
    apply hA_sup
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, refPoly_eval, z₁]
      have h1 : (r0 : ℂ) * ((r0 : ℂ) ^ 5 - 1) = -(((r0 * (1 - r0 ^ 5) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num [r0])]
      exact ht_lo
    · simp only [refRegion, Fin.cons_zero, Set.mem_ofPred_eq, z₁, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num [r0] : (0 : ℝ) ≤ r0)]
      exact hr0_lt_rho
  have hz₂_mem : z₂ ∈ A := by
    apply hA_sup
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, refPoly_eval, z₂, mul_pow, refZeta_pow_five, mul_one]
      rw [norm_mul, norm_mul, refZeta_norm 1, mul_one]
      have h1 : ((r0 : ℂ) ^ 5 - 1) = -(((1 - r0 ^ 5 : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num [r0] : (0 : ℝ) ≤ r0),
        Real.norm_of_nonneg (by norm_num [r0] : (0 : ℝ) ≤ 1 - r0 ^ 5)]
      exact ht_lo
    · simp only [refRegion, Fin.cons_zero, Set.mem_ofPred_eq, z₂, norm_mul, refZeta_norm 1,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num [r0] : (0 : ℝ) ≤ r0)]
      exact hr0_lt_rho
  let mid : ℂ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
  have hmid_mem : mid ∈ A := hconv hz₁_mem hz₂_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_le : ‖refPoly.eval mid‖ ≤ t := hA_sub hmid_mem
  -- Compute `mid = (r0 * cos (π/5)) * exp (i * π/5)`.
  let α : ℝ := Real.pi / 5
  have hmid_eq : mid = ((r0 * Real.cos α : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    have hzeta1 : refZeta 1 = Complex.exp (2 * (α : ℂ) * Complex.I) := by
      unfold refZeta; congr 1; simp only [α, Fin.val_one]; push_cast; ring
    have hcos : ((2 * Real.cos α : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
        1 + Complex.exp (2 * (α : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h1 : ((α : ℂ) * Complex.I + -(α : ℂ) * Complex.I) = 0 := by ring
      have h2 : ((α : ℂ) * Complex.I + (α : ℂ) * Complex.I) = 2 * (α : ℂ) * Complex.I := by ring
      have h3 : Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have h4 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) =
          Complex.exp (2 * (α : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, h2]
      calc (2 * ((Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I)) / 2)) *
              Complex.exp ((α : ℂ) * Complex.I)
          = Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) +
              Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) := by ring
        _ = 1 + Complex.exp (2 * (α : ℂ) * Complex.I) := by rw [h3, h4, add_comm]
    simp only [mid, z₁, z₂, Complex.real_smul, hzeta1]
    have hfac : (((1 / 2 : ℝ) : ℂ) * (r0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((r0 : ℂ) * Complex.exp (2 * (α : ℂ) * Complex.I))) =
        ((1 / 2 : ℝ) : ℂ) * (r0 : ℂ) * (1 + Complex.exp (2 * (α : ℂ) * Complex.I)) := by ring
    rw [hfac, ← hcos]
    push_cast
    ring
  have hcos_gt : (558 / 1000 : ℝ) < r0 * Real.cos α := by
    have hcos_val : Real.cos α = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
    have hsqrt5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      nlinarith
    rw [hcos_val]
    norm_num [r0]
    linarith
  have hmid_val : ‖refPoly.eval mid‖ = (r0 * Real.cos α) * (1 + (r0 * Real.cos α) ^ 5) := by
    rw [refPoly_eval, hmid_eq, mul_pow, ← Complex.exp_nat_mul]
    have hexp5 : Complex.exp (((5 : ℕ) : ℂ) * ((α : ℂ) * Complex.I)) = -1 := by
      have h : ((5 : ℕ) : ℂ) * ((α : ℂ) * Complex.I) = Real.pi * Complex.I := by
        simp only [α]; push_cast; ring
      rw [h, Complex.exp_pi_mul_I]
    rw [hexp5, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsub : ((r0 * Real.cos α : ℝ) : ℂ) ^ 5 * -1 - 1 =
        -(((1 + (r0 * Real.cos α) ^ 5 : ℝ) : ℂ)) := by push_cast; ring
    have hcos_nn : 0 ≤ r0 * Real.cos α := le_of_lt (lt_trans (by norm_num) hcos_gt)
    rw [hsub, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hcos_nn, Real.norm_of_nonneg (by positivity)]
  have hgt_5824 : (5824 / 10000 : ℝ) < ‖refPoly.eval mid‖ := by
    rw [hmid_val]
    have hpow : (558 / 1000 : ℝ) ^ 5 < (r0 * Real.cos α) ^ 5 :=
      pow_lt_pow_left₀ hcos_gt (by norm_num) (by decide)
    nlinarith
  have hrefC_lt : refC < (5824 / 10000 : ℝ) := by
    by_contra hge
    push Not at hge
    have h5 : (5824 / 10000 : ℝ) ^ 5 ≤ refC ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hge 5
    rw [refC_pow_five] at h5
    norm_num at h5
  linarith

theorem erdos_1047.variants.referee :
    (componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)))).ncard = 6 ∧
      ∃ t ∈ componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5))), ¬ Convex ℝ t := by
  change ({t : Set ℂ | ∃ z ∈ {w : ℂ | ‖refPoly.eval w‖ < refC},
      t = connectedComponentIn {w : ℂ | ‖refPoly.eval w‖ < refC} z}).ncard = 6 ∧
    ∃ t ∈ {t : Set ℂ | ∃ z ∈ {w : ℂ | ‖refPoly.eval w‖ < refC},
      t = connectedComponentIn {w : ℂ | ‖refPoly.eval w‖ < refC} z}, ¬ Convex ℝ t
  let S : Set ℂ := {w : ℂ | ‖refPoly.eval w‖ < refC}
  have hcomp_set :
      {t : Set ℂ | ∃ z ∈ S, t = connectedComponentIn S z} =
        Set.range (fun i : Fin 6 => S ∩ refRegion i) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := ref_mem_iUnion_refRegion_of_lt hz
      exact ⟨i, (refStrict_connectedComponentIn_eq refC_pos le_rfl i ⟨hz, hi⟩).symm⟩
    · rintro ⟨i, rfl⟩
      have hrS : refRoot i ∈ S := by
        simp only [S, Set.mem_ofPred_eq]
        have hz0 : refPoly.eval (refRoot i) = 0 := (refPoly_eval_eq_zero_iff _).mpr ⟨i, rfl⟩
        rw [hz0, norm_zero]
        exact refC_pos
      exact ⟨refRoot i, hrS,
        (refStrict_connectedComponentIn_eq refC_pos le_rfl i ⟨hrS, refRoot_mem_refRegion i⟩).symm⟩
  constructor
  · rw [hcomp_set]
    have hinj : Function.Injective (fun i : Fin 6 => S ∩ refRegion i) := by
      intro i₁ i₂ heq
      dsimp only at heq
      by_contra hne
      have hr1 : refRoot i₁ ∈ S ∩ refRegion i₁ := by
        refine ⟨?_, refRoot_mem_refRegion i₁⟩
        simp only [S, Set.mem_ofPred_eq, (refPoly_eval_eq_zero_iff _).mpr ⟨i₁, rfl⟩, norm_zero]
        exact refC_pos
      have hr2 : refRoot i₁ ∈ S ∩ refRegion i₂ := heq ▸ hr1
      exact Set.disjoint_left.mp
        (refRegion_pairwise_disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hr1.2 hr2.2
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine ⟨S ∩ refRegion 0, ?_, ?_⟩
    · rw [hcomp_set]
      exact ⟨0, rfl⟩
    · apply ref_witness_nonconvex (t := refC) ?_ le_rfl
        (fun z hz => le_of_lt (show ‖refPoly.eval z‖ < refC from hz.1)) Set.Subset.rfl
      have hval : (69 / 100 : ℝ) * (1 - (69 / 100 : ℝ) ^ 5) < 5822 / 10000 := by norm_num
      have h5822 : (5822 / 10000 : ℝ) < refC := by
        by_contra hle
        push Not at hle
        have h5 : refC ^ 5 ≤ (5822 / 10000 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (le_of_lt refC_pos) hle 5
        rw [refC_pow_five] at h5
        norm_num at h5
      linarith

end OpenProofs.Erdos1047
