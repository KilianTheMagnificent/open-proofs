import FormalConjectures.Wikipedia.MeanValueProblem
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort

/-!
# `MeanValueProblem.mean_value_problem_of_real_roots`

Upstream: `MeanValueProblem.mean_value_problem_of_real_roots` (category research solved), `FormalConjectures/Wikipedia/MeanValueProblem.lean` line 77.
Proof idea: If `p'(z) = 0`, choose `c = z`. Otherwise translate and normalize to a monic real-rooted polynomial `f ∈ ℝ[X]` of degree `d = p.natDegree ≥ 2` with `f(0) = 0` and `f'(0) ≠ 0` such that `p(X + z) - p(z) = a · f(X)`. If `f` has any repeated root `r`, then `f(r) = f'(r) = 0` so `c = r + z` satisfies the bound trivially. Otherwise `f` has `d` distinct real roots `r₀ < ⋯ < r_{d-1}`, and Rolle's theorem yields `d - 1` simple real critical points `c₀ < ⋯ < c_{d-2}` strictly interlacing them, all nonzero. By sign counting on the factored forms of `f` and `f''`, `f(c_j) · f''(c_j) < 0` for every `j`. Lagrange interpolation on the `d - 1` critical points applied to `P₁(x) = 1` and `P₂(x) = (d · f(x) - x · f'(x)) / x` (degree `< d - 1`) at `x = 0` yields `∑_j α_j = 1` and `∑_j (|f(c_j)| / (|c_j| · |f'(0)|)) · |α_j| = (d - 1) / d`, where `α_j = -f'(0) / (c_j · f''(c_j))` and positivity of each summand follows from `f(c_j) · f''(c_j) < 0`. Since `∑_j |α_j| ≥ |∑_j α_j| = 1`, at least one `c_j` satisfies `|f(c_j)| / |c_j| ≤ ((d - 1) / d) · |f'(0)|`, giving the desired critical point `c_j + z` of `p`.
-/

open Polynomial Finset
open MeanValueProblem

namespace OpenProofs.MeanValueProblem

section RealRootsHelpers

private lemma prod_X_sub_C_eval_deriv {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∏ k : Fin n, (X - C (c k))).derivative.eval (c j) =
      ∏ k ∈ Finset.univ.erase j, (c j - c k) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => X - C (c k)) (Finset.mem_univ j)]
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_prod]

private lemma eq_C_leadingCoeff_mul_prod_of_roots {n : ℕ} (P : Polynomial ℝ)
    (hdeg : P.natDegree = n) (c : Fin n → ℝ) (hc_inj : Function.Injective c)
    (hc_root : ∀ j : Fin n, P.eval (c j) = 0) :
    P = C P.leadingCoeff * ∏ j : Fin n, (X - C (c j)) := by
  let Q : Polynomial ℝ := ∏ j : Fin n, (X - C (c j))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
    Polynomial.monic_X_sub_C (c j)
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (c j)]
    simp
  have hQ_dvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ => Polynomial.dvd_iff_isRoot.mpr (hc_root j)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hc_inj h))))
  obtain ⟨R, hPR⟩ := hQ_dvd
  by_cases hP0 : P = 0
  · simp [hP0]
  · have hR0 : R ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hPR
      exact hP0 hPR
    have hRdeg : R.natDegree = 0 := by
      have h1 := Polynomial.natDegree_mul hQ_monic.ne_zero hR0
      rw [← hPR, hdeg, hQ_deg] at h1
      omega
    let r0 : ℝ := R.coeff 0
    have hReq : R = C r0 := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
    have hlc : P.leadingCoeff = r0 := by
      rw [hPR, hReq, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C]
    rw [hlc, hPR, hReq, mul_comm]

private lemma sign_prod_interlace {n : ℕ} (u : Fin n → ℝ) (x : ℝ) (k : ℕ)
    (hpos : ∀ i : Fin n, i.val < k → 0 < x - u i)
    (hneg : ∀ i : Fin n, k ≤ i.val → x - u i < 0) :
    0 < (-1 : ℝ) ^ (n - k) * ∏ i : Fin n, (x - u i) := by
  have hcard : (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).card = n - k := by
    have hbij : (Finset.univ.filter (fun i : Fin n => k ≤ i.val)).card =
        (Finset.Ico k n).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
        simp [hm.1]
    rw [hbij, Nat.card_Ico]
  have hrewrite :
      (-1 : ℝ) ^ (n - k) * ∏ i : Fin n, (x - u i) =
        ∏ i : Fin n, (if k ≤ i.val then -(x - u i) else (x - u i)) := by
    have hsplit :
        ∏ i : Fin n, (if k ≤ i.val then -(x - u i) else (x - u i)) =
          (∏ i : Fin n, (if k ≤ i.val then (-1 : ℝ) else 1)) * ∏ i : Fin n, (x - u i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  rw [hrewrite]
  refine Finset.prod_pos fun i _ => ?_
  split_ifs with h
  · linarith [hneg i h]
  · exact hpos i (by omega)

private lemma lagrange_eval_zero {m : ℕ} (c : Fin m → ℝ) (hc_inj : Function.Injective c)
    (P : Polynomial ℝ) (hP : P.degree < (m : WithBot ℕ)) :
    P.eval 0 = ∑ j : Fin m,
      P.eval (c j) * ((∏ k ∈ Finset.univ.erase j, (-c k)) /
        (∏ k ∈ Finset.univ.erase j, (c j - c k))) := by
  rcases m with _ | m
  · have hP0 : P = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hP
      have : P.natDegree < 0 := by exact_mod_cast hP
      omega
    simp [hP0]
  let L : Fin (m + 1) → Polynomial ℝ := fun j =>
    C ((∏ k ∈ Finset.univ.erase j, (c j - c k))⁻¹) *
      ∏ k ∈ Finset.univ.erase j, (X - C (c k))
  let Q : Polynomial ℝ := P - ∑ j : Fin (m + 1), C (P.eval (c j)) * L j
  have hCmul_le : ∀ (r : ℝ) (S : Polynomial ℝ), (C r * S).degree ≤ S.degree := by
    intro r S
    by_cases hr : r = 0
    · simp [hr]
    · rw [Polynomial.degree_C_mul hr]
  have hL_deg : ∀ j : Fin (m + 1), (L j).degree ≤ (m : WithBot ℕ) := by
    intro j
    have hprod_natDeg : (∏ k ∈ Finset.univ.erase j, (X - C (c k))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (c k)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hprod_deg : (∏ k ∈ Finset.univ.erase j, (X - C (c k))).degree ≤ (m : WithBot ℕ) :=
      le_trans Polynomial.degree_le_natDegree (by exact_mod_cast le_of_eq hprod_natDeg)
    exact le_trans (hCmul_le _ _) hprod_deg
  have hQ_deg : Q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hP ?_)
    have hsum_le : (∑ j : Fin (m + 1), C (P.eval (c j)) * L j).degree ≤ (m : WithBot ℕ) :=
      le_trans (Polynomial.degree_sum_le _ _)
        (Finset.sup_le fun j _ => le_trans (hCmul_le _ _) (hL_deg j))
    exact lt_of_le_of_lt hsum_le (by exact_mod_cast Nat.lt_succ_self m)
  have hQ_root : ∀ i : Fin (m + 1), Q.eval (c i) = 0 := by
    intro i
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Finset.sum_eq_single i]
    · simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hne : ∏ k ∈ Finset.univ.erase i, (c i - c k) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        exact sub_ne_zero.mpr fun h => hki (hc_inj h.symm)
      field_simp [hne]
      ring
    · intro j _ hji
      simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hzero : ∏ k ∈ Finset.univ.erase j, (c i - c k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (sub_self _)
      simp [hzero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hsub : (Finset.univ.image c).val ⊆ Q.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hQne).mpr (hQ_root i)
    have hcard_le : (Finset.univ.image c).card ≤ Q.roots.card := by
      have hnd : (Finset.univ.image c).val.Nodup := (Finset.univ.image c).nodup
      exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
    have himg : (Finset.univ.image c).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
    have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    have hnat_lt : Q.natDegree < m + 1 := by
      rw [Polynomial.degree_eq_natDegree hQne] at hQ_deg
      exact_mod_cast hQ_deg
    omega
  have h0 : Q.eval 0 = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  simp only [Q, L, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at h0
  rw [sub_eq_zero] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_inv_mul]

end RealRootsHelpers

theorem mean_value_problem_of_real_roots (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x : ℂ, p.eval x = p.eval z → x.im = z.im) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  by_cases hdz : p.derivative.eval z = 0
  · refine ⟨z, hdz, ?_⟩
    simp [hdz]
  let d : ℕ := p.natDegree
  have hd2 : 2 ≤ d := hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let q : Polynomial ℂ := p.comp (X + C z) - C (p.eval z)
  have hq_eval : ∀ w : ℂ, q.eval w = p.eval (w + z) - p.eval z := by
    intro w
    simp [q, Polynomial.eval_comp]
  have hq_deriv : q.derivative = p.derivative.comp (X + C z) := by
    simp [q, Polynomial.derivative_comp]
  have hq_deriv_eval : ∀ w : ℂ, q.derivative.eval w = p.derivative.eval (w + z) := by
    intro w
    rw [hq_deriv, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hq_deg : q.natDegree = d := by
    have hcomp_deg : (p.comp (X + C z)).natDegree = d := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    have hlt : (C (p.eval z)).natDegree < (p.comp (X + C z)).natDegree := by
      rw [Polynomial.natDegree_C, hcomp_deg]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hcomp_deg]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_deg
    omega
  let a : ℂ := q.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hq_roots_im : ∀ w ∈ q.roots, w.im = 0 := by
    intro w hw
    have hwev : q.eval w = 0 := (Polynomial.mem_roots hq_ne).mp hw
    rw [hq_eval, sub_eq_zero] at hwev
    have him := h (w + z) hwev
    simp only [Complex.add_im] at him
    linarith
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_card : q.roots.card = d := by
    rw [← hq_deg]
    exact Polynomial.Splits.natDegree_eq_card_roots hq_splits |>.symm
  let R : Multiset ℝ := q.roots.map Complex.re
  have hR_card : R.card = d := by
    simp [R, hq_card]
  have hR_map : R.map Complex.ofReal = q.roots := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' q.roots]
    refine Multiset.map_congr rfl fun w hw => ?_
    exact Complex.ext rfl (by simp [hq_roots_im w hw])
  let f : Polynomial ℝ := (R.map (fun r : ℝ => X - C r)).prod
  have hf_monic : f.Monic :=
    Polynomial.monic_multiset_prod_of_monic R (fun r : ℝ => X - C r) fun r _ =>
      Polynomial.monic_X_sub_C r
  have hf_deg : f.natDegree = d := by
    dsimp only [f]
    rw [Polynomial.natDegree_multiset_prod_of_monic (R.map (fun r : ℝ => X - C r)) (fun s hs => by
      rw [Multiset.mem_map] at hs
      obtain ⟨r, _, rfl⟩ := hs
      exact Polynomial.monic_X_sub_C r)]
    rw [Multiset.map_map]
    simp [Function.comp_def, hR_card]
  have hq_eq : q = C a * f.map (algebraMap ℝ ℂ) := by
    have hfactor : q = C a * (q.roots.map (fun w : ℂ => X - C w)).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hq_card.trans hq_deg.symm)).symm
    rw [hfactor]
    congr 1
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    rw [← hR_map, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp
  have hq_eval_real : ∀ t : ℝ, q.eval (t : ℂ) = a * ((f.eval t : ℝ) : ℂ) := by
    intro t
    rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_C]
    have hmap : (f.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = algebraMap ℝ ℂ (f.eval t) :=
      Polynomial.eval_map_apply (algebraMap ℝ ℂ) t
    simpa using congrArg (a * ·) hmap
  have hq_deriv_real : ∀ t : ℝ, q.derivative.eval (t : ℂ) = a * ((f.derivative.eval t : ℝ) : ℂ) := by
    intro t
    have hqd : q.derivative = C a * (f.derivative.map (algebraMap ℝ ℂ)) := by
      rw [hq_eq, Polynomial.derivative_C_mul, Polynomial.derivative_map]
    rw [hqd, Polynomial.eval_mul, Polynomial.eval_C]
    have hmap : (f.derivative.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) =
        algebraMap ℝ ℂ (f.derivative.eval t) :=
      Polynomial.eval_map_apply (algebraMap ℝ ℂ) t
    simpa using congrArg (a * ·) hmap
  have hf_eval_zero : f.eval 0 = 0 := by
    have h0 : q.eval (0 : ℂ) = 0 := by rw [hq_eval]; simp
    have h0' := hq_eval_real 0
    simp only [Complex.ofReal_zero] at h0'
    rw [h0] at h0'
    have hfc : ((f.eval 0 : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h0'.symm).resolve_left ha_ne
    exact_mod_cast hfc
  have hfd_zero_ne : f.derivative.eval 0 ≠ 0 := by
    intro h0
    have h1 := hq_deriv_real 0
    rw [h0, Complex.ofReal_zero, mul_zero] at h1
    rw [hq_deriv_eval, zero_add] at h1
    exact hdz h1
  -- Helper to lift any real critical point of `f` satisfying the inequality back to `p`.
  have hlift : ∀ c : ℝ, f.derivative.eval c = 0 →
      |f.eval c| / |c| ≤ ((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0| →
      ∃ c' : ℂ, p.derivative.eval c' = 0 ∧
        ‖p.eval z - p.eval c'‖ / ‖z - c'‖ ≤
          ((d : ℝ) - 1) / (d : ℝ) * ‖p.derivative.eval z‖ := by
    intro c hc_crit hc_bound
    refine ⟨(c : ℂ) + z, ?_, ?_⟩
    · rw [← hq_deriv_eval, hq_deriv_real, hc_crit, Complex.ofReal_zero, mul_zero]
    · have hnum : ‖p.eval z - p.eval ((c : ℂ) + z)‖ = ‖a‖ * |f.eval c| := by
        rw [norm_sub_rev, ← hq_eval, hq_eval_real, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hden : ‖z - ((c : ℂ) + z)‖ = |c| := by
        have : z - ((c : ℂ) + z) = -(c : ℂ) := by ring
        rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hdz_norm : ‖p.derivative.eval z‖ = ‖a‖ * |f.derivative.eval 0| := by
        have h1 := hq_deriv_real 0
        rw [hq_deriv_eval, Complex.ofReal_zero, zero_add] at h1
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hnum, hden, hdz_norm, mul_div_assoc]
      have ha_pos : 0 ≤ ‖a‖ := norm_nonneg a
      calc ‖a‖ * (|f.eval c| / |c|)
          ≤ ‖a‖ * (((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0|) :=
            mul_le_mul_of_nonneg_left hc_bound ha_pos
        _ = ((d : ℝ) - 1) / (d : ℝ) * (‖a‖ * |f.derivative.eval 0|) := by ring
  -- Case 1: `R` has a repeated root `r`, so `f(r) = f'(r) = 0`.
  by_cases hnodup : R.Nodup
  · -- Case 2: `R` has `d` distinct real roots.
    have htoFinset_card : R.toFinset.card = d := by
      rw [Multiset.toFinset_card_of_nodup hnodup, hR_card]
    let r : Fin d ↪o ℝ := R.toFinset.orderEmbOfFin htoFinset_card
    have hr_strict : StrictMono r := r.strictMono
    have hf_prod : f = ∏ i : Fin d, (X - C (r i)) := by
      have hR_eq : R = (Finset.univ.image r).val := by
        have hfs : Finset.univ.image r = R.toFinset := by
          ext x
          simp [r, Finset.mem_image]
        rw [hfs, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      rw [show f = (R.map (fun s : ℝ => X - C s)).prod from rfl, hR_eq]
      change ∏ s ∈ Finset.univ.image r, (X - C s) = ∏ i : Fin d, (X - C (r i))
      exact Finset.prod_image fun i _ j _ hij => r.injective hij
    have hf_root : ∀ i : Fin d, f.eval (r i) = 0 := by
      intro i
      rw [hf_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    -- Apply Rolle's theorem between consecutive roots to obtain `d - 1` critical points.
    have hex_crit : ∀ j : Fin (d - 1),
        ∃ c : ℝ, r ⟨j.val, by omega⟩ < c ∧ c < r ⟨j.val + 1, by omega⟩ ∧
          f.derivative.eval c = 0 := by
      intro j
      have hlt : r ⟨j.val, by omega⟩ < r ⟨j.val + 1, by omega⟩ :=
        hr_strict (by simp [Fin.lt_def])
      have hcont : ContinuousOn (fun x : ℝ => f.eval x)
          (Set.Icc (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩)) :=
        f.continuous.continuousOn
      have heq_end : f.eval (r ⟨j.val, by omega⟩) = f.eval (r ⟨j.val + 1, by omega⟩) := by
        rw [hf_root, hf_root]
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hcont heq_end
      refine ⟨c, hc_mem.1, hc_mem.2, ?_⟩
      have hd_eq : deriv (fun x : ℝ => f.eval x) c = f.derivative.eval c :=
        (Polynomial.hasDerivAt f c).deriv
      rwa [hd_eq] at hc_deriv
    choose c hc_gt hc_lt hc_crit using hex_crit
    have hc_strict : StrictMono c := by
      intro j₁ j₂ hj
      have hle : r ⟨j₁.val + 1, by omega⟩ ≤ r ⟨j₂.val, by omega⟩ :=
        hr_strict.monotone (by simp [Fin.le_def]; omega)
      exact lt_of_lt_of_le (hc_lt j₁) (le_trans hle (le_of_lt (hc_gt j₂)))
    have hc_inj : Function.Injective c := hc_strict.injective
    have hc_ne_zero : ∀ j : Fin (d - 1), c j ≠ 0 := by
      intro j h0
      have h1 := hc_crit j
      rw [h0] at h1
      exact hfd_zero_ne h1
    -- Factor `f.derivative = C d * ∏ j, (X - C (c j))`.
    have hfd_deg : f.derivative.natDegree = d - 1 := by
      rw [Polynomial.natDegree_derivative, hf_deg]
    have hfd_lc : f.derivative.leadingCoeff = (d : ℝ) := by
      rw [Polynomial.leadingCoeff, hfd_deg, Polynomial.coeff_derivative]
      have hsub : d - 1 + 1 = f.natDegree := by omega
      rw [hsub, Polynomial.coeff_natDegree, hf_monic.leadingCoeff, one_mul]
      norm_cast
      omega
    have hfd_eq : f.derivative = C (d : ℝ) * ∏ j : Fin (d - 1), (X - C (c j)) := by
      have h := eq_C_leadingCoeff_mul_prod_of_roots f.derivative hfd_deg c hc_inj hc_crit
      rwa [hfd_lc] at h
    -- Evaluate `f''(c j)` and `f'(0)`.
    have hfdd_eval : ∀ j : Fin (d - 1),
        f.derivative.derivative.eval (c j) =
          (d : ℝ) * ∏ k ∈ Finset.univ.erase j, (c j - c k) := by
      intro j
      have hdd : f.derivative.derivative =
          C (d : ℝ) * (∏ k : Fin (d - 1), (X - C (c k))).derivative := by
        rw [hfd_eq, Polynomial.derivative_C_mul]
      rw [hdd, Polynomial.eval_mul, Polynomial.eval_C, prod_X_sub_C_eval_deriv]
    have hfd_zero_eval : f.derivative.eval 0 = (d : ℝ) * ∏ k : Fin (d - 1), (-c k) := by
      rw [hfd_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp
    -- Sign check: `f(c j) * f''(c j) < 0` for every `j`.
    have hsign_neg : ∀ j : Fin (d - 1),
        f.eval (c j) * f.derivative.derivative.eval (c j) < 0 := by
      intro j
      have hf_sign : 0 < (-1 : ℝ) ^ (d - (j.val + 1)) * f.eval (c j) := by
        rw [hf_prod, Polynomial.eval_prod]
        simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
          sign_prod_interlace r (c j) (j.val + 1)
            (fun i hi => sub_pos.mpr (lt_of_le_of_lt
              (hr_strict.monotone (show i ≤ ⟨j.val, by omega⟩ by simp [Fin.le_def]; omega))
              (hc_gt j)))
            (fun i hi => sub_neg.mpr (lt_of_lt_of_le (hc_lt j)
              (hr_strict.monotone (show ⟨j.val + 1, by omega⟩ ≤ i by simp [Fin.le_def]; omega))))
      have hfdd_sign : 0 < (-1 : ℝ) ^ (d - 1 - (j.val + 1)) *
          f.derivative.derivative.eval (c j) := by
        rw [hfdd_eval j]
        have hcard_gt : (Finset.univ.filter (fun k : Fin (d - 1) => j.val + 1 ≤ k.val)).card =
            d - 1 - (j.val + 1) := by
          have hbij : (Finset.univ.filter (fun k : Fin (d - 1) => j.val + 1 ≤ k.val)).card =
              (Finset.Ico (j.val + 1) (d - 1)).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
            · intro k₁ _ k₂ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
        have hprod_pos :
            0 < (-1 : ℝ) ^ (d - 1 - (j.val + 1)) *
              ∏ k ∈ Finset.univ.erase j, (c j - c k) := by
          have hrew :
              (-1 : ℝ) ^ (d - 1 - (j.val + 1)) * ∏ k ∈ Finset.univ.erase j, (c j - c k) =
                ∏ k ∈ Finset.univ.erase j,
                  (if j.val + 1 ≤ k.val then -(c j - c k) else (c j - c k)) := by
            have hsplit :
                ∏ k ∈ Finset.univ.erase j,
                    (if j.val + 1 ≤ k.val then -(c j - c k) else (c j - c k)) =
                  (∏ k ∈ Finset.univ.erase j, (if j.val + 1 ≤ k.val then (-1 : ℝ) else 1)) *
                    ∏ k ∈ Finset.univ.erase j, (c j - c k) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun k _ => ?_
              split_ifs <;> ring
            rw [hsplit]
            congr 1
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            have hfeq : (Finset.univ.erase j).filter (fun k : Fin (d - 1) => j.val + 1 ≤ k.val) =
                Finset.univ.filter (fun k : Fin (d - 1) => j.val + 1 ≤ k.val) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
              constructor
              · intro hk; exact hk.2
              · intro hk
                refine ⟨fun hkj => ?_, hk⟩
                subst hkj
                omega
            rw [hfeq, hcard_gt]
          rw [hrew]
          refine Finset.prod_pos fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          split_ifs with hge
          · have hlt : c j < c k := hc_strict (Fin.lt_def.mpr (by omega))
            linarith
          · have hlt : c k < c j := hc_strict (Fin.lt_def.mpr (by
              have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
              omega))
            linarith
        have hrew2 : (-1 : ℝ) ^ (d - 1 - (j.val + 1)) *
            ((d : ℝ) * ∏ k ∈ Finset.univ.erase j, (c j - c k)) =
            (d : ℝ) * ((-1 : ℝ) ^ (d - 1 - (j.val + 1)) *
              ∏ k ∈ Finset.univ.erase j, (c j - c k)) := by ring
        rw [hrew2]
        exact mul_pos hd_pos hprod_pos
      have hmul_pos := mul_pos hf_sign hfdd_sign
      have hexp : (d - (j.val + 1)) + (d - 1 - (j.val + 1)) = 2 * (d - 1 - (j.val + 1)) + 1 := by
        have := j.isLt
        omega
      have hpow : (-1 : ℝ) ^ (d - (j.val + 1)) * (-1 : ℝ) ^ (d - 1 - (j.val + 1)) = -1 := by
        rw [← pow_add, hexp, pow_add, pow_mul]
        norm_num
      have hcomb :
          ((-1 : ℝ) ^ (d - (j.val + 1)) * f.eval (c j)) *
            ((-1 : ℝ) ^ (d - 1 - (j.val + 1)) * f.derivative.derivative.eval (c j)) =
          -(f.eval (c j) * f.derivative.derivative.eval (c j)) := by
        calc _ = ((-1 : ℝ) ^ (d - (j.val + 1)) * (-1 : ℝ) ^ (d - 1 - (j.val + 1))) *
              (f.eval (c j) * f.derivative.derivative.eval (c j)) := by ring
          _ = -(f.eval (c j) * f.derivative.derivative.eval (c j)) := by rw [hpow]; ring
      rw [hcomb] at hmul_pos
      linarith
    -- Define the Lagrange weights `α j = -f'(0) / (c j * f''(c j))`.
    let α : Fin (d - 1) → ℝ := fun j =>
      -f.derivative.eval 0 / (c j * f.derivative.derivative.eval (c j))
    have hα_eq : ∀ j : Fin (d - 1),
        (∏ k ∈ Finset.univ.erase j, (-c k)) /
          (∏ k ∈ Finset.univ.erase j, (c j - c k)) = α j := by
      intro j
      have hnum : f.derivative.eval 0 =
          (d : ℝ) * (-c j) * ∏ k ∈ Finset.univ.erase j, (-c k) := by
        rw [hfd_zero_eval, ← Finset.mul_prod_erase Finset.univ (fun k => -c k) (Finset.mem_univ j)]
        ring
      have hden_ne : ∏ k ∈ Finset.univ.erase j, (c j - c k) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        exact sub_ne_zero.mpr fun h => hkj (hc_inj h.symm)
      have hcj_ne : c j ≠ 0 := hc_ne_zero j
      have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      simp only [α]
      rw [hnum, hfdd_eval j]
      field_simp [hden_ne, hcj_ne, hd_ne]
    have hα_ne : ∀ j : Fin (d - 1), α j ≠ 0 := by
      intro j
      have hfdd_ne : f.derivative.derivative.eval (c j) ≠ 0 := by
        intro h0
        have := hsign_neg j
        rw [h0, mul_zero] at this
        exact lt_irrefl 0 this
      exact div_ne_zero (neg_ne_zero.mpr hfd_zero_ne) (mul_ne_zero (hc_ne_zero j) hfdd_ne)
    -- Identity 1: `∑ j, α j = 1` from `P₁ = 1`.
    have hsum_α : ∑ j : Fin (d - 1), α j = 1 := by
      have hdeg1 : (1 : Polynomial ℝ).degree < ((d - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_one]
        exact_mod_cast (show 0 < d - 1 by omega)
      have hL1 := lagrange_eval_zero c hc_inj 1 hdeg1
      simp only [Polynomial.eval_one, one_mul] at hL1
      rw [← Finset.sum_congr rfl fun j _ => hα_eq j]
      exact hL1.symm
    -- Identity 2: `∑ j, (|f(c j)| / (|c j| * |f'(0)|)) * |α j| = (d - 1) / d`.
    let H : Polynomial ℝ := C (d : ℝ) * f - X * f.derivative
    let P2 : Polynomial ℝ := H.divX
    have hH_coeff0 : H.coeff 0 = 0 := by
      simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        sub_zero]
      have : f.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hf_eval_zero
      rw [this, mul_zero]
    have hXP2 : X * P2 = H := by
      have hdiv := Polynomial.X_mul_divX_add H
      rw [hH_coeff0, map_zero, add_zero] at hdiv
      exact hdiv
    have hH_deg_lt : H.degree < (d : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rcases m with _ | m
      · omega
      simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      by_cases hmd : m + 1 = d
      · rw [Polynomial.coeff_derivative]
        have hf_eq : f.coeff (m + 1) = 1 := by
          rw [hmd, ← hf_deg, Polynomial.coeff_natDegree, hf_monic.leadingCoeff]
        rw [hf_eq, mul_one, one_mul]
        have hcast : ((m : ℝ) + 1) = (d : ℝ) := by exact_mod_cast hmd
        linarith
      · have hm_gt : d < m + 1 := by omega
        have hf_m : f.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hfd_m : f.derivative.coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfd_deg]; omega)
        rw [hf_m, hfd_m, mul_zero, sub_zero]
    have hP2_deg_lt : P2.degree < ((d - 1 : ℕ) : WithBot ℕ) := by
      by_cases hP2_0 : P2 = 0
      · rw [hP2_0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have h1 : (X * P2).degree = (1 : WithBot ℕ) + P2.degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_X]
        rw [hXP2] at h1
        rw [Polynomial.degree_eq_natDegree hP2_0] at h1 ⊢
        have hH_nat : (1 : WithBot ℕ) + (P2.natDegree : WithBot ℕ) < (d : WithBot ℕ) := by
          rw [← h1]; exact hH_deg_lt
        have hnat : 1 + P2.natDegree < d := by exact_mod_cast hH_nat
        exact_mod_cast (show P2.natDegree < d - 1 by omega)
    have hP2_zero : P2.eval 0 = ((d : ℝ) - 1) * f.derivative.eval 0 := by
      have h1 : P2.eval 0 = P2.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero P2).symm
      have h2 : H.coeff 1 = P2.coeff 0 := by
        rw [← hXP2, Polynomial.coeff_X_mul]
      rw [h1, ← h2]
      simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hf1 : f.coeff 1 = f.derivative.eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
        simp
      have hfd0 : f.derivative.coeff 0 = f.derivative.eval 0 :=
        Polynomial.coeff_zero_eq_eval_zero f.derivative
      rw [hf1, hfd0]
      ring
    have hP2_crit : ∀ j : Fin (d - 1), P2.eval (c j) = (d : ℝ) * f.eval (c j) / c j := by
      intro j
      have h1 : c j * P2.eval (c j) = H.eval (c j) := by
        rw [← hXP2, Polynomial.eval_mul, Polynomial.eval_X]
      have h2 : H.eval (c j) = (d : ℝ) * f.eval (c j) := by
        simp [H, hc_crit j]
      rw [h2] at h1
      exact eq_div_of_mul_eq (hc_ne_zero j) (by linarith)
    have hL2 := lagrange_eval_zero c hc_inj P2 hP2_deg_lt
    have hweighted :
        ∑ j : Fin (d - 1),
          (|f.eval (c j)| / (|c j| * |f.derivative.eval 0|)) * |α j| =
        ((d : ℝ) - 1) / (d : ℝ) := by
      have hsum_raw :
          ∑ j : Fin (d - 1), ((d : ℝ) * f.eval (c j) / c j) * α j =
            ((d : ℝ) - 1) * f.derivative.eval 0 := by
        rw [← hP2_zero, hL2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hα_eq j, hP2_crit j]
      have hterm : ∀ j : Fin (d - 1),
          (|f.eval (c j)| / (|c j| * |f.derivative.eval 0|)) * |α j| =
            ((d : ℝ) * f.eval (c j) / c j) * α j / ((d : ℝ) * f.derivative.eval 0) := by
        intro j
        have hcj_ne : c j ≠ 0 := hc_ne_zero j
        have hfdd_ne : f.derivative.derivative.eval (c j) ≠ 0 := by
          intro h0
          have := hsign_neg j
          rw [h0, mul_zero] at this
          exact lt_irrefl 0 this
        have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have hrhs :
            ((d : ℝ) * f.eval (c j) / c j) * α j / ((d : ℝ) * f.derivative.eval 0) =
              -f.eval (c j) / ((c j) ^ 2 * f.derivative.derivative.eval (c j)) := by
          simp only [α]
          field_simp [hcj_ne, hfdd_ne, hd_ne, hfd_zero_ne]
        have hpos_val : 0 < -f.eval (c j) / ((c j) ^ 2 * f.derivative.derivative.eval (c j)) := by
          have hsq : 0 < (c j) ^ 2 := sq_pos_of_ne_zero hcj_ne
          have hsn := hsign_neg j
          exact div_pos_iff.mpr (by
            rcases lt_or_gt_of_ne hfdd_ne with hlt | hgt
            · right
              have hfpos : 0 < f.eval (c j) := by nlinarith
              exact ⟨by linarith, mul_neg_of_pos_of_neg hsq hlt⟩
            · left
              have hfneg : f.eval (c j) < 0 := by nlinarith
              exact ⟨by linarith, mul_pos hsq hgt⟩)
        have habs :
            (|f.eval (c j)| / (|c j| * |f.derivative.eval 0|)) * |α j| =
              |-f.eval (c j) / ((c j) ^ 2 * f.derivative.derivative.eval (c j))| := by
          simp only [α, abs_div, abs_neg, abs_mul, abs_pow]
          have h1 : |f.derivative.eval 0| ≠ 0 := abs_ne_zero.mpr hfd_zero_ne
          have h2 : |c j| ≠ 0 := abs_ne_zero.mpr hcj_ne
          have h3 : |f.derivative.derivative.eval (c j)| ≠ 0 := abs_ne_zero.mpr hfdd_ne
          field_simp [h1, h2, h3]
        rw [hrhs, habs, abs_of_pos hpos_val]
      simp_rw [hterm]
      rw [← Finset.sum_div, hsum_raw]
      have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      field_simp [hd_ne, hfd_zero_ne]
    -- Conclude by contradiction: at least one `c j` achieves the bound.
    by_contra hnone
    have hall : ∀ j : Fin (d - 1),
        ((d : ℝ) - 1) / (d : ℝ) < |f.eval (c j)| / (|c j| * |f.derivative.eval 0|) := by
      intro j
      by_contra hle
      push Not at hle
      have hbound : |f.eval (c j)| / |c j| ≤
          ((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0| := by
        have hpos0 : 0 < |f.derivative.eval 0| := abs_pos.mpr hfd_zero_ne
        rw [div_mul_eq_div_div] at hle
        exact (div_le_iff₀ hpos0).mp hle
      exact hnone (hlift (c j) (hc_crit j) hbound)
    have hsum_abs_ge : (1 : ℝ) ≤ ∑ j : Fin (d - 1), |α j| := by
      calc (1 : ℝ) = |∑ j : Fin (d - 1), α j| := by rw [hsum_α, abs_one]
        _ ≤ ∑ j : Fin (d - 1), |α j| := Finset.abs_sum_le_sum_abs _ _
    have hstrict :
        ∑ j : Fin (d - 1), (((d : ℝ) - 1) / (d : ℝ)) * |α j| <
          ∑ j : Fin (d - 1), (|f.eval (c j)| / (|c j| * |f.derivative.eval 0|)) * |α j| := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ => ?_
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · exact mul_lt_mul_of_pos_right (hall j) (abs_pos.mpr (hα_ne j))
    rw [← Finset.mul_sum, hweighted] at hstrict
    have hfrac_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      exact div_nonneg (by linarith) (le_of_lt hd_pos)
    have hle_rhs : ((d : ℝ) - 1) / (d : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) * ∑ j : Fin (d - 1), |α j| := by
      calc ((d : ℝ) - 1) / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((d : ℝ) - 1) / (d : ℝ) * ∑ j : Fin (d - 1), |α j| :=
          mul_le_mul_of_nonneg_left hsum_abs_ge hfrac_nonneg
    linarith
  · -- `R` has a repeated element `r₀`.
    have hex_dup : ∃ r₀ : ℝ, 2 ≤ R.count r₀ := by
      rw [Multiset.nodup_iff_count_le_one] at hnodup
      push Not at hnodup
      obtain ⟨r₀, hr₀⟩ := hnodup
      exact ⟨r₀, hr₀⟩
    obtain ⟨r₀, hr₀⟩ := hex_dup
    have hdvd2 : (X - C r₀) ^ 2 ∣ f := by
      have hle_ms : Multiset.replicate 2 r₀ ≤ R := Multiset.le_count_iff_replicate_le.mp hr₀
      obtain ⟨S, hRS⟩ := Multiset.le_iff_exists_add.mp hle_ms
      have hf_split : f = (X - C r₀) ^ 2 * (S.map (fun r : ℝ => X - C r)).prod := by
        change (R.map (fun r : ℝ => X - C r)).prod = _
        rw [hRS, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate]
      exact ⟨(S.map (fun r : ℝ => X - C r)).prod, hf_split⟩
    obtain ⟨g, hfg⟩ := hdvd2
    have hfr0 : f.eval r₀ = 0 := by
      rw [hfg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by decide), zero_mul]
    have hfdr0 : f.derivative.eval r₀ = 0 := by
      rw [hfg, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp
    have hbound : |f.eval r₀| / |r₀| ≤ ((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0| := by
      rw [hfr0, abs_zero, zero_div]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hd_pos)) (abs_nonneg _)
    exact hlift r₀ hfdr0 hbound

end OpenProofs.MeanValueProblem
