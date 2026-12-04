import FormalConjectures.Wikipedia.MeanValueProblem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
# `MeanValueProblem.mean_value_problem_of_roots_same_norm`

Upstream: `MeanValueProblem.mean_value_problem_of_roots_same_norm` (category research solved), `FormalConjectures/Wikipedia/MeanValueProblem.lean` line 92.
Proof idea: If `p'(z) = 0`, choose `c = z`. Otherwise translate and normalize `p(X + z) - p(z)` to `f(X) = X * g(X)` where `g(X) = ∏_{i : Fin m} (X - u_i)` (`m = d - 1 ≥ 1`, `d = p.natDegree`) has all roots on the unit circle (`‖u_i‖ = 1`), and `‖f'(0)‖ = ‖g(0)‖ = 1`. Writing `f'(X) = d * ∏_{j : Fin m} (X - c_j)`, resultant symmetry gives `∏_j ‖g(c_j)‖ = d^(-m) * ∏_i ‖f'(u_i)‖ = d^(-m) * ∏_i ‖g'(u_i)‖ = d^(-m) * ‖V.det‖^2`, where `V = Matrix.vandermonde u`. The Hermitian positive semidefinite matrix `M = V * Vᴴ` has diagonal entries `M i i = ∑_{k < m} ‖u_i^k‖^2 = m`, hence trace `m^2`, and nonnegative eigenvalues `λ_0, ..., λ_{m-1}` with `∑ λ_i = m^2` and `∏ λ_i = M.det = ‖V.det‖^2`. Applying AM-GM yields `‖V.det‖^2 = ∏ λ_i ≤ (m^2 / m)^m = m^m`, so `∏_j ‖g(c_j)‖ ≤ (m / d)^m`. Hence some critical point `c_j` satisfies `‖g(c_j)‖ ≤ (d - 1) / d`, which lifts back to a critical point `R * c_j + z` of `p` satisfying Tischler's bound.
-/

open Polynomial Finset Matrix
open scoped Matrix ComplexOrder
open MeanValueProblem

namespace OpenProofs.MeanValueProblem

section SameNormHelpers

private lemma prod_X_sub_C_eval_deriv_complex {m : ℕ} (u : Fin m → ℂ) (i : Fin m) :
    (∏ k : Fin m, (X - C (u k))).derivative.eval (u i) =
      ∏ k ∈ Finset.univ.erase i, (u i - u k) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => X - C (u k)) (Finset.mem_univ i)]
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_prod]

private lemma norm_det_vandermonde_sq {m : ℕ} (u : Fin m → ℂ) :
    ‖(Matrix.vandermonde u).det‖ ^ 2 =
      ∏ i : Fin m, ∏ k ∈ Finset.univ.erase i, ‖u i - u k‖ := by
  rw [Matrix.det_vandermonde u, norm_prod]
  simp_rw [norm_prod]
  rw [sq]
  have hswap :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖) =
        ∏ j : Fin m, ∏ i ∈ Finset.Iio j, ‖u j - u i‖ := by
    have h1 : ∀ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖ =
        ∏ j : Fin m, if i < j then ‖u j - u i‖ else 1 := fun i => by
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp
    have h2 : ∀ j : Fin m, ∏ i ∈ Finset.Iio j, ‖u j - u i‖ =
        ∏ i : Fin m, if i < j then ‖u j - u i‖ else 1 := fun j => by
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp
    simp_rw [h1, h2]
    exact Finset.prod_comm
  have hrev :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖u i - u j‖ :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev (u j) (u i)
  conv_lhs =>
    arg 1
    rw [hrev]
  conv_lhs =>
    arg 2
    rw [hswap]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Ioi] at hk1
    rw [Finset.mem_Iio] at hk2
    exact lt_asymm hk1 hk2
  have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  rw [← Finset.prod_union hdisj, hunion]

private lemma hadamard_vandermonde_unit {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℂ)
    (hu : ∀ i : Fin m, ‖u i‖ = 1) :
    ‖(Matrix.vandermonde u).det‖ ^ 2 ≤ (m : ℝ) ^ m := by
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde u
  let M : Matrix (Fin m) (Fin m) ℂ := V * Vᴴ
  have hM_psd : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  have hM_det : M.det = ((‖V.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow]
  have hM_diag : ∀ i : Fin m, M i i = (m : ℂ) := by
    intro i
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.vandermonde_apply]
    have hterm : ∀ k : Fin m, u i ^ k.val * star (u i ^ k.val) = 1 := by
      intro k
      rw [Complex.star_def, Complex.mul_conj']
      have hnorm : ‖u i ^ k.val‖ = 1 := by rw [norm_pow, hu i, one_pow]
      rw [hnorm]
      norm_num
    simp_rw [hterm]
    simp
  have hM_trace : M.trace = ((m : ℝ) ^ 2 : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, hM_diag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  let ev : Fin m → ℝ := hM_herm.eigenvalues
  have hev_nonneg : ∀ i : Fin m, 0 ≤ ev i := fun i => hM_psd.eigenvalues_nonneg i
  have hev_sum : ∑ i : Fin m, ev i = (m : ℝ) ^ 2 := by
    have htr := hM_herm.trace_eq_sum_eigenvalues
    rw [hM_trace] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.re_sum] at hre
    have hpow_re : (((m : ℝ) ^ 2 : ℂ)).re = (m : ℝ) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hpow_re] at hre
    exact hre.symm
  have hev_prod : ∏ i : Fin m, ev i = ‖V.det‖ ^ 2 := by
    have hdt := hM_herm.det_eq_prod_eigenvalues
    rw [hM_det] at hdt
    change ((‖V.det‖ ^ 2 : ℝ) : ℂ) = ∏ i : Fin m, (ev i : ℂ) at hdt
    have hcast : (∏ i : Fin m, (ev i : ℂ)) = ((∏ i : Fin m, ev i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast] at hdt
    exact_mod_cast hdt.symm
  -- Apply weighted AM-GM with equal weights `1 / m`.
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let w : Fin m → ℝ := fun _ => (1 : ℝ) / (m : ℝ)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i := fun _ _ => by positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hm_pos]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w ev hw_nonneg hw_sum
    (fun i _ => hev_nonneg i)
  have hrhs_eq : ∑ i : Fin m, w i * ev i = (m : ℝ) := by
    simp only [w, ← Finset.mul_sum, hev_sum]
    field_simp [ne_of_gt hm_pos]
  have hlhs_eq : ∏ i : Fin m, ev i ^ w i = (∏ i : Fin m, ev i) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← Real.finsetProd_rpow _ _ (fun i _ => hev_nonneg i)]
  rw [hlhs_eq, hrhs_eq, hev_prod] at hamgm
  have hpow_le := pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _) hamgm m
  have hcancel : ((‖V.det‖ ^ 2) ^ ((1 : ℝ) / (m : ℝ))) ^ m = ‖V.det‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _)]
    have h1 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := by field_simp [ne_of_gt hm_pos]
    rw [h1, Real.rpow_one]
  rwa [hcancel] at hpow_le

end SameNormHelpers

theorem mean_value_problem_of_roots_same_norm (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x y : ℂ, p.eval x = p.eval z → p.eval y = p.eval z → x ≠ z → y ≠ z →
      ‖x - z‖ = ‖y - z‖) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  by_cases hdz : p.derivative.eval z = 0
  · refine ⟨z, hdz, ?_⟩
    simp [hdz]
  let d : ℕ := p.natDegree
  let m : ℕ := d - 1
  have hd2 : 2 ≤ d := hp
  have hm1 : 1 ≤ m := by omega
  have hd_eq : m + 1 = d := by omega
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
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_card : q.roots.card = d := by
    rw [← hq_deg]
    exact (Polynomial.Splits.natDegree_eq_card_roots hq_splits).symm
  have h0_mem : (0 : ℂ) ∈ q.roots := by
    rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, hq_eval, zero_add, sub_self]
  let S : Multiset ℂ := q.roots.erase 0
  have hq_roots_cons : 0 ::ₘ S = q.roots := Multiset.cons_erase h0_mem
  have hS_card : S.card = m := by
    have h1 := congrArg Multiset.card hq_roots_cons
    rw [Multiset.card_cons, hq_card] at h1
    omega
  have hq_factor : q = C a * (X * (S.map (fun w : ℂ => X - C w)).prod) := by
    have h1 : q = C a * (q.roots.map (fun w : ℂ => X - C w)).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hq_card.trans hq_deg.symm)).symm
    rw [h1, ← hq_roots_cons, Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero]
  have hS_ne_zero : ∀ w ∈ S, w ≠ 0 := by
    intro w hw h0
    subst h0
    have hX2 : X ^ 2 ∣ q := by
      obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hw
      rw [hq_factor, hT, Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero]
      exact ⟨C a * (T.map (fun r : ℂ => X - C r)).prod, by ring⟩
    obtain ⟨G, hG⟩ := hX2
    have hd0 : q.derivative.eval 0 = 0 := by
      rw [hG, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp
    rw [hq_deriv_eval, zero_add] at hd0
    exact hdz hd0
  -- Index `S` by `Fin m` and extract the common norm `R > 0`.
  have hS_len : S.toList.length = m := by rw [Multiset.length_toList, hS_card]
  let w : Fin m → ℂ := fun i => S.toList.get (i.cast hS_len.symm)
  have hw_mem : ∀ i : Fin m, w i ∈ S := fun i =>
    Multiset.mem_toList.mp (List.get_mem _ _)
  have hw_ne : ∀ i : Fin m, w i ≠ 0 := fun i => hS_ne_zero (w i) (hw_mem i)
  have hw_eval : ∀ i : Fin m, p.eval (w i + z) = p.eval z := by
    intro i
    have hmem : w i ∈ q.roots := by rw [← hq_roots_cons]; exact Multiset.mem_cons_of_mem (hw_mem i)
    have hev := (Polynomial.mem_roots hq_ne).mp hmem
    rw [Polynomial.IsRoot.def, hq_eval, sub_eq_zero] at hev
    exact hev
  let i0 : Fin m := ⟨0, by omega⟩
  let R : ℝ := ‖w i0‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (hw_ne i0)
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR_pos
  have hw_norm : ∀ i : Fin m, ‖w i‖ = R := by
    intro i
    have h1 := h (w i + z) (w i0 + z) (hw_eval i) (hw_eval i0)
      (by intro heq; exact hw_ne i (by linear_combination heq))
      (by intro heq; exact hw_ne i0 (by linear_combination heq))
    simpa [R] using h1
  let u : Fin m → ℂ := fun i => w i / (R : ℂ)
  have hu_norm : ∀ i : Fin m, ‖u i‖ = 1 := by
    intro i
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos), hw_norm i]
    exact div_self (ne_of_gt hR_pos)
  let g : Polynomial ℂ := ∏ i : Fin m, (X - C (u i))
  let f : Polynomial ℂ := X * g
  have hS_prod : (S.map (fun r : ℂ => X - C r)).prod = ∏ i : Fin m, (X - C (w i)) := by
    have hlist : (S.map (fun r : ℂ => X - C r)).prod =
        (S.toList.map (fun r : ℂ => X - C r)).prod := by
      have hcoe : (S.toList : Multiset ℂ) = S := Multiset.coe_toList S
      conv_lhs => rw [← hcoe]
      rfl
    rw [hlist, ← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hS_len]
    · intro k hk1 hk2
      simp [w]
  have hq_comp_scale : q.comp (C (R : ℂ) * X) = C (a * (R : ℂ) ^ d) * f := by
    rw [hq_factor, hS_prod, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.prod_comp]
    have hfac : ∀ i : Fin m, (X - C (w i)).comp (C (R : ℂ) * X) = C (R : ℂ) * (X - C (u i)) := by
      intro i
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← map_mul]
      congr 2
      simp only [u]
      exact (mul_div_cancel₀ (w i) hR_ne).symm
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_C : (C (R : ℂ)) ^ m = C ((R : ℂ) ^ m) := (map_pow C (R : ℂ) m).symm
    rw [hpow_C]
    have hd_pow : (R : ℂ) ^ d = (R : ℂ) * (R : ℂ) ^ m := by
      rw [← hd_eq, pow_succ, mul_comm]
    simp only [f, g, hd_pow, map_mul]
    ring
  have hq_eval_scale : ∀ t : ℂ, q.eval ((R : ℂ) * t) = a * (R : ℂ) ^ d * f.eval t := by
    intro t
    have h1 := congrArg (Polynomial.eval t) hq_comp_scale
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1
    exact h1
  have hq_deriv_scale : ∀ t : ℂ, q.derivative.eval ((R : ℂ) * t) =
      a * (R : ℂ) ^ m * f.derivative.eval t := by
    intro t
    have h1 := congrArg Polynomial.derivative hq_comp_scale
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, mul_one] at h1
    have h2 := congrArg (Polynomial.eval t) h1
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X] at h2
    have hpow : a * (R : ℂ) ^ d * f.derivative.eval t =
        (R : ℂ) * (a * (R : ℂ) ^ m * f.derivative.eval t) := by
      rw [← hd_eq, pow_succ]
      ring
    rw [hpow] at h2
    exact mul_left_cancel₀ hR_ne h2
  have hg_zero_norm : ‖g.eval 0‖ = 1 := by
    simp [g, Polynomial.eval_prod, norm_prod, hu_norm]
  have hfd_zero : f.derivative.eval 0 = g.eval 0 := by
    simp [f, Polynomial.derivative_mul]
  have hfd_zero_norm : ‖f.derivative.eval 0‖ = 1 := by rw [hfd_zero, hg_zero_norm]
  -- Factor `f.derivative = C d * ∏ j : Fin m, (X - C (c j))`.
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (u i)
  have hg_deg : g.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (u i)]
    simp
  have hf_monic : f.Monic := Polynomial.monic_X.mul hg_monic
  have hf_deg : f.natDegree = d := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg_monic.ne_zero, Polynomial.natDegree_X,
      hg_deg]
    omega
  have hfd_deg : f.derivative.natDegree = m := by
    rw [Polynomial.natDegree_derivative, hf_deg]
  have hfd_lc : f.derivative.leadingCoeff = (d : ℂ) := by
    rw [Polynomial.leadingCoeff, hfd_deg, Polynomial.coeff_derivative]
    have hsub : m + 1 = f.natDegree := by omega
    rw [hsub, Polynomial.coeff_natDegree, hf_monic.leadingCoeff, one_mul]
    norm_cast
  have hfd_card : f.derivative.roots.card = m := by
    rw [← hfd_deg]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits f.derivative)).symm
  have hfd_len : f.derivative.roots.toList.length = m := by
    rw [Multiset.length_toList, hfd_card]
  let c : Fin m → ℂ := fun j => f.derivative.roots.toList.get (j.cast hfd_len.symm)
  have hc_crit : ∀ j : Fin m, f.derivative.eval (c j) = 0 := by
    intro j
    have hfd_ne : f.derivative ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hfd_lc
      have : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      exact this hfd_lc.symm
    have hmem : c j ∈ f.derivative.roots := Multiset.mem_toList.mp (List.get_mem _ _)
    exact (Polynomial.mem_roots hfd_ne).mp hmem
  have hfd_factor : f.derivative = C (d : ℂ) * ∏ j : Fin m, (X - C (c j)) := by
    have h1 := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (hfd_card.trans hfd_deg.symm)).symm
    rw [hfd_lc] at h1
    rw [h1]
    congr 1
    have hlist : (f.derivative.roots.map (fun r : ℂ => X - C r)).prod =
        (f.derivative.roots.toList.map (fun r : ℂ => X - C r)).prod := by
      have hcoe : (f.derivative.roots.toList : Multiset ℂ) = f.derivative.roots :=
        Multiset.coe_toList _
      conv_lhs => rw [← hcoe]
      rfl
    rw [hlist, ← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hfd_len]
    · intro k hk1 hk2
      simp [c]
  -- Resultant identity: `∏ j, ‖g(c j)‖ = ‖V.det‖^2 / d^m`.
  have hres : ∏ j : Fin m, ‖g.eval (c j)‖ = ‖(Matrix.vandermonde u).det‖ ^ 2 / (d : ℝ) ^ m := by
    have h1 : ∏ j : Fin m, ‖g.eval (c j)‖ = ∏ i : Fin m, ∏ j : Fin m, ‖u i - c j‖ := by
      calc ∏ j : Fin m, ‖g.eval (c j)‖
          = ∏ j : Fin m, ∏ i : Fin m, ‖c j - u i‖ := by
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [g, Polynomial.eval_prod, norm_prod]
        _ = ∏ i : Fin m, ∏ j : Fin m, ‖c j - u i‖ := Finset.prod_comm
        _ = ∏ i : Fin m, ∏ j : Fin m, ‖u i - c j‖ := by
            refine Finset.prod_congr rfl fun i _ =>
              Finset.prod_congr rfl fun j _ => norm_sub_rev (c j) (u i)
    have h2 : ∀ i : Fin m, (d : ℝ) * ∏ j : Fin m, ‖u i - c j‖ = ‖g.derivative.eval (u i)‖ := by
      intro i
      have hfd_ui : f.derivative.eval (u i) = (d : ℂ) * ∏ j : Fin m, (u i - c j) := by
        rw [hfd_factor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        simp
      have hfd_ui2 : f.derivative.eval (u i) = u i * g.derivative.eval (u i) := by
        have hgui : g.eval (u i) = 0 := by
          rw [show g = ∏ k : Fin m, (X - C (u k)) from rfl, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        simp [f, Polynomial.derivative_mul, hgui]
      have hnorm_eq := congrArg norm (hfd_ui.symm.trans hfd_ui2)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_prod, hu_norm i, one_mul] at hnorm_eq
      exact hnorm_eq
    have h3 : (d : ℝ) ^ m * ∏ j : Fin m, ‖g.eval (c j)‖ =
        ∏ i : Fin m, ‖g.derivative.eval (u i)‖ := by
      rw [h1]
      calc (d : ℝ) ^ m * ∏ i : Fin m, ∏ j : Fin m, ‖u i - c j‖
          = (∏ _i : Fin m, (d : ℝ)) * ∏ i : Fin m, ∏ j : Fin m, ‖u i - c j‖ := by
            simp
        _ = ∏ i : Fin m, ((d : ℝ) * ∏ j : Fin m, ‖u i - c j‖) := by
            rw [← Finset.prod_mul_distrib]
        _ = ∏ i : Fin m, ‖g.derivative.eval (u i)‖ := Finset.prod_congr rfl fun i _ => h2 i
    have h4 : ∏ i : Fin m, ‖g.derivative.eval (u i)‖ = ‖(Matrix.vandermonde u).det‖ ^ 2 := by
      rw [norm_det_vandermonde_sq u]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show g = ∏ k : Fin m, (X - C (u k)) from rfl, prod_X_sub_C_eval_deriv_complex u i,
        norm_prod]
    rw [h4] at h3
    have hdm_ne : (d : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hd_pos)
    exact eq_div_of_mul_eq hdm_ne (by linarith)
  -- Apply Hadamard-Vandermonde bound: `∏ j, ‖g(c j)‖ ≤ (m / d)^m`.
  have hprod_le : ∏ j : Fin m, ‖g.eval (c j)‖ ≤ ((m : ℝ) / (d : ℝ)) ^ m := by
    rw [hres, div_pow]
    exact div_le_div_of_nonneg_right (hadamard_vandermonde_unit hm1 u hu_norm) (by positivity)
  -- Hence some `j : Fin m` has `‖g(c j)‖ ≤ m / d`.
  have hex_j : ∃ j : Fin m, ‖g.eval (c j)‖ ≤ (m : ℝ) / (d : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ((m : ℝ) / (d : ℝ)) ^ m < ∏ j : Fin m, ‖g.eval (c j)‖ := by
      have hconst : ((m : ℝ) / (d : ℝ)) ^ m = ∏ _j : Fin m, ((m : ℝ) / (d : ℝ)) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      refine Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun j _ => hall j) ?_
      exact ⟨i0, Finset.mem_univ i0⟩
    linarith
  obtain ⟨j, hj⟩ := hex_j
  have hcj_ne : c j ≠ 0 := by
    intro h0
    have h1 := hc_crit j
    rw [h0, hfd_zero] at h1
    rw [h1, norm_zero] at hg_zero_norm
    norm_num at hg_zero_norm
  -- Lift `c' = R * c j + z` back to `p`.
  refine ⟨(R : ℂ) * c j + z, ?_, ?_⟩
  · rw [← hq_deriv_eval, hq_deriv_scale, hc_crit j, mul_zero]
  · have hnum : ‖p.eval z - p.eval ((R : ℂ) * c j + z)‖ =
        ‖a‖ * R ^ d * ‖c j‖ * ‖g.eval (c j)‖ := by
      rw [norm_sub_rev, ← hq_eval, hq_eval_scale, show f.eval (c j) = c j * g.eval (c j) by
        simp [f], norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos)]
      ring
    have hden : ‖z - ((R : ℂ) * c j + z)‖ = R * ‖c j‖ := by
      have : z - ((R : ℂ) * c j + z) = -((R : ℂ) * c j) := by ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
    have hdz_norm : ‖p.derivative.eval z‖ = ‖a‖ * R ^ m := by
      have h1 := hq_deriv_scale 0
      rw [mul_zero, hq_deriv_eval, zero_add] at h1
      rw [h1, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), hfd_zero_norm, mul_one]
    have hratio : ‖p.eval z - p.eval ((R : ℂ) * c j + z)‖ / ‖z - ((R : ℂ) * c j + z)‖ =
        ‖a‖ * R ^ m * ‖g.eval (c j)‖ := by
      rw [hnum, hden]
      have hR_ne_r : R ≠ 0 := ne_of_gt hR_pos
      have hcj_norm_ne : ‖c j‖ ≠ 0 := norm_ne_zero_iff.mpr hcj_ne
      have hpow : R ^ d = R * R ^ m := by rw [← hd_eq, pow_succ, mul_comm]
      rw [hpow]
      field_simp [hR_ne_r, hcj_norm_ne]
    rw [hratio, hdz_norm]
    have hm_cast : (m : ℝ) = (d : ℝ) - 1 := by
      have : m + 1 = d := hd_eq
      have hcast : (m : ℝ) + 1 = (d : ℝ) := by exact_mod_cast this
      linarith
    have hcoef_nonneg : 0 ≤ ‖a‖ * R ^ m := by positivity
    calc ‖a‖ * R ^ m * ‖g.eval (c j)‖
        ≤ ‖a‖ * R ^ m * ((m : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hj hcoef_nonneg
      _ = ((d : ℝ) - 1) / (d : ℝ) * (‖a‖ * R ^ m) := by rw [hm_cast]; ring

end OpenProofs.MeanValueProblem
