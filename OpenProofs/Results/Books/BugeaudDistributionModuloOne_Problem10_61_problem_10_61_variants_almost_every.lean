import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# `Bugeaud61.problem_10_61.variants.almost_every`

Upstream: `Bugeaud61.problem_10_61.variants.almost_every` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean` line 100.
Proof idea: We first prove Weyl's equidistribution criterion: if the normalized exponential sums
$N^{-1} \sum_{n < N} e^{2\pi i h s_n}$ converge to $0$ for every nonzero integer $h$, then the
density of trigonometric polynomials in $C(\mathbb{R}/\mathbb{Z}, \mathbb{C})$ implies convergence
of Cesàro averages for all continuous $1$-periodic functions, and sandwiching the indicator of any
subinterval $[c, d] \subseteq [0, 1]$ between continuous periodic trapezoids yields equidistribution
modulo $1$. To prove Koksma's metric theorem for fixed $\alpha > 1$, we cover $\mathbb{R}$ by
countably many unit intervals $(m, m + 1]$ ($m \in \mathbb{Z}$) and fix $h \in \mathbb{Z} \setminus \{0\}$.
Expanding $\left\|\sum_{n < N} e^{2\pi i h \xi \alpha^{n+1}}\right\|^2$ as a double cosine sum and
integrating term-by-term over $(m, m + 1]$ bounds the $L^2$ integral by $N + C_\alpha$ for a
constant $C_\alpha$ independent of $N$ (using $\alpha^{j+1} - \alpha^{k+1} \ge \alpha^j (\alpha - 1)$
for $j > k$). Summing along squares $N = (k + 1)^2$ via Tonelli's theorem shows the squared
averages are almost everywhere summable and hence tend to $0$, and a trivial difference bound
interpolates convergence from squares to all $N$.
-/

open Bugeaud61
open scoped Topology

namespace OpenProofs.Bugeaud61

private noncomputable def koksma_weylSum (s : ℕ → ℝ) (h : ℤ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (s n : ℂ))

private lemma koksma_coe_eq_coe_fract (x : ℝ) :
    ((x : ℝ) : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  refine ⟨-⌊x⌋, ?_⟩
  change (-⌊x⌋ : ℤ) • (1 : ℝ) = -x + Int.fract x
  rw [Int.fract, zsmul_eq_mul, mul_one, Int.cast_neg]
  ring

private lemma koksma_liftIoc_coe_Icc {g : ℝ → ℝ} {a t : ℝ} (hg : g a = g (a + 1))
    (ht : t ∈ Set.Icc a (a + 1)) :
    AddCircle.liftIoc (1 : ℝ) a g (t : AddCircle (1 : ℝ)) = g t := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [← AddCircle.coe_add_period (1 : ℝ) a,
      AddCircle.liftIoc_coe_apply (⟨by linarith, le_rfl⟩ : a + 1 ∈ Set.Ioc a (a + 1)), hg]
  · exact AddCircle.liftIoc_coe_apply ⟨hlt, ht.2⟩

private lemma koksma_integral_fourier (h : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h x ∂AddCircle.haarAddCircle =
      if h = 0 then (1 : ℂ) else 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  split_ifs with hh
  · subst hh
    simp
  · exact MeasureTheory.integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hh zero_lt_one)

private lemma koksma_tendsto_cesaro_fourier (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => koksma_weylSum s h N / (N : ℂ)) Filter.atTop (nhds 0))
    (h : ℤ) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N, fourier (T := (1 : ℝ)) h (s n : AddCircle (1 : ℝ))) / (N : ℂ))
      Filter.atTop
      (nhds (∫ x : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h x ∂AddCircle.haarAddCircle)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [koksma_integral_fourier h]
  by_cases hh : h = 0
  · subst hh
    simp only [↓reduceIte, fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hN0).symm
  · simp only [hh, ↓reduceIte]
    have hEq : (fun N : ℕ =>
        (∑ n ∈ Finset.range N, fourier (T := (1 : ℝ)) h (s n : AddCircle (1 : ℝ))) / (N : ℂ)) =
        (fun N : ℕ => koksma_weylSum s h N / (N : ℂ)) := by
      ext N
      unfold koksma_weylSum
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fourier_coe_apply]
      simp
    rw [hEq]
    exact hweyl h hh

private lemma koksma_tendsto_cesaro_span (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => koksma_weylSum s h N / (N : ℂ)) Filter.atTop (nhds 0))
    (P : C(AddCircle (1 : ℝ), ℂ))
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ))
      Filter.atTop
      (nhds (∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨h, rfl⟩
    exact koksma_tendsto_cesaro_fourier s hweyl h
  · simp
  · intro f g _ _ hf hg
    have hf_int : MeasureTheory.Integrable f AddCircle.haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hg_int : MeasureTheory.Integrable g AddCircle.haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have hsum : (fun N : ℕ => (∑ n ∈ Finset.range N, (f + g) (s n : AddCircle (1 : ℝ))) / (N : ℂ)) =
        (fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) +
          (∑ n ∈ Finset.range N, g (s n : AddCircle (1 : ℝ))) / (N : ℂ)) := by
      ext N
      simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
    rw [hsum]
    have hint : ∫ x : AddCircle (1 : ℝ), (f + g) x ∂AddCircle.haarAddCircle =
        (∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle) +
          (∫ x : AddCircle (1 : ℝ), g x ∂AddCircle.haarAddCircle) :=
      MeasureTheory.integral_add hf_int hg_int
    rw [hint]
    exact hf.add hg
  · intro c f _ hf
    have hsmul : (fun N : ℕ => (∑ n ∈ Finset.range N, (c • f) (s n : AddCircle (1 : ℝ))) / (N : ℂ)) =
        (fun N : ℕ => c * ((∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ))) := by
      ext N
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
    rw [hsmul]
    have hint : ∫ x : AddCircle (1 : ℝ), (c • f) x ∂AddCircle.haarAddCircle =
        c * ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact MeasureTheory.integral_const_mul c f
    rw [hint]
    exact hf.const_mul c

private lemma koksma_tendsto_cesaro_continuous (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => koksma_weylSum s h N / (N : ℂ)) Filter.atTop (nhds 0))
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ))
      Filter.atTop
      (nhds (∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_mem : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
      Set C(AddCircle (1 : ℝ), ℂ)) := by
    have htop := span_fourier_closure_eq_top (T := (1 : ℝ))
    have : f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
      rw [htop]
      trivial
    exact this
  rcases Metric.mem_closure_iff.mp hf_mem (ε / 3) (by positivity) with ⟨P, hP_span, hP_dist⟩
  have hP_norm : ‖f - P‖ < ε / 3 := by
    simpa [dist_eq_norm] using hP_dist
  have hP_lim := Metric.tendsto_atTop.mp (koksma_tendsto_cesaro_span s hweyl P hP_span)
    (ε / 3) (by positivity)
  rcases hP_lim with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have h2 : ‖(∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
      ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN_ge
  have h1 : ‖(∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
      (∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ)‖ < ε / 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hsum_le : ‖∑ n ∈ Finset.range N, (f (s n : AddCircle (1 : ℝ)) - P (s n : AddCircle (1 : ℝ)))‖ ≤
        (N : ℝ) * ‖f - P‖ := by
      calc ‖∑ n ∈ Finset.range N, (f (s n : AddCircle (1 : ℝ)) - P (s n : AddCircle (1 : ℝ)))‖
          ≤ ∑ n ∈ Finset.range N, ‖f (s n : AddCircle (1 : ℝ)) - P (s n : AddCircle (1 : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, ‖f - P‖ := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact ContinuousMap.norm_coe_le_norm (f - P) (s n : AddCircle (1 : ℝ))
        _ = (N : ℝ) * ‖f - P‖ := by simp
    calc ‖∑ n ∈ Finset.range N, (f (s n : AddCircle (1 : ℝ)) - P (s n : AddCircle (1 : ℝ)))‖ / (N : ℝ)
        ≤ ((N : ℝ) * ‖f - P‖) / (N : ℝ) := div_le_div_of_nonneg_right hsum_le hN_pos.le
      _ = ‖f - P‖ := by field_simp
      _ < ε / 3 := hP_norm
  have h3 : ‖(∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle) -
      (∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle)‖ < ε / 3 := by
    have hf_int : MeasureTheory.Integrable f AddCircle.haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hP_int : MeasureTheory.Integrable P AddCircle.haarAddCircle :=
      P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace P)
    rw [norm_sub_rev, ← MeasureTheory.integral_sub hf_int hP_int]
    have hnorm_le : ‖∫ x : AddCircle (1 : ℝ), (f x - P x) ∂AddCircle.haarAddCircle‖ ≤ ‖f - P‖ := by
      calc ‖∫ x : AddCircle (1 : ℝ), (f x - P x) ∂AddCircle.haarAddCircle‖
          ≤ ∫ x : AddCircle (1 : ℝ), ‖f x - P x‖ ∂AddCircle.haarAddCircle :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _x : AddCircle (1 : ℝ), ‖f - P‖ ∂AddCircle.haarAddCircle := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (MeasureTheory.integrable_const _)
              (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (f - P) x)
        _ = ‖f - P‖ := by simp
    exact lt_of_le_of_lt hnorm_le hP_norm
  rw [dist_eq_norm]
  calc ‖(∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
        ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle‖
      = ‖((∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          (∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ)) +
          (((∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
            ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle) +
          ((∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle) -
            ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle))‖ := by ring_nf
    _ ≤ ‖(∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          (∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ)‖ +
        (‖(∑ n ∈ Finset.range N, P (s n : AddCircle (1 : ℝ))) / (N : ℂ) -
          ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle‖ +
        ‖(∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle) -
          ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle‖) := by
      exact le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

private lemma koksma_tendsto_cesaro_continuous_real (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => koksma_weylSum s h N / (N : ℂ)) Filter.atTop (nhds 0))
    (f : C(AddCircle (1 : ℝ), ℝ)) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℝ))
      Filter.atTop
      (nhds (∫ x : AddCircle (1 : ℝ), f x)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let fc : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hlim : Filter.Tendsto
      (fun N : ℕ => ((∑ n ∈ Finset.range N, fc (s n : AddCircle (1 : ℝ))) / (N : ℂ)).re)
      Filter.atTop
      (nhds (∫ x : AddCircle (1 : ℝ), fc x ∂AddCircle.haarAddCircle).re) :=
    (Complex.continuous_re.tendsto _).comp (koksma_tendsto_cesaro_continuous s hweyl fc)
  have hfn : (fun N : ℕ =>
      ((∑ n ∈ Finset.range N, fc (s n : AddCircle (1 : ℝ))) / (N : ℂ)).re) =
      (fun N : ℕ => (∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ))) / (N : ℝ)) := by
    ext N
    have hsum : (∑ n ∈ Finset.range N, fc (s n : AddCircle (1 : ℝ))) =
        ((∑ n ∈ Finset.range N, f (s n : AddCircle (1 : ℝ)) : ℝ) : ℂ) := by
      simp [fc]
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hint : (∫ x : AddCircle (1 : ℝ), fc x ∂AddCircle.haarAddCircle).re =
      ∫ x : AddCircle (1 : ℝ), f x := by
    have hfc_int : MeasureTheory.Integrable fc AddCircle.haarAddCircle :=
      fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace fc)
    have hcomm := Complex.reCLM.integral_comp_comm hfc_int
    change (∫ x : AddCircle (1 : ℝ), fc x ∂AddCircle.haarAddCircle).re = _
    rw [show (∫ x : AddCircle (1 : ℝ), fc x ∂AddCircle.haarAddCircle).re =
        Complex.reCLM (∫ x : AddCircle (1 : ℝ), fc x ∂AddCircle.haarAddCircle) from rfl,
      ← hcomm]
    simp only [Complex.reCLM_apply, fc, ContinuousMap.coe_mk, Complex.ofReal_re,
      AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [hfn, hint] at hlim
  exact hlim

private noncomputable def koksma_trap (u v δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - u) / δ) ((v - t) / δ)))

private lemma koksma_trap_continuous (u v δ : ℝ) : Continuous (koksma_trap u v δ) := by
  unfold koksma_trap
  fun_prop

private lemma koksma_trap_nonneg (u v δ t : ℝ) : 0 ≤ koksma_trap u v δ t :=
  le_max_left 0 _

private lemma koksma_trap_le_one (u v δ t : ℝ) : koksma_trap u v δ t ≤ 1 := by
  unfold koksma_trap
  exact max_le zero_le_one (min_le_left _ _)

private lemma koksma_trap_eq_zero_of_le {u v δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ u) :
    koksma_trap u v δ t = 0 := by
  unfold koksma_trap
  have h1 : (t - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1))

private lemma koksma_trap_eq_zero_of_ge {u v δ t : ℝ} (hδ : 0 < δ) (ht : v ≤ t) :
    koksma_trap u v δ t = 0 := by
  unfold koksma_trap
  have h1 : (v - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1))

private lemma koksma_trap_eq_one_of_mem {u v δ t : ℝ} (hδ : 0 < δ)
    (ht1 : u + δ ≤ t) (ht2 : t ≤ v - δ) :
    koksma_trap u v δ t = 1 := by
  unfold koksma_trap
  have h1 : 1 ≤ (t - u) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ (v - t) / δ := (one_le_div hδ).mpr (by linarith)
  have hmin : min 1 (min ((t - u) / δ) ((v - t) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [hmin]
  norm_num

private lemma koksma_integral_trap_ge {a u v δ : ℝ} (hδ : 0 < δ)
    (ha : a ≤ u) (huv : u + δ ≤ v - δ) (hb : v ≤ a + 1) :
    v - u - 2 * δ ≤ ∫ t in a..(a + 1), koksma_trap u v δ t := by
  have hcont : Continuous (koksma_trap u v δ) := koksma_trap_continuous u v δ
  have hsplit1 : ∫ t in a..(a + 1), koksma_trap u v δ t =
      (∫ t in a..(u + δ), koksma_trap u v δ t) +
        ∫ t in (u + δ)..(a + 1), koksma_trap u v δ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in (u + δ)..(a + 1), koksma_trap u v δ t =
      (∫ t in (u + δ)..(v - δ), koksma_trap u v δ t) +
        ∫ t in (v - δ)..(a + 1), koksma_trap u v δ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hnn1 : 0 ≤ ∫ t in a..(u + δ), koksma_trap u v δ t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => koksma_trap_nonneg u v δ t
  have hnn3 : 0 ≤ ∫ t in (v - δ)..(a + 1), koksma_trap u v δ t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => koksma_trap_nonneg u v δ t
  have hmid : ∫ t in (u + δ)..(v - δ), koksma_trap u v δ t = v - u - 2 * δ := by
    have hcongr : ∫ t in (u + δ)..(v - δ), koksma_trap u v δ t =
        ∫ _t in (u + δ)..(v - δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le huv] at ht
      exact koksma_trap_eq_one_of_mem hδ ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  linarith

private lemma koksma_integral_trap_le {a u v δ : ℝ} (hδ : 0 < δ)
    (ha : a ≤ u) (huv : u ≤ v) (hb : v ≤ a + 1) :
    ∫ t in a..(a + 1), koksma_trap u v δ t ≤ v - u := by
  have hcont : Continuous (koksma_trap u v δ) := koksma_trap_continuous u v δ
  have hsplit1 : ∫ t in a..(a + 1), koksma_trap u v δ t =
      (∫ t in a..u, koksma_trap u v δ t) + ∫ t in u..(a + 1), koksma_trap u v δ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in u..(a + 1), koksma_trap u v δ t =
      (∫ t in u..v, koksma_trap u v δ t) + ∫ t in v..(a + 1), koksma_trap u v δ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hz1 : ∫ t in a..u, koksma_trap u v δ t = 0 := by
    have hcongr : ∫ t in a..u, koksma_trap u v δ t = ∫ _t in a..u, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ha] at ht
      exact koksma_trap_eq_zero_of_le hδ ht.2
    rw [hcongr, intervalIntegral.integral_zero]
  have hz3 : ∫ t in v..(a + 1), koksma_trap u v δ t = 0 := by
    have hcongr : ∫ t in v..(a + 1), koksma_trap u v δ t = ∫ _t in v..(a + 1), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hb] at ht
      exact koksma_trap_eq_zero_of_ge hδ ht.1
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : ∫ t in u..v, koksma_trap u v δ t ≤ v - u := by
    calc ∫ t in u..v, koksma_trap u v δ t
        ≤ ∫ _t in u..v, (1 : ℝ) :=
          intervalIntegral.integral_mono_on huv (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => koksma_trap_le_one u v δ t
      _ = v - u := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

private lemma koksma_weyl_criterion (s : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => koksma_weylSum s h N / (N : ℂ)) Filter.atTop (nhds 0)) :
    IsEquidistributedModuloOne s := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  change ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc 0 1 →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc c d)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((d - c) / (1 - 0)))
  intro c d hcd hsub
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hd1 : d ≤ 1 := (hsub ⟨hcd, le_rfl⟩).2
  have hval : (d - c) / (1 - 0 : ℝ) = d - c := by ring
  rw [hval]
  by_cases hfull : d - c = 1
  · have hc_eq : c = 0 := by linarith
    have hd_eq : d = 1 := by linarith
    subst hc_eq; subst hd_eq
    rw [show (1 - 0 : ℝ) = 1 by ring]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hfilt : (Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc (0 : ℝ) 1) =
        Finset.range N := by
      refine Finset.filter_true_of_mem fun m _ => ?_
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [hfilt, Finset.card_range]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hN0).symm
  · have hlt1 : d - c < 1 := lt_of_le_of_ne (by linarith) hfull
    rw [Metric.tendsto_atTop]
    intro ε hε
    let freq : ℕ → ℝ := fun N =>
      (((Finset.range N).filter (fun m => Int.fract (s m) ∈ Set.Icc c d)).card : ℝ) / (N : ℝ)
    have hfreq_sum : ∀ N : ℕ, freq N =
        (∑ m ∈ Finset.range N, (if Int.fract (s m) ∈ Set.Icc c d then (1 : ℝ) else 0)) / (N : ℝ) := by
      intro N
      simp [freq, Finset.sum_boole]
    -- Upper bound: eventually freq N < d - c + ε
    have hev_hi : ∀ᶠ N : ℕ in Filter.atTop, freq N < d - c + ε := by
      let δ : ℝ := min (ε / 4) ((1 - (d - c)) / 4)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
      have hδ_gap : δ ≤ (1 - (d - c)) / 4 := min_le_right _ _
      let a : ℝ := c - 2 * δ
      let u : ℝ := c - δ
      let v : ℝ := d + δ
      have hau : a ≤ u := by dsimp [a, u]; linarith
      have huv : u ≤ v := by dsimp [u, v]; linarith
      have hvb : v ≤ a + 1 := by dsimp [a, v]; linarith
      have hper : koksma_trap u v δ a = koksma_trap u v δ (a + 1) := by
        rw [koksma_trap_eq_zero_of_le hδ_pos hau, koksma_trap_eq_zero_of_ge hδ_pos hvb]
      let fHi : C(AddCircle (1 : ℝ), ℝ) :=
        ⟨AddCircle.liftIoc (1 : ℝ) a (koksma_trap u v δ),
          AddCircle.liftIoc_continuous hper (koksma_trap_continuous u v δ).continuousOn⟩
      have hlim_hi := koksma_tendsto_cesaro_continuous_real s hweyl fHi
      have hint_hi : ∫ x : AddCircle (1 : ℝ), fHi x ≤ d - c + ε / 2 := by
        change ∫ x : AddCircle (1 : ℝ), AddCircle.liftIoc (1 : ℝ) a (koksma_trap u v δ) x ≤ _
        rw [AddCircle.integral_liftIoc_eq_intervalIntegral]
        have hle := koksma_integral_trap_le hδ_pos hau huv hvb
        dsimp [u, v] at hle
        linarith
      have hev := (tendsto_order.mp hlim_hi).2 (d - c + ε) (by linarith)
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN_hi hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hpt : ∀ m : ℕ,
          (if Int.fract (s m) ∈ Set.Icc c d then (1 : ℝ) else 0) ≤
            fHi (s m : AddCircle (1 : ℝ)) := by
        intro m
        split_ifs with hm
        · have hmem : Int.fract (s m) ∈ Set.Icc a (a + 1) := by
            refine ⟨by dsimp [a]; linarith [hm.1], by dsimp [a]; linarith [hm.2]⟩
          change (1 : ℝ) ≤ AddCircle.liftIoc (1 : ℝ) a (koksma_trap u v δ) (s m : AddCircle (1 : ℝ))
          rw [koksma_coe_eq_coe_fract, koksma_liftIoc_coe_Icc hper hmem,
            koksma_trap_eq_one_of_mem hδ_pos (by dsimp [u]; linarith [hm.1])
              (by dsimp [v]; linarith [hm.2])]
        · change (0 : ℝ) ≤ AddCircle.liftIoc (1 : ℝ) a (koksma_trap u v δ) (s m : AddCircle (1 : ℝ))
          exact koksma_trap_nonneg u v δ _
      have hle_avg : freq N ≤
          (∑ m ∈ Finset.range N, fHi (s m : AddCircle (1 : ℝ))) / (N : ℝ) := by
        rw [hfreq_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hpt m) hN_pos.le
      exact lt_of_le_of_lt hle_avg hN_hi
    -- Lower bound: eventually d - c - ε < freq N
    have hev_lo : ∀ᶠ N : ℕ in Filter.atTop, d - c - ε < freq N := by
      by_cases hsmall : d - c ≤ ε / 2
      · filter_upwards with N
        have hnn : 0 ≤ freq N := by dsimp [freq]; positivity
        linarith
      · push Not at hsmall
        let δ : ℝ := ε / 4
        have hδ_pos : 0 < δ := by positivity
        have hper : koksma_trap c d δ 0 = koksma_trap c d δ (0 + 1) := by
          rw [zero_add, koksma_trap_eq_zero_of_le hδ_pos hc0,
            koksma_trap_eq_zero_of_ge hδ_pos hd1]
        let fLo : C(AddCircle (1 : ℝ), ℝ) :=
          ⟨AddCircle.liftIoc (1 : ℝ) 0 (koksma_trap c d δ),
            AddCircle.liftIoc_continuous hper (koksma_trap_continuous c d δ).continuousOn⟩
        have hlim_lo := koksma_tendsto_cesaro_continuous_real s hweyl fLo
        have hint_lo : d - c - ε / 2 ≤ ∫ x : AddCircle (1 : ℝ), fLo x := by
          change _ ≤ ∫ x : AddCircle (1 : ℝ), AddCircle.liftIoc (1 : ℝ) 0 (koksma_trap c d δ) x
          rw [AddCircle.integral_liftIoc_eq_intervalIntegral]
          have hge := koksma_integral_trap_ge (a := 0) (u := c) (v := d) hδ_pos hc0
            (by dsimp [δ]; linarith) (by linarith)
          dsimp [δ] at hge
          linarith
        have hev := (tendsto_order.mp hlim_lo).1 (d - c - ε) (by linarith)
        filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN_lo hN1
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hpt : ∀ m : ℕ,
            fLo (s m : AddCircle (1 : ℝ)) ≤
              (if Int.fract (s m) ∈ Set.Icc c d then (1 : ℝ) else 0) := by
          intro m
          have hmem : Int.fract (s m) ∈ Set.Icc (0 : ℝ) (0 + 1) := by
            rw [zero_add]
            exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          change AddCircle.liftIoc (1 : ℝ) 0 (koksma_trap c d δ) (s m : AddCircle (1 : ℝ)) ≤ _
          rw [koksma_coe_eq_coe_fract, koksma_liftIoc_coe_Icc hper hmem]
          split_ifs with hm
          · exact koksma_trap_le_one c d δ _
          · rcases not_and_or.mp hm with hlt | hgt
            · rw [koksma_trap_eq_zero_of_le hδ_pos (le_of_not_ge hlt)]
            · rw [koksma_trap_eq_zero_of_ge hδ_pos (le_of_not_ge hgt)]
        have hle_avg : (∑ m ∈ Finset.range N, fLo (s m : AddCircle (1 : ℝ))) / (N : ℝ) ≤
            freq N := by
          rw [hfreq_sum]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hpt m) hN_pos.le
        exact lt_of_lt_of_le hN_lo hle_avg
    rcases Filter.eventually_atTop.mp (hev_lo.and hev_hi) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨hlo, hhi⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/- ### Part 2: L² moment bound and Borel-Cantelli for Koksma's metric theorem -/

private lemma koksma_norm_sq_exp_sum (θ : ℕ → ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, Complex.exp ((θ n : ℂ) * Complex.I)‖ ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.cos (θ j - θ k) := by
  let z : ℂ := ∑ n ∈ Finset.range N, Complex.exp ((θ n : ℂ) * Complex.I)
  have hre : z.re = ∑ n ∈ Finset.range N, Real.cos (θ n) := by
    simp [z, Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  have him : z.im = ∑ n ∈ Finset.range N, Real.sin (θ n) := by
    simp [z, Complex.im_sum, Complex.exp_ofReal_mul_I_im]
  calc ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
    _ = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    _ = (∑ j ∈ Finset.range N, Real.cos (θ j)) * (∑ k ∈ Finset.range N, Real.cos (θ k)) +
        (∑ j ∈ Finset.range N, Real.sin (θ j)) * (∑ k ∈ Finset.range N, Real.sin (θ k)) := by
      rw [hre, him]
    _ = (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.cos (θ j) * Real.cos (θ k)) +
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.sin (θ j) * Real.sin (θ k)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Real.cos (θ j) * Real.cos (θ k) + Real.sin (θ j) * Real.sin (θ k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.cos (θ j - θ k) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      exact (Real.cos_sub (θ j) (θ k)).symm

private lemma koksma_integral_cos_mul_le (m : ℤ) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ ξ in (m : ℝ)..((m : ℝ) + 1), Real.cos (ω * ξ) ≤ 2 / |ω| := by
  have hcomp : ∫ ξ in (m : ℝ)..((m : ℝ) + 1), Real.cos (ω * ξ) =
      ω⁻¹ * (Real.sin (ω * ((m : ℝ) + 1)) - Real.sin (ω * (m : ℝ))) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hω, smul_eq_mul, integral_cos]
  rw [hcomp]
  calc ω⁻¹ * (Real.sin (ω * ((m : ℝ) + 1)) - Real.sin (ω * (m : ℝ)))
      ≤ |ω⁻¹ * (Real.sin (ω * ((m : ℝ) + 1)) - Real.sin (ω * (m : ℝ)))| := le_abs_self _
    _ = |Real.sin (ω * ((m : ℝ) + 1)) - Real.sin (ω * (m : ℝ))| / |ω| := by
      rw [abs_mul, abs_inv, inv_mul_eq_div]
    _ ≤ (|Real.sin (ω * ((m : ℝ) + 1))| + |Real.sin (ω * (m : ℝ))|) / |ω| :=
      div_le_div_of_nonneg_right (abs_sub _ _) (abs_nonneg ω)
    _ ≤ (1 + 1) / |ω| :=
      div_le_div_of_nonneg_right (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
        (abs_nonneg ω)
    _ = 2 / |ω| := by norm_num

private lemma koksma_pow_diff_ge {α : ℝ} (hα : 1 < α) {j k : ℕ} (hjk : j ≠ k) :
    α ^ (max j k) * (α - 1) ≤ |α ^ (j + 1) - α ^ (k + 1)| := by
  have hα0 : 0 < α := by linarith
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [max_eq_right hlt.le, abs_sub_comm]
    have hpow : α ^ (j + 1) ≤ α ^ k :=
      pow_le_pow_right₀ hα.le (Nat.succ_le_of_lt hlt)
    have hpow2 : α ^ (j + 1) ≤ α ^ (k + 1) :=
      pow_le_pow_right₀ hα.le (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow2), pow_succ]
    linarith
  · rw [max_eq_left hgt.le]
    have hpow : α ^ (k + 1) ≤ α ^ j :=
      pow_le_pow_right₀ hα.le (Nat.succ_le_of_lt hgt)
    have hpow2 : α ^ (k + 1) ≤ α ^ (j + 1) :=
      pow_le_pow_right₀ hα.le (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow2), pow_succ]
    linarith

private lemma koksma_l2_bound (α : ℝ) (hα : 1 < α) (m : ℤ) (h : ℤ) (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
        ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h N‖ ^ 2 ≤ (N : ℝ) + C := by
  have hα0 : 0 < α := by linarith
  have hinv_nonneg : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hinv_lt : ‖α⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hinv_nonneg]
    exact inv_lt_one_of_one_lt₀ hα
  have hsumm : Summable (fun j : ℕ => (j : ℝ) * (α⁻¹) ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (k := 1) hinv_lt
  refine ⟨2 * (α - 1)⁻¹ * (∑' j : ℕ, (j : ℝ) * (α⁻¹) ^ j), ?_, fun N => ?_⟩
  · have htsum_nn : 0 ≤ ∑' j : ℕ, (j : ℝ) * (α⁻¹) ^ j :=
      tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hinv_nonneg j)
    have hsub_pos : 0 < α - 1 := by linarith
    positivity
  · have hpoint : ∀ ξ : ℝ,
        ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h N‖ ^ 2 =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))) * ξ) := by
      intro ξ
      have hexp : koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h N =
          ∑ n ∈ Finset.range N,
            Complex.exp (((2 * Real.pi * (h : ℝ) * (ξ * α ^ (n + 1)) : ℝ) : ℂ) * Complex.I) := by
        unfold koksma_weylSum
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 1
        push_cast
        ring
      rw [hexp, koksma_norm_sq_exp_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ j ∈ Finset.range N,
          ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
            ∑ k ∈ Finset.range N,
              Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))) * ξ) =
          ∑ k ∈ Finset.range N,
            ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
              Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))) * ξ) := by
        intro j _
        exact intervalIntegral.integral_finsetSum fun k _ =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner]
      have hterm : ∀ j k : ℕ,
          ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
            Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))) * ξ) ≤
            (if j = k then (1 : ℝ) else 0) +
            (if k < j then (α - 1)⁻¹ * (α⁻¹) ^ j else 0) +
            (if j < k then (α - 1)⁻¹ * (α⁻¹) ^ k else 0) := by
        intro j k
        by_cases hjk : j = k
        · subst hjk
          simp only [sub_self, mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
            smul_eq_mul, mul_one, ↓reduceIte, lt_self_iff_false, add_zero]
          linarith
        · have hdiff : α ^ (max j k) * (α - 1) ≤ |α ^ (j + 1) - α ^ (k + 1)| :=
            koksma_pow_diff_ge hα hjk
          have hdiff_pos : 0 < |α ^ (j + 1) - α ^ (k + 1)| :=
            lt_of_lt_of_le (mul_pos (pow_pos hα0 _) (by linarith)) hdiff
          have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
          have hh_ge : (1 : ℝ) ≤ |(h : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |h| := Int.one_le_abs hh
            exact_mod_cast h1
          let ω : ℝ := 2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))
          have hω_abs : 2 * (α ^ (max j k) * (α - 1)) ≤ |ω| := by
            have hω_eq : |ω| = 2 * Real.pi * |(h : ℝ)| * |α ^ (j + 1) - α ^ (k + 1)| := by
              dsimp [ω]
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos]
            rw [hω_eq]
            have h1 : (2 : ℝ) ≤ 2 * Real.pi * |(h : ℝ)| := by nlinarith
            have h2 : 0 ≤ α ^ (max j k) * (α - 1) := by
              exact mul_nonneg (pow_nonneg hα0.le _) (by linarith)
            calc 2 * (α ^ (max j k) * (α - 1))
                ≤ (2 * Real.pi * |(h : ℝ)|) * (α ^ (max j k) * (α - 1)) :=
                  mul_le_mul_of_nonneg_right h1 h2
              _ ≤ (2 * Real.pi * |(h : ℝ)|) * |α ^ (j + 1) - α ^ (k + 1)| :=
                  mul_le_mul_of_nonneg_left hdiff (by linarith)
          have hω_ne : ω ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at hω_abs
            have : 0 < 2 * (α ^ (max j k) * (α - 1)) :=
              mul_pos (by positivity) (mul_pos (pow_pos hα0 _) (by linarith))
            linarith
          have hbound : ∫ ξ in (m : ℝ)..((m : ℝ) + 1), Real.cos (ω * ξ) ≤
              (α - 1)⁻¹ * (α⁻¹) ^ (max j k) := by
            calc ∫ ξ in (m : ℝ)..((m : ℝ) + 1), Real.cos (ω * ξ)
                ≤ 2 / |ω| := koksma_integral_cos_mul_le m hω_ne
              _ ≤ 2 / (2 * (α ^ (max j k) * (α - 1))) :=
                  div_le_div_of_nonneg_left (by positivity)
                    (mul_pos (by positivity) (mul_pos (pow_pos hα0 _) (by linarith))) hω_abs
              _ = (α - 1)⁻¹ * (α⁻¹) ^ (max j k) := by
                  rw [inv_pow]
                  have hsub_ne : α - 1 ≠ 0 := by linarith
                  have hpow_ne : α ^ (max j k) ≠ 0 := pow_ne_zero _ hα0.ne'
                  field_simp
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hnotgt : ¬ k < j := not_lt_of_ge hlt.le
            simp only [hjk, hnotgt, hlt, ↓reduceIte, zero_add, add_zero]
            simpa [max_eq_right hlt.le] using hbound
          · have hnotlt : ¬ j < k := not_lt_of_ge hgt.le
            simp only [hjk, hgt, hnotlt, ↓reduceIte, zero_add, add_zero]
            simpa [max_eq_left hgt.le] using hbound
      have hsum_le :
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
              Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))) * ξ) ≤
          (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j = k then (1 : ℝ) else 0) +
          (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            if k < j then (α - 1)⁻¹ * (α⁻¹) ^ j else 0) +
          (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            if j < k then (α - 1)⁻¹ * (α⁻¹) ^ k else 0) := by
        calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
                Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ (j + 1) - α ^ (k + 1))) * ξ)
            ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
                ((if j = k then (1 : ℝ) else 0) +
                (if k < j then (α - 1)⁻¹ * (α⁻¹) ^ j else 0) +
                (if j < k then (α - 1)⁻¹ * (α⁻¹) ^ k else 0)) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
          _ = _ := by
              simp only [Finset.sum_add_distrib]
      have hdiag : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (if j = k then (1 : ℝ) else 0) = (N : ℝ) := by
        have h1 : ∀ j ∈ Finset.range N,
            ∑ k ∈ Finset.range N, (if j = k then (1 : ℝ) else 0) = 1 := by
          intro j hj
          rw [Finset.sum_ite_eq _ j (fun _ => (1 : ℝ)), if_pos hj]
        rw [Finset.sum_congr rfl h1]
        simp
      have htri : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (if k < j then (α - 1)⁻¹ * (α⁻¹) ^ j else 0) ≤
          (α - 1)⁻¹ * (∑' j : ℕ, (j : ℝ) * (α⁻¹) ^ j) := by
        have h1 : ∀ j ∈ Finset.range N,
            ∑ k ∈ Finset.range N, (if k < j then (α - 1)⁻¹ * (α⁻¹) ^ j else 0) =
              (α - 1)⁻¹ * ((j : ℝ) * (α⁻¹) ^ j) := by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range N).filter (fun k => k < j) = Finset.range j := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
        exact hsumm.sum_le_tsum (Finset.range N) fun j _ =>
          mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hinv_nonneg j)
      have htri2 : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (if j < k then (α - 1)⁻¹ * (α⁻¹) ^ k else 0) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (if k < j then (α - 1)⁻¹ * (α⁻¹) ^ j else 0) :=
        Finset.sum_comm
      linarith
    · intro j _
      exact (continuous_finsetSum _ fun k _ =>
        Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

private lemma koksma_tendsto_of_squares (s : ℕ → ℝ) (h : ℤ)
    (hsq : Filter.Tendsto
      (fun k : ℕ => koksma_weylSum s h ((k + 1) ^ 2) / (((k + 1) ^ 2 : ℕ) : ℂ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N : ℕ => koksma_weylSum s h N / (N : ℂ))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hsq ⊢
  have hsqrt_top : Filter.Tendsto (fun N : ℕ => Nat.sqrt N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun N hN => ?_⟩
    exact Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hsub_top : Filter.Tendsto (fun N : ℕ => Nat.sqrt N - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    rcases (Filter.tendsto_atTop_atTop.mp hsqrt_top) (b + 1) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have := hN₀ N hN
    omega
  have h1 : Filter.Tendsto
      (fun N : ℕ => ‖koksma_weylSum s h ((Nat.sqrt N - 1 + 1) ^ 2) /
        (((Nat.sqrt N - 1 + 1) ^ 2 : ℕ) : ℂ)‖)
      Filter.atTop (nhds 0) := hsq.comp hsub_top
  have h2 : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / ((Nat.sqrt N : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hinv.comp hsqrt_top
  have hrhs : Filter.Tendsto
      (fun N : ℕ => ‖koksma_weylSum s h ((Nat.sqrt N - 1 + 1) ^ 2) /
        (((Nat.sqrt N - 1 + 1) ^ 2 : ℕ) : ℂ)‖ + (2 : ℝ) / ((Nat.sqrt N : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hrhs
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  let m : ℕ := Nat.sqrt N
  have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by simpa using hN)
  have hm_eq : m - 1 + 1 = m := by omega
  have hm2_le : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have hlt_succ : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  have hdiff_nat : N - m ^ 2 ≤ 2 * m := by
    have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m ^ 2 by positivity)
  have hm2_le_real : ((m ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm2_le
  have hsplit : koksma_weylSum s h N =
      koksma_weylSum s h (m ^ 2) +
        ∑ n ∈ Finset.Ico (m ^ 2) N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (s n : ℂ)) := by
    unfold koksma_weylSum
    exact (Finset.sum_range_add_sum_Ico _ hm2_le).symm
  have htail : ‖∑ n ∈ Finset.Ico (m ^ 2) N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (s n : ℂ))‖ ≤ 2 * (m : ℝ) := by
    calc ‖∑ n ∈ Finset.Ico (m ^ 2) N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (s n : ℂ))‖
        ≤ ∑ n ∈ Finset.Ico (m ^ 2) N,
            ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (s n : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Ico (m ^ 2) N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have harg : 2 * Real.pi * Complex.I * (h : ℂ) * (s n : ℂ) =
              ((2 * Real.pi * (h : ℝ) * s n : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = ((N - m ^ 2 : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ 2 * (m : ℝ) := by exact_mod_cast hdiff_nat
  have hnorm_sum : ‖koksma_weylSum s h N‖ ≤ ‖koksma_weylSum s h (m ^ 2)‖ + 2 * (m : ℝ) := by
    rw [hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add le_rfl htail)
  change ‖koksma_weylSum s h N / (N : ℂ)‖ ≤
    ‖koksma_weylSum s h ((m - 1 + 1) ^ 2) / (((m - 1 + 1) ^ 2 : ℕ) : ℂ)‖ + 2 / (m : ℝ)
  rw [hm_eq, norm_div, Complex.norm_natCast, norm_div, Complex.norm_natCast]
  calc ‖koksma_weylSum s h N‖ / (N : ℝ)
      ≤ (‖koksma_weylSum s h (m ^ 2)‖ + 2 * (m : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hnorm_sum (by positivity)
    _ ≤ (‖koksma_weylSum s h (m ^ 2)‖ + 2 * (m : ℝ)) / ((m ^ 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm2_pos hm2_le_real
    _ = ‖koksma_weylSum s h (m ^ 2)‖ / ((m ^ 2 : ℕ) : ℝ) + 2 / (m : ℝ) := by
        rw [add_div, Nat.cast_pow]
        congr 1
        field_simp

private lemma koksma_ae_weyl_on_Ioc (α : ℝ) (hα : 1 < α) (m : ℤ) (h : ℤ) (hh : h ≠ 0) :
    ∀ᵐ ξ ∂(MeasureTheory.volume.restrict (Set.Ioc (m : ℝ) ((m : ℝ) + 1))),
      Filter.Tendsto
        (fun N : ℕ => koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h N / (N : ℂ))
        Filter.atTop (nhds 0) := by
  let μ : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.restrict (Set.Ioc (m : ℝ) ((m : ℝ) + 1))
  rcases koksma_l2_bound α hα m h hh with ⟨C, hC_nn, hC_bound⟩
  let g : ℕ → ℝ → ℝ := fun k ξ =>
    ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2) /
      (((k + 1) ^ 2 : ℕ) : ℂ)‖ ^ 2
  have hg_cont : ∀ k : ℕ, Continuous (g k) := by
    intro k
    have hweyl_cont : Continuous (fun ξ : ℝ =>
        koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2)) := by
      unfold koksma_weylSum
      refine continuous_finsetSum _ fun n _ => ?_
      fun_prop
    exact ((hweyl_cont.div_const _).norm).pow 2
  have hg_int : ∀ k : ℕ, MeasureTheory.Integrable (g k) μ := by
    intro k
    have hint_Icc : MeasureTheory.IntegrableOn (g k) (Set.Icc (m : ℝ) ((m : ℝ) + 1))
        MeasureTheory.volume :=
      (hg_cont k).continuousOn.integrableOn_Icc
    exact hint_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_bound : ∀ k : ℕ,
      ∫⁻ ξ, ENNReal.ofReal (g k ξ) ∂μ ≤ ENNReal.ofReal ((1 + C) / ((k + 1 : ℝ) ^ 2)) := by
    intro k
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hg_int k)
      (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : ∀ ξ : ℝ,
        g k ξ = ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2)‖ ^ 2 /
          ((((k + 1) ^ 2 : ℕ) : ℝ) ^ 2) := by
      intro ξ
      dsimp [g]
      rw [norm_div, Complex.norm_natCast, div_pow]
    simp_rw [hdiv]
    rw [MeasureTheory.integral_div]
    have hIoc_eq : ∫ ξ, ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2)‖ ^ 2 ∂μ =
        ∫ ξ in (m : ℝ)..((m : ℝ) + 1),
          ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2)‖ ^ 2 := by
      exact (intervalIntegral.integral_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)).symm
    rw [hIoc_eq]
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hk1_ge : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
    have hnum := hC_bound ((k + 1) ^ 2)
    have hdenom_pos : (0 : ℝ) < ((((k + 1) ^ 2 : ℕ) : ℝ) ^ 2) := by positivity
    calc (∫ ξ in (m : ℝ)..((m : ℝ) + 1),
            ‖koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2)‖ ^ 2) /
          ((((k + 1) ^ 2 : ℕ) : ℝ) ^ 2)
        ≤ ((((k + 1) ^ 2 : ℕ) : ℝ) + C) / ((((k + 1) ^ 2 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum hdenom_pos.le
      _ = ((k + 1 : ℝ) ^ 2 + C) / ((k + 1 : ℝ) ^ 2 * (k + 1 : ℝ) ^ 2) := by
          push_cast; ring
      _ ≤ ((k + 1 : ℝ) ^ 2 + C * (k + 1 : ℝ) ^ 2) / ((k + 1 : ℝ) ^ 2 * (k + 1 : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : C ≤ C * (k + 1 : ℝ) ^ 2 := le_mul_of_one_le_right hC_nn hk1_ge
          linarith
      _ = (1 + C) / ((k + 1 : ℝ) ^ 2) := by
          have hk2_ne : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp
  have hsumm_p : Summable (fun k : ℕ => (1 + C) / ((k + 1 : ℝ) ^ 2)) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    have hmul : Summable (fun k : ℕ => (1 + C) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      hshift.mul_left (1 + C)
    refine hmul.congr fun k => ?_
    push_cast
    rw [div_eq_mul_inv]
  have hlint_lt_top :
      ∫⁻ ξ, (∑' k : ℕ, ENNReal.ofReal (g k ξ)) ∂μ < ⊤ := by
    rw [MeasureTheory.lintegral_tsum fun k => ((hg_cont k).measurable.ennreal_ofReal).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ ξ, ENNReal.ofReal (g k ξ) ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal ((1 + C) / ((k + 1 : ℝ) ^ 2)) :=
          ENNReal.tsum_le_tsum hg_bound
      _ = ENNReal.ofReal (∑' k : ℕ, (1 + C) / ((k + 1 : ℝ) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm_p).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hmeas_tsum : Measurable (fun ξ : ℝ => ∑' k : ℕ, ENNReal.ofReal (g k ξ)) :=
    Measurable.tsum fun k => (hg_cont k).measurable.ennreal_ofReal
  have hae_fin : ∀ᵐ ξ ∂μ, (∑' k : ℕ, ENNReal.ofReal (g k ξ)) < ⊤ :=
    MeasureTheory.ae_lt_top hmeas_tsum hlint_lt_top.ne
  filter_upwards [hae_fin] with ξ hξ_lt
  have hsumm_g : Summable (fun k : ℕ => g k ξ) := by
    have htr := ENNReal.summable_toReal hξ_lt.ne
    refine htr.congr fun k => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have hlim_g : Filter.Tendsto (fun k : ℕ => g k ξ) Filter.atTop (nhds 0) :=
    hsumm_g.tendsto_atTop_zero
  have hlim_sq : Filter.Tendsto
      (fun k : ℕ => koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h ((k + 1) ^ 2) /
        (((k + 1) ^ 2 : ℕ) : ℂ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_g
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact koksma_tendsto_of_squares (fun n : ℕ => ξ * α ^ (n + 1)) h hlim_sq

theorem problem_10_61.variants.almost_every (α : ℝ) (hα : 1 < α) :
    ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
  have hae_Ioc : ∀ m : ℤ,
      ∀ᵐ ξ ∂(MeasureTheory.volume.restrict (Set.Ioc (m : ℝ) ((m : ℝ) + 1))),
        IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
    intro m
    have hall : ∀ᵐ ξ ∂(MeasureTheory.volume.restrict (Set.Ioc (m : ℝ) ((m : ℝ) + 1))),
        ∀ h : ℤ, h ≠ 0 →
          Filter.Tendsto
            (fun N : ℕ => koksma_weylSum (fun n : ℕ => ξ * α ^ (n + 1)) h N / (N : ℂ))
            Filter.atTop (nhds 0) := by
      rw [MeasureTheory.ae_all_iff]
      intro h
      by_cases hh : h = 0
      · exact Filter.Eventually.of_forall fun _ hne => absurd hh hne
      · filter_upwards [koksma_ae_weyl_on_Ioc α hα m h hh] with ξ hξ _
        exact hξ
    filter_upwards [hall] with ξ hξ
    exact koksma_weyl_criterion (fun n : ℕ => ξ * α ^ (n + 1)) hξ
  rw [MeasureTheory.ae_iff]
  let bad : Set ℝ := {ξ : ℝ | ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1)}
  have hcover : bad ⊆ ⋃ m : ℤ, bad ∩ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
    intro ξ hξ
    refine Set.mem_iUnion.mpr ⟨⌈ξ⌉ - 1, hξ, ?_⟩
    refine ⟨?_, ?_⟩
    · push_cast
      linarith [Int.ceil_lt_add_one ξ]
    · push_cast
      have : (⌈ξ⌉ : ℝ) - 1 + 1 = (⌈ξ⌉ : ℝ) := by ring
      rw [this]
      exact Int.le_ceil ξ
  refine MeasureTheory.measure_mono_null hcover (MeasureTheory.measure_iUnion_null fun m => ?_)
  have hm := hae_Ioc m
  rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply'] at hm
  · exact hm
  · exact measurableSet_Ioc

end OpenProofs.Bugeaud61
