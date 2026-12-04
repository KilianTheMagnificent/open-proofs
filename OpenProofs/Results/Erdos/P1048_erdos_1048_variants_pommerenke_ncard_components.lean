import FormalConjectures.ErdosProblems.«1048»
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# `Erdos1048.erdos_1048.variants.pommerenke_ncard_components`

Upstream: `Erdos1048.erdos_1048.variants.pommerenke_ncard_components` (category research solved), `FormalConjectures/ErdosProblems/1048.lean` line 67.
Proof idea: For `r > 1` and `n ≥ 1`, the closed disk `B = closedBall (r ^ n : ℂ) 1` lies strictly in the right half-plane (`w.re ≥ r ^ n - 1 > 0`), so `Complex.log` is continuous on `B`. For each `k : Fin n`, the continuous map `φ_k(w) = exp((log w + 2πik) / n)` sends the compact connected set `B` onto a compact (hence closed) connected subset `K_k ⊆ levelSet (X ^ n - C (r ^ n))` satisfying `(φ_k w) ^ n = w`. The sets `K_0, ..., K_{n-1}` are nonempty, pairwise disjoint (since `z = φ_k w` determines `w = z ^ n` and hence `k mod n`), and cover `levelSet (X ^ n - C (r ^ n))` (since any `z` with `z ^ n ∈ B` differs from `φ_0 (z ^ n)` by an `n`-th root of unity). Because `levelSet f` is the finite disjoint union of the closed connected sets `K_k`, the connected component of any `z ∈ K_k` in `levelSet f` is exactly `K_k`. Hence the set of connected components is `{K_0, ..., K_{n-1}}`, which has cardinality `n`.
-/

open Polynomial Erdos1043
open Erdos1048

namespace OpenProofs.Erdos1048

noncomputable def pomMap (n : ℕ) (k : Fin n) (w : ℂ) : ℂ :=
  Complex.exp ((Complex.log w + 2 * Real.pi * Complex.I * (k : ℂ)) / (n : ℂ))

def pomComp (r : ℝ) (n : ℕ) (k : Fin n) : Set ℂ :=
  pomMap n k '' Metric.closedBall ((r : ℂ) ^ n) 1

lemma pom_mem_closedBall_re_pos {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n)
    {w : ℂ} (hw : w ∈ Metric.closedBall ((r : ℂ) ^ n) 1) : 0 < w.re := by
  have hrn : (1 : ℝ) < r ^ n := one_lt_pow₀ hr (by omega)
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre : |(w - (r : ℂ) ^ n).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hw
  have hsub : (w - (r : ℂ) ^ n).re = w.re - r ^ n := by
    simp only [Complex.sub_re]
    have : ((r : ℂ) ^ n).re = r ^ n := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [this]
  rw [hsub, abs_le] at hre
  linarith

lemma pomMap_pow {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {w : ℂ} (hw : w ∈ Metric.closedBall ((r : ℂ) ^ n) 1) :
    (pomMap n k w) ^ n = w := by
  have hw_pos : 0 < w.re := pom_mem_closedBall_re_pos hr hn hw
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw_pos
    exact lt_irrefl 0 hw_pos
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold pomMap
  rw [← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * ((Complex.log w + 2 * Real.pi * Complex.I * (k : ℂ)) / (n : ℂ)) =
      Complex.log w + (k.val : ℕ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn_ne]
  rw [hmul, Complex.exp_add, Complex.exp_log hw_ne, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

lemma pomComp_isCompact {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    IsCompact (pomComp r n k) := by
  have hcont : ContinuousOn (pomMap n k) (Metric.closedBall ((r : ℂ) ^ n) 1) := by
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Or.inl (pom_mem_closedBall_re_pos hr hn hw)
    have hlog : ContinuousAt Complex.log w := continuousAt_clog hslit
    have h1 : ContinuousAt (pomMap n k) w :=
      Complex.continuous_exp.continuousAt.comp
        (((hlog.add continuousAt_const).div_const (n : ℂ)))
    exact h1.continuousWithinAt
  exact (isCompact_closedBall ((r : ℂ) ^ n) 1).image_of_continuousOn hcont

lemma pomComp_isConnected {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    IsConnected (pomComp r n k) := by
  have hcont : ContinuousOn (pomMap n k) (Metric.closedBall ((r : ℂ) ^ n) 1) := by
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Or.inl (pom_mem_closedBall_re_pos hr hn hw)
    have hlog : ContinuousAt Complex.log w := continuousAt_clog hslit
    exact (Complex.continuous_exp.continuousAt.comp
      ((hlog.add continuousAt_const).div_const (n : ℂ))).continuousWithinAt
  have hB : IsConnected (Metric.closedBall ((r : ℂ) ^ n) 1) :=
    (convex_closedBall ((r : ℂ) ^ n) 1).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  exact hB.image (pomMap n k) hcont

lemma pomComp_pairwise_disjoint {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    Set.Pairwise (Set.univ : Set (Fin n)) (fun k₁ k₂ => Disjoint (pomComp r n k₁) (pomComp r n k₂)) := by
  intro k₁ _ k₂ _ hne
  rw [Set.disjoint_left]
  rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hzeq⟩
  have hw_eq : w₁ = w₂ := by
    have h1 := pomMap_pow hr hn k₁ hw₁
    have h2 := pomMap_pow hr hn k₂ hw₂
    rw [← h1, ← hzeq, h2]
  subst hw_eq
  unfold pomMap at hzeq
  rw [Complex.exp_eq_exp_iff_exists_int] at hzeq
  obtain ⟨m, hm⟩ := hzeq
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmul : Complex.log w₁ + 2 * Real.pi * Complex.I * (k₂ : ℂ) =
      Complex.log w₁ + 2 * Real.pi * Complex.I * (k₁ : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
    have h := congrArg ((n : ℂ) * ·) hm
    rw [mul_add] at h
    field_simp [hn_ne] at h
    linear_combination h
  have hcancel : (2 * Real.pi * Complex.I) * ((k₂ : ℂ) - (k₁ : ℂ) - (m : ℂ) * (n : ℂ)) = 0 := by
    linear_combination hmul
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast ne_of_gt Real.pi_pos
  have hzero : (k₂ : ℂ) - (k₁ : ℂ) - (m : ℂ) * (n : ℂ) = 0 :=
    (mul_eq_zero.mp hcancel).resolve_left h2pi_ne
  have hre := congrArg Complex.re hzero
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.intCast_re,
    Complex.natCast_im, Complex.intCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
  have hint : (k₂.val : ℤ) - (k₁.val : ℤ) = m * (n : ℤ) := by
    have hreal : ((k₂.val : ℤ) - (k₁.val : ℤ) : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hk1 : (k₁.val : ℤ) < (n : ℤ) := by exact_mod_cast k₁.isLt
  have hk2 : (k₂.val : ℤ) < (n : ℤ) := by exact_mod_cast k₂.isLt
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have : m * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
      linarith
    · have : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
      linarith
  rw [hm0, zero_mul] at hint
  exact hne (Fin.ext (by omega))

lemma pom_levelSet_eq_iUnion {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    {z : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval z‖ ≤ 1} = ⋃ k : Fin n, pomComp r n k := by
  ext z
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Set.mem_iUnion]
  constructor
  · intro hz
    let w : ℂ := z ^ n
    have hw : w ∈ Metric.closedBall ((r : ℂ) ^ n) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hz
    have hw_pos : 0 < w.re := pom_mem_closedBall_re_pos hr hn hw
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw_pos
      exact lt_irrefl 0 hw_pos
    let k0 : Fin n := ⟨0, by omega⟩
    let z0 : ℂ := pomMap n k0 w
    have hz0_pow : z0 ^ n = w := pomMap_pow hr hn k0 hw
    have hz0_ne : z0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hz0_pow
      exact hw_ne hz0_pow.symm
    let u : ℂ := z / z0
    have hu_pow : u ^ n = 1 := by
      rw [div_pow, hz0_pow, div_self hw_ne]
    have hu_norm : ‖u‖ = 1 := by
      have h1 : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu_pow, norm_one]
      have hnn : 0 ≤ ‖u‖ := norm_nonneg u
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖u‖ ^ n < 1 := by
          calc ‖u‖ ^ n ≤ ‖u‖ ^ 1 := pow_le_pow_of_le_one hnn (le_of_lt hlt) (by omega)
            _ = ‖u‖ := pow_one _
            _ < 1 := hlt
        linarith
      · have : 1 < ‖u‖ ^ n := one_lt_pow₀ hgt (by omega)
        linarith
    have hu_exp : u = Complex.exp (u.arg * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hexp1 : Complex.exp ((n : ℂ) * (u.arg * Complex.I)) = 1 := by
      rw [Complex.exp_nat_mul, ← hu_exp, hu_pow]
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨m, hm⟩ := hexp1
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, zero_mul, add_zero, sub_zero] at him
    have hmod_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast (show n ≠ 0 by omega))
    have hmod_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast (show 0 < n by omega))
    let k : Fin n := ⟨(m % (n : ℤ)).toNat, by omega⟩
    let q : ℤ := m / (n : ℤ)
    have hmq : (m : ℤ) = (k.val : ℤ) + (n : ℤ) * q := by
      have hdiv := Int.emod_add_mul_ediv m (n : ℤ)
      have hk_eq : (k.val : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      linarith
    have hu_eq : u = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
      rw [hu_exp]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have harg_eq : (u.arg : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have harg_real : u.arg = (m : ℝ) * (2 * Real.pi) / (n : ℝ) := by
          have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          field_simp [hn_r]
          linarith
        have hmq_c : (m : ℂ) = (k : ℂ) + (n : ℂ) * (q : ℂ) := by exact_mod_cast hmq
        rw [harg_real]
        push_cast
        rw [hmq_c]
        field_simp [hn_ne]
      rw [harg_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine ⟨k, w, hw, ?_⟩
    have hz_eq : z = u * z0 := (div_mul_cancel₀ z hz0_ne).symm
    rw [hz_eq, hu_eq]
    simp only [z0, k0, pomMap, Nat.cast_zero, mul_zero, add_zero]
    rw [← Complex.exp_add]
    congr 1
    ring
  · rintro ⟨k, w, hw, rfl⟩
    rw [pomMap_pow hr hn k hw]
    rwa [Metric.mem_closedBall, dist_eq_norm] at hw

lemma pomComp_connectedComponentIn {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {z : ℂ} (hz : z ∈ pomComp r n k) :
    connectedComponentIn {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1} z =
      pomComp r n k := by
  let S := {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1}
  have hS : S = ⋃ j : Fin n, pomComp r n j := pom_levelSet_eq_iUnion hr hn
  have hK_sub : pomComp r n k ⊆ S := by
    rw [hS]
    exact Set.subset_iUnion _ k
  have hK_conn : IsConnected (pomComp r n k) := pomComp_isConnected hr hn k
  apply Set.Subset.antisymm
  · let A : Set ℂ := pomComp r n k
    let B : Set ℂ := ⋃ j ∈ Finset.univ.erase k, pomComp r n j
    have hA_closed : IsClosed A := (pomComp_isCompact hr hn k).isClosed
    have hB_closed : IsClosed B :=
      isClosed_biUnion_finset fun j _ => (pomComp_isCompact hr hn j).isClosed
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact pomComp_pairwise_disjoint hr hn (Set.mem_univ k) (Set.mem_univ j) hjk
    have hC_conn : IsPreconnected (connectedComponentIn S z) :=
      isPreconnected_connectedComponentIn
    have hC_sub : connectedComponentIn S z ⊆ A ∪ B := by
      intro x hx
      have hxS : x ∈ S := connectedComponentIn_subset S z hx
      rw [hS, Set.mem_iUnion] at hxS
      obtain ⟨j, hj⟩ := hxS
      by_cases hjk : j = k
      · subst hjk; exact Or.inl hj
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) hj)
    have hdisj_inter : (connectedComponentIn S z ∩ (A ∩ B)).Nonempty → False := by
      rintro ⟨x, _, hxA, hxB⟩
      exact Set.disjoint_left.mp hAB_disj hxA hxB
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC_conn A B hA_closed hB_closed
      hC_sub (by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hxA hxB
        exact Set.disjoint_left.mp hAB_disj hxA hxB) with hsubA | hsubB
    · exact hsubA
    · exfalso
      have hzC : z ∈ connectedComponentIn S z := mem_connectedComponentIn (hK_sub hz)
      exact Set.disjoint_left.mp hAB_disj hz (hsubB hzC)
  · exact hK_conn.isPreconnected.subset_connectedComponentIn hz hK_sub

theorem erdos_1048.variants.pommerenke_ncard_components (r : ℝ) (hr : 1 < r) (n : ℕ) (hn : 1 ≤ n)
    (f : ℂ[X]) (hf : f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) :
    {C : Set ℂ | ∃ z ∈ levelSet f, C = connectedComponentIn (levelSet f) z}.ncard = n := by
  change {S : Set ℂ | ∃ z ∈ {w : ℂ | ‖f.eval w‖ ≤ 1},
    S = connectedComponentIn {w : ℂ | ‖f.eval w‖ ≤ 1} z}.ncard = n
  subst hf
  have hset_eq :
      {S : Set ℂ | ∃ z ∈ {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1},
        S = connectedComponentIn {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1} z} =
      Set.range (fun k : Fin n => pomComp r n k) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1} := hz
      rw [pom_levelSet_eq_iUnion hr hn, Set.mem_iUnion] at hz'
      obtain ⟨k, hk⟩ := hz'
      exact ⟨k, (pomComp_connectedComponentIn hr hn k hk).symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨z, hz⟩ := (pomComp_isConnected hr hn k).nonempty
      have hzS : z ∈ {w : ℂ | ‖((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)).eval w‖ ≤ 1} := by
        rw [pom_levelSet_eq_iUnion hr hn, Set.mem_iUnion]
        exact ⟨k, hz⟩
      exact ⟨z, hzS, (pomComp_connectedComponentIn hr hn k hz).symm⟩
  rw [hset_eq]
  have hinj : Function.Injective (fun k : Fin n => pomComp r n k) := by
    intro k₁ k₂ hEq
    dsimp only at hEq
    by_contra hne
    have hdisj := pomComp_pairwise_disjoint hr hn (Set.mem_univ k₁) (Set.mem_univ k₂) hne
    obtain ⟨z, hz⟩ := (pomComp_isConnected hr hn k₁).nonempty
    exact Set.disjoint_left.mp hdisj hz (hEq ▸ hz)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end OpenProofs.Erdos1048
