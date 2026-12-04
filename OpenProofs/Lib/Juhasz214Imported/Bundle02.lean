import OpenProofs.Lib.Juhasz214Imported.Bundle01


/-!
Adapted from the public Lean formalization of Rozalia Juhasz's 1979 proof.
Formal authors: Aristotle and Wouter van Doorn.
Source: https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos214.lean
Source blob: fc5f640f5e9afca68c3c14aed8894a2d09f6d3ac.
This port uses a distinct namespace and an explicit distance congruence predicate.
-/
namespace OpenProofs.Lib.Juhasz214
open scoped BigOperators Real Nat Pointwise
attribute [local instance] Classical.propDecidable
set_option relaxedAutoImplicit false
set_option autoImplicit false
noncomputable section

lemma lemma_two_circles_contain_triangle (O1 O2 : Point) (r : ℝ)
  (h_dist_ge : dist O1 O2 >= Real.sqrt 3 / 2)
  (h_dist_le : dist O1 O2 <= r)
  (h_r : r >= 2) :
  ∃ T : Fin 3 → Point, regular_triangle_side_1 T ∧ (∀ i, dist (T i) O1 = r ∨ dist (T i) O2 = r) := by
  have hr_nonneg : 0 ≤ r := by linarith
  have hrad_nonneg : 0 ≤ r ^ 2 - 1 / 4 := by
    nlinarith [h_r, sq_nonneg r]
  let a : ℝ := Real.sqrt (r ^ 2 - 1 / 4)
  let s : ℝ := Real.sqrt 3 / 2
  obtain ⟨V, hV_O1, hV_O2⟩ :=
    lemma_two_circles_contain_triangle_aux_intersection O1 O2 r h_dist_ge h_dist_le h_r
  let d : ℝ := dist V O2
  let m : Point := V - O2
  let e : Point := (1 / d) • m
  let w : Point := rotate90 e
  let B1 : Point := O2 + a • e + (1 / 2 : ℝ) • w
  let B2 : Point := O2 + a • e - (1 / 2 : ℝ) • w
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact Real.sqrt_nonneg _
  have hs_pos : 0 < s := by
    dsimp [s]
    positivity
  have hd_eq : d = a + s := by
    dsimp [d, a, s]
    exact hV_O2
  have hd_pos : 0 < d := by
    rw [hd_eq]
    nlinarith
  have hm_norm : ‖m‖ = d := by
    dsimp [m, d]
    rw [← dist_eq_norm]
  have he_norm : ‖e‖ = 1 := by
    change ‖(1 / d) • m‖ = 1
    rw [norm_smul, hm_norm]
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hd_pos]
  have hw_norm : ‖w‖ = 1 := by
    change ‖rotate90 e‖ = 1
    rw [rotate90_norm, he_norm]
  have horth : inner ℝ e w = 0 := by
    change inner ℝ e (rotate90 e) = 0
    rw [rotate90_inner]
  have hnorm_combo (x y : ℝ) :
      ‖x • e + y • w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth]
    rw [norm_smul x e, norm_smul y w, he_norm, hw_norm]
    simp [Real.norm_eq_abs, sq_abs]
  have hV_eq : V = O2 + d • e := by
    ext i
    simp [e, m]
    field_simp [ne_of_gt hd_pos]
    ring
  have ha_sq : a ^ 2 = r ^ 2 - 1 / 4 := by
    dsimp [a]
    rw [Real.sq_sqrt hrad_nonneg]
  have hs_sq : s ^ 2 = 3 / 4 := by
    dsimp [s]
    have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    ring_nf
    rw [hsqrt3_sq]
    norm_num
  have hdist_O2_add (x y : ℝ) :
      dist (O2 + x • e + y • w) O2 = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [dist_eq_norm]
    have hdiff : O2 + x • e + y • w - O2 = x • e + y • w := by
      ext i
      simp
      ring
    rw [hdiff]
    have hsq := hnorm_combo x y
    have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hsq' :
        ‖x • e + y • w‖ ^ 2 = (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hnonneg]
    have habs := (sq_eq_sq_iff_abs_eq_abs
      (‖x • e + y • w‖) (Real.sqrt (x ^ 2 + y ^ 2))).mp hsq'
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  have hdist_V_add (x y : ℝ) :
      dist V (O2 + x • e + y • w) = Real.sqrt ((d - x) ^ 2 + y ^ 2) := by
    rw [hV_eq, dist_eq_norm]
    have hdiff : O2 + d • e - (O2 + x • e + y • w) = (d - x) • e + (-y) • w := by
      ext i
      simp
      ring
    rw [hdiff]
    have hsq := hnorm_combo (d - x) (-y)
    have hnonneg : 0 ≤ (d - x) ^ 2 + y ^ 2 := by positivity
    have hsq' :
        ‖(d - x) • e + (-y) • w‖ ^ 2 =
          (Real.sqrt ((d - x) ^ 2 + y ^ 2)) ^ 2 := by
      rw [hsq]
      rw [show (d - x) ^ 2 + (-y) ^ 2 = (d - x) ^ 2 + y ^ 2 by ring]
      rw [Real.sq_sqrt hnonneg]
    have habs := (sq_eq_sq_iff_abs_eq_abs
      (‖(d - x) • e + (-y) • w‖)
      (Real.sqrt ((d - x) ^ 2 + y ^ 2))).mp hsq'
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  have hB1_O2 : dist B1 O2 = r := by
    dsimp [B1]
    rw [hdist_O2_add a (1 / 2 : ℝ)]
    have hsum : a ^ 2 + (1 / 2 : ℝ) ^ 2 = r ^ 2 := by
      rw [ha_sq]
      ring
    rw [hsum, Real.sqrt_sq_eq_abs, abs_of_nonneg hr_nonneg]
  have hB2_O2 : dist B2 O2 = r := by
    dsimp [B2]
    rw [show O2 + a • e - (1 / 2 : ℝ) • w =
        O2 + a • e + (-(1 / 2 : ℝ)) • w by
      ext i
      simp
      ring]
    rw [hdist_O2_add a (-(1 / 2 : ℝ))]
    have hsum : a ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = r ^ 2 := by
      rw [ha_sq]
      ring
    rw [hsum, Real.sqrt_sq_eq_abs, abs_of_nonneg hr_nonneg]
  have hVB1 : dist V B1 = 1 := by
    dsimp [B1]
    rw [hdist_V_add a (1 / 2 : ℝ), hd_eq]
    have hsum : ((a + s) - a) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 ^ 2 := by
      have hsa : (a + s) - a = s := by ring
      rw [hsa, hs_sq]
      norm_num
    rw [hsum, Real.sqrt_sq_eq_abs]
    norm_num
  have hVB2 : dist V B2 = 1 := by
    dsimp [B2]
    rw [show O2 + a • e - (1 / 2 : ℝ) • w =
        O2 + a • e + (-(1 / 2 : ℝ)) • w by
      ext i
      simp
      ring]
    rw [hdist_V_add a (-(1 / 2 : ℝ)), hd_eq]
    have hsum : ((a + s) - a) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = 1 ^ 2 := by
      have hsa : (a + s) - a = s := by ring
      rw [hsa, hs_sq]
      norm_num
    rw [hsum, Real.sqrt_sq_eq_abs]
    norm_num
  have hB1B2 : dist B1 B2 = 1 := by
    rw [dist_eq_norm]
    have hdiff : B1 - B2 = (1 : ℝ) • w := by
      ext i
      simp [B1, B2]
      ring
    rw [hdiff, norm_smul, hw_norm]
    norm_num
  refine ⟨(fun i : Fin 3 => ![V, B1, B2] i), ?_, ?_⟩
  · unfold regular_triangle_side_1
    simp [hVB1, hB1B2, dist_comm, hVB2]
  · intro i
    fin_cases i
    · simp [hV_O1]
    · simp [hB1_O2]
    · simp [hB2_O2]

/-
The backward sequence of circles P_{-k}, Q_{-k} are red with radii r_{2k}.
-/
lemma lemma_backward_red_circles (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (h_red_0 : is_red_circle c P0 (r_seq 0) ∧ is_red_circle c Q0 (r_seq 0)) :
  ∀ k : ℕ,
    let (Pk, Qk, _, _ ) := sequence_points_v2 P0 Q0 R0 S0 (-k)
    is_red_circle c Pk (r_seq (2 * k)) ∧ is_red_circle c Qk (r_seq (2 * k)) := by
  intro k
  let F := midpoint ℝ P0 Q0
  let Rr := reflection F R0
  let Sr := reflection F S0
  let v : Point := 2 • (midpoint ℝ R0 S0 - midpoint ℝ P0 Q0)
  let vref : Point := 2 • (midpoint ℝ Rr Sr - midpoint ℝ Q0 P0)
  have h_no_ref : ¬ ∃ (p q r s : Point),
      DistanceCongruent (fun i : Fin 4 => ![Q0, P0, Rr, Sr] i) (fun i => ![p, q, r, s] i) ∧
      c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red := by
    have href := lemma_reflected_no_red_copy c P0 Q0 R0 S0 h_no_red_config
    dsimp [reflected_points, F] at href
    simpa [Rr, Sr, F] using href
  have hind := lemma_case3_induction c Q0 P0 Rr Sr h_blue h_no_ref
    h_r_seq_def h_ge_1 ⟨h_red_0.2, h_red_0.1⟩ k
  have hvref : vref = -v := by
    ext n
    simp [vref, v, Rr, Sr, F, reflection, midpoint_eq_smul_add]
    ring
  have hQ_ref : is_red_circle c (Q0 + (k : ℤ) • vref) (r_seq (2 * k)) := by
    simpa [sequence_points_v2, vref] using hind.1
  have hP_ref : is_red_circle c (P0 + (k : ℤ) • vref) (r_seq (2 * k)) := by
    simpa [sequence_points_v2, vref] using hind.2.1
  have hQ_back : is_red_circle c (Q0 + (-(k : ℤ)) • v) (r_seq (2 * k)) := by
    convert hQ_ref using 1
    ext n
    simp [hvref]
  have hP_back : is_red_circle c (P0 + (-(k : ℤ)) • v) (r_seq (2 * k)) := by
    convert hP_ref using 1
    ext n
    simp [hvref]
  dsimp [sequence_points_v2]
  constructor
  · convert hP_back using 1
  · convert hQ_back using 1

/-
The distance between P_k and P_{-k} is 2*k*|v|.
-/
lemma lemma_sequence_dist (P0 Q0 R0 S0 : Point) (k : ℕ) :
  let (Pk, _, _, _ ) := sequence_points_v2 P0 Q0 R0 S0 k
  let (Pk_neg, _, _, _) := sequence_points_v2 P0 Q0 R0 S0 (-k)
  let F := midpoint ℝ P0 Q0
  let M := midpoint ℝ R0 S0
  let v := 2 • (M - F)
  dist Pk Pk_neg = 2 * k * ‖v‖ := by
  let F := midpoint ℝ P0 Q0
  let M := midpoint ℝ R0 S0
  let v : Point := 2 • (M - F)
  dsimp [sequence_points_v2]
  rw [dist_eq_norm]
  have hdiff : P0 + (k : ℤ) • v - (P0 + (-(k : ℤ)) • v) = (2 * (k : ℝ)) • v := by
    ext i
    simp [v]
    ring_nf
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]

/-
If 2*|v| < sqrt(3), then there exists k such that 2*k*|v| is in [sqrt(3)/2, r_seq(2k)].
-/
lemma lemma_large_k_exists_constrained (v : Point) (hv : v ≠ 0)
  (h_v_bound : 2 * ‖v‖ < Real.sqrt 3)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1) :
  ∃ k : ℕ,
    let d := 2 * (k : ℝ) * ‖v‖
    d ≥ Real.sqrt 3 / 2 ∧ d ≤ r_seq (2 * k) ∧ r_seq (2 * k) ≥ 2 := by
  classical
  let δ : ℝ := 2 * ‖v‖
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  have hmono_step : ∀ n, r_seq n ≤ r_seq (n + 1) := by
    intro n
    let x := r_seq n
    have hx : 1 ≤ x := h_ge_1 n
    have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
      nlinarith [hsqrt3_sq]
    have hsqle : (2 * x - Real.sqrt 3) ^ 2 ≤ 4 * x ^ 2 - 1 := by
      nlinarith [hsqrt3_sq, hx, hsqrt3_ge1]
    have hle_sqrt : 2 * x - Real.sqrt 3 ≤ Real.sqrt (4 * x ^ 2 - 1) :=
      Real.le_sqrt_of_sq_le hsqle
    rw [h_r_seq_def n]
    dsimp [x] at hle_sqrt ⊢
    linarith
  have hmono : Monotone r_seq := monotone_nat_of_le_succ hmono_step
  have h_r_seq_one : r_seq 1 = Real.sqrt 3 := by
    rw [h_r_seq_def 0]
    norm_num [r_seq]
  have hr2_ge_two : 2 ≤ r_seq 2 := by
    rw [h_r_seq_def 1, h_r_seq_one]
    have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have h11 : (3 : ℝ) ≤ Real.sqrt 11 := by
      exact Real.le_sqrt_of_sq_le (by norm_num)
    norm_num
    linarith
  have hsqrt3_le_two : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ Real.sqrt 3 / 2 ≤ (k : ℝ) * δ
  have hP_exists : ∃ k, P k := by
    obtain ⟨n, hn⟩ := Archimedean.arch (Real.sqrt 3 / 2) hδ_pos
    refine ⟨n + 1, ?_, ?_⟩
    · omega
    · have hn_cast : (n : ℝ) * δ ≤ (n + 1 : ℕ) * δ := by
        have hn_le : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
        exact mul_le_mul_of_nonneg_right hn_le (le_of_lt hδ_pos)
      have hn' : Real.sqrt 3 / 2 ≤ (n : ℝ) * δ := by
        simpa [nsmul_eq_mul] using hn
      nlinarith
  let k : ℕ := Nat.find hP_exists
  have hkP : P k := Nat.find_spec hP_exists
  have hk_ge_one : 1 ≤ k := hkP.1
  have hd_lower : Real.sqrt 3 / 2 ≤ 2 * (k : ℝ) * ‖v‖ := by
    have hkδ := hkP.2
    dsimp [δ] at hkδ
    nlinarith
  have hd_le_sqrt3 : 2 * (k : ℝ) * ‖v‖ ≤ Real.sqrt 3 := by
    have hkδ_eq : 2 * (k : ℝ) * ‖v‖ = (k : ℝ) * δ := by
      dsimp [δ]
      ring
    rw [hkδ_eq]
    by_cases hk_one : k = 1
    · rw [hk_one]
      simpa [δ] using le_of_lt h_v_bound
    · have hk_gt_one : 1 < k := lt_of_le_of_ne hk_ge_one (Ne.symm hk_one)
      have hnot_prev : ¬ P (k - 1) := Nat.find_min hP_exists (by omega)
      have hprev_ge_one : 1 ≤ k - 1 := by omega
      have hprev_lt : ((k - 1 : ℕ) : ℝ) * δ < Real.sqrt 3 / 2 := by
        have hnot : ¬ Real.sqrt 3 / 2 ≤ ((k - 1 : ℕ) : ℝ) * δ := by
          intro hle
          exact hnot_prev ⟨hprev_ge_one, hle⟩
        exact lt_of_not_ge hnot
      have hnot_one : ¬ P 1 := Nat.find_min hP_exists hk_gt_one
      have hδ_lt : δ < Real.sqrt 3 / 2 := by
        have hnot : ¬ Real.sqrt 3 / 2 ≤ (1 : ℝ) * δ := by
          intro hle
          exact hnot_one ⟨by omega, by simpa using hle⟩
        simpa using lt_of_not_ge hnot
      have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hk_ge_one).symm
      rw [hk_cast]
      nlinarith
  have hr_even_ge_two : 2 ≤ r_seq (2 * k) := by
    have hle_idx : 2 ≤ 2 * k := by omega
    exact le_trans hr2_ge_two (hmono hle_idx)
  have hd_upper : 2 * (k : ℝ) * ‖v‖ ≤ r_seq (2 * k) := by
    linarith
  exact ⟨k, hd_lower, hd_upper, hr_even_ge_two⟩

/-
Final contradiction for Case 3 (large distance subcase).
-/
lemma lemma3_case3_contradiction_final_v3_proof (c : Point → Color) (t : ℝ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (R0 S0 R0' S0' : Point)
  (h_red_circles_1 : is_red_circle c R0 (r_seq 1) ∧ is_red_circle c S0 (r_seq 1))
  (h_red_circles'_1 : is_red_circle c R0' (r_seq 1) ∧ is_red_circle c S0' (r_seq 1))
  (_h_dist_R0_S0 : dist R0 S0 = t)
  (h_dist_S0_R0' : dist S0 R0' > r_seq 2 - Real.sqrt 3)
  (h_vec : R0' - S0' = S0 - R0)
  (h_no_red_pair : ¬ ∃ (p q : Fin 3 → Point),
    regular_triangle_side_1 p ∧
    (∀ i, q i = p i + (R0 - S0)) ∧
    (∀ i, c (p i) = Color.Red) ∧
    (∀ i, c (q i) = Color.Red))
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1) :
  False := by
  exact lemma3_case3_contradiction_final_v3_proven c t h_blue R0 S0 R0' S0'
    h_red_circles_1 h_red_circles'_1 h_dist_S0_R0' h_vec h_no_red_pair h_r_seq_def h_ge_1

/-
Contradiction for Case 3 (small distance subcase).
-/

end
end OpenProofs.Lib.Juhasz214

/-!
Adapted from the public Lean formalization of Rozalia Juhasz's 1979 proof.
Formal authors: Aristotle and Wouter van Doorn.
Source: https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos214.lean
Source blob: fc5f640f5e9afca68c3c14aed8894a2d09f6d3ac.
This port uses a distinct namespace and an explicit distance congruence predicate.
-/
namespace OpenProofs.Lib.Juhasz214
open scoped BigOperators Real Nat Pointwise
attribute [local instance] Classical.propDecidable
set_option relaxedAutoImplicit false
set_option autoImplicit false
noncomputable section

lemma lemma3_case3_small_dist_contradiction (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_red_0 : is_red_circle c P0 (r_seq 0) ∧ is_red_circle c Q0 (r_seq 0))
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (v : Point)
  (hv_def : v = 2 • (midpoint ℝ P0 Q0 - midpoint ℝ R0 S0))
  (hv_nonzero : v ≠ 0)
  (hv_small : 2 * ‖v‖ < Real.sqrt 3) :
  False := by
  let cfg : Fin 4 → Point := fun i => ![P0, Q0, R0, S0] i
  let vseq : Point := 2 • (midpoint ℝ R0 S0 - midpoint ℝ P0 Q0)
  have hvseq_eq_neg : vseq = -v := by
    dsimp [vseq]
    rw [hv_def]
    ext i
    simp
    ring
  have hvseq_norm : ‖vseq‖ = ‖v‖ := by
    rw [hvseq_eq_neg, norm_neg]
  have hvseq_nonzero : vseq ≠ 0 := by
    intro hzero
    rw [hvseq_eq_neg] at hzero
    exact hv_nonzero (by simpa using congrArg Neg.neg hzero)
  have hvseq_small : 2 * ‖vseq‖ < Real.sqrt 3 := by
    rwa [hvseq_norm]
  obtain ⟨k, hk_lower, hk_upper, hk_r_ge_two⟩ :=
    lemma_large_k_exists_constrained vseq hvseq_nonzero hvseq_small h_r_seq_def h_ge_1
  let seq_pos := sequence_points_v2 P0 Q0 R0 S0 (k : ℤ)
  let seq_neg := sequence_points_v2 P0 Q0 R0 S0 (-(k : ℤ))
  let Pk : Point := seq_pos.1
  let Qk : Point := seq_pos.2.1
  let Pk_neg : Point := seq_neg.1
  let Qk_neg : Point := seq_neg.2.1
  have hpos :=
    lemma_case3_induction c P0 Q0 R0 S0 h_blue h_no_red_config
      h_r_seq_def h_ge_1 h_red_0 k
  have hneg :=
    lemma_backward_red_circles c P0 Q0 R0 S0 h_blue h_no_red_config
      h_r_seq_def h_ge_1 h_red_0 k
  have hPk_red : is_red_circle c Pk (r_seq (2 * k)) := by
    simpa [Pk, seq_pos, sequence_points_v2] using hpos.1
  have hQk_red : is_red_circle c Qk (r_seq (2 * k)) := by
    simpa [Qk, seq_pos, sequence_points_v2] using hpos.2.1
  have hPk_neg_red : is_red_circle c Pk_neg (r_seq (2 * k)) := by
    simpa [Pk_neg, seq_neg, sequence_points_v2] using hneg.1
  have hQk_neg_red : is_red_circle c Qk_neg (r_seq (2 * k)) := by
    simpa [Qk_neg, seq_neg, sequence_points_v2] using hneg.2
  have hdist_centers :
      dist Pk Pk_neg = 2 * (k : ℝ) * ‖vseq‖ := by
    simpa [Pk, Pk_neg, seq_pos, seq_neg, vseq] using
      lemma_sequence_dist P0 Q0 R0 S0 k
  have hdist_ge : dist Pk Pk_neg >= Real.sqrt 3 / 2 := by
    rw [hdist_centers]
    exact hk_lower
  have hdist_le : dist Pk Pk_neg <= r_seq (2 * k) := by
    rw [hdist_centers]
    exact hk_upper
  obtain ⟨T, hT_tri, hT_mem⟩ :=
    lemma_two_circles_contain_triangle Pk Pk_neg (r_seq (2 * k))
      hdist_ge hdist_le hk_r_ge_two
  let shift : Point := Q0 - P0
  let T' : Fin 3 → Point := fun i => T i + shift
  have hshift_norm : ‖shift‖ = dist P0 Q0 := by
    dsimp [shift]
    rw [dist_eq_norm]
    have hsub : Q0 - P0 = -(P0 - Q0) := by
      ext i
      simp
    rw [hsub, norm_neg]
  have hQk_eq : Qk = Pk + shift := by
    ext i
    simp [Qk, Pk, seq_pos, sequence_points_v2, shift]
    ring
  have hQk_neg_eq : Qk_neg = Pk_neg + shift := by
    ext i
    simp [Qk_neg, Pk_neg, seq_neg, sequence_points_v2, shift]
    ring
  have hdist_shift_pos (X : Point) : dist (X + shift) Qk = dist X Pk := by
    rw [hQk_eq, dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp
  have hdist_shift_neg (X : Point) : dist (X + shift) Qk_neg = dist X Pk_neg := by
    rw [hQk_neg_eq, dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp
  have hT_red : ∀ i, c (T i) = Color.Red := by
    intro i
    rcases hT_mem i with hmem | hmem
    · exact hPk_red (T i) hmem
    · exact hPk_neg_red (T i) hmem
  have hT'_red : ∀ i, c (T' i) = Color.Red := by
    intro i
    rcases hT_mem i with hmem | hmem
    · exact hQk_red (T' i) (by
        dsimp [T']
        rw [hdist_shift_pos]
        exact hmem)
    · exact hQk_neg_red (T' i) (by
        dsimp [T']
        rw [hdist_shift_neg]
        exact hmem)
  have hdist_a : ∃ i j : Fin 4, i ≠ j ∧ dist (cfg i) (cfg j) = dist P0 Q0 := by
    refine ⟨0, 1, ?_, ?_⟩
    · decide
    · simp [cfg]
  have hred_copy :
      ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red :=
    lemma4 c (dist P0 Q0) cfg h_blue hdist_a
      ⟨T, T', hT_tri, ⟨shift, hshift_norm, by intro i; rfl⟩, hT_red, hT'_red⟩
  rcases hred_copy with ⟨cfg', hcfg_congruent, hcfg_red⟩
  apply h_no_red_config
  refine ⟨cfg' 0, cfg' 1, cfg' 2, cfg' 3, ?_, hcfg_red 0, hcfg_red 1, hcfg_red 2, hcfg_red 3⟩
  have hcfg_eq : (fun i : Fin 4 => ![cfg' 0, cfg' 1, cfg' 2, cfg' 3] i) = cfg' := by
    ext i
    fin_cases i <;> simp
  simpa [cfg, hcfg_eq] using hcfg_congruent

/-
The distance between $S_0$ and $R_0'$ is equal to the norm of $v$.
-/
lemma lemma_dist_S0_R0_prime (P0 Q0 R0 S0 : Point)
  (v : Point)
  (hv_def : v = 2 • (midpoint ℝ P0 Q0 - midpoint ℝ R0 S0)) :
  dist S0 (reflected_points P0 Q0 R0 S0).2.2.1 = ‖v‖ := by
  rw [hv_def]
  rw [dist_eq_norm]
  rw [← norm_neg (2 • (midpoint ℝ P0 Q0 - midpoint ℝ R0 S0))]
  congr 1
  ext i
  simp [reflected_points, reflection, midpoint_eq_smul_add]
  ring_nf

/-
Under Case 3 conditions, R0, S0, R0', S0' are red circles of radius sqrt(3).
-/
lemma lemma_case3_red_circles_sqrt3 (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_P0_blue : c P0 = Color.Blue)
  (h_Q0_blue : c Q0 = Color.Blue)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (h_r_seq_0 : r_seq 0 = 1)
  (h_r_seq_1 : r_seq 1 = Real.sqrt 3) :
  is_red_circle c R0 (Real.sqrt 3) ∧ is_red_circle c S0 (Real.sqrt 3) ∧
  is_red_circle c (reflected_points P0 Q0 R0 S0).2.2.1 (Real.sqrt 3) ∧
  is_red_circle c (reflected_points P0 Q0 R0 S0).2.2.2 (Real.sqrt 3) := by
  have h_red_0 : is_red_circle c P0 (r_seq 0) ∧ is_red_circle c Q0 (r_seq 0) := by
    constructor
    · intro X hX
      cases hXc : c X with
      | Red => rfl
      | Blue =>
          exfalso
          have hdist : dist P0 X = 1 := by
            rw [dist_comm, hX, h_r_seq_0]
          exact h_blue P0 X hdist ⟨h_P0_blue, hXc⟩
    · intro X hX
      cases hXc : c X with
      | Red => rfl
      | Blue =>
          exfalso
          have hdist : dist Q0 X = 1 := by
            rw [dist_comm, hX, h_r_seq_0]
          exact h_blue Q0 X hdist ⟨h_Q0_blue, hXc⟩
  have hstep := lemma_step_1_gen c P0 Q0 R0 S0 0 (r_seq 0)
    h_blue h_no_red_config h_r_seq_def h_ge_1 P0 Q0 R0 S0
    (by simp [sequence_points]) h_red_0.1 h_red_0.2 (h_ge_1 0)
  rw [← h_r_seq_def 0] at hstep
  have hRS : is_red_circle c R0 (Real.sqrt 3) ∧ is_red_circle c S0 (Real.sqrt 3) := by
    simpa [h_r_seq_1] using hstep
  have href := lemma_reflected_red_sqrt3 c P0 Q0 R0 S0 h_blue h_no_red_config h_r_seq_def h_ge_1 h_red_0
  have href' :
      is_red_circle c (reflected_points P0 Q0 R0 S0).2.2.1 (Real.sqrt 3) ∧
      is_red_circle c (reflected_points P0 Q0 R0 S0).2.2.2 (Real.sqrt 3) := by
    simpa [h_r_seq_1] using href
  exact ⟨hRS.1, hRS.2, href'.1, href'.2⟩

/-
Contradiction for Case 3 (large distance subcase).
-/
lemma lemma_case3_large_dist_contradiction (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_P0_blue : c P0 = Color.Blue)
  (h_Q0_blue : c Q0 = Color.Blue)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (h_r_seq_0 : r_seq 0 = 1)
  (h_r_seq_1 : r_seq 1 = Real.sqrt 3)
  (v : Point)
  (hv_def : v = 2 • (midpoint ℝ P0 Q0 - midpoint ℝ R0 S0))
  (hv_large : ‖v‖ ≥ Real.sqrt 3 / 2) :
  False := by
  let R0' := (reflected_points P0 Q0 R0 S0).2.2.1
  let S0' := (reflected_points P0 Q0 R0 S0).2.2.2
  have hred := lemma_case3_red_circles_sqrt3 c P0 Q0 R0 S0 h_blue h_no_red_config
    h_P0_blue h_Q0_blue h_r_seq_def h_ge_1 h_r_seq_0 h_r_seq_1
  have hred_seq :
      is_red_circle c R0 (r_seq 1) ∧ is_red_circle c S0 (r_seq 1) ∧
      is_red_circle c R0' (r_seq 1) ∧ is_red_circle c S0' (r_seq 1) := by
    simpa [R0', S0', h_r_seq_1] using hred
  have hdist_eq := lemma_dist_S0_R0_prime P0 Q0 R0 S0 v hv_def
  have hdist_large : dist S0 R0' > r_seq 2 - Real.sqrt 3 := by
    have hbound : r_seq 2 - Real.sqrt 3 < Real.sqrt 3 / 2 := by
      norm_num [r_seq]
      have h : Real.sqrt 11 < 2 * Real.sqrt 3 := by
        rw [Real.sqrt_lt (by norm_num) (by positivity)]
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hdist_eq' : dist S0 R0' = ‖v‖ := by
      simpa [R0'] using hdist_eq
    rw [hdist_eq']
    linarith
  have hvec : R0' - S0' = S0 - R0 := by
    ext i
    simp [R0', S0', reflected_points, reflection, midpoint_eq_smul_add]
  have h_no_red_pair : ¬ ∃ (p q : Fin 3 → Point),
      regular_triangle_side_1 p ∧
      (∀ i, q i = p i + (R0 - S0)) ∧
      (∀ i, c (p i) = Color.Red) ∧
      (∀ i, c (q i) = Color.Red) := by
    rintro ⟨p, q, hp_tri, hq_trans, hp_red, hq_red⟩
    have hcopy := lemma4 c (dist R0 S0) (fun i : Fin 4 => ![P0, Q0, R0, S0] i)
      h_blue
      ⟨2, 3, by decide, by simp⟩
      ⟨p, q, hp_tri,
        ⟨R0 - S0, by rw [dist_eq_norm], hq_trans⟩,
        hp_red, hq_red⟩
    rcases hcopy with ⟨cfg', hcongr, hred_cfg⟩
    exact h_no_red_config
      ⟨cfg' 0, cfg' 1, cfg' 2, cfg' 3,
        by
          intro i j
          fin_cases i <;> fin_cases j
          · simp
          · simpa using hcongr 0 1
          · simpa using hcongr 0 2
          · simpa using hcongr 0 3
          · simpa using hcongr 1 0
          · simp
          · simpa using hcongr 1 2
          · simpa using hcongr 1 3
          · simpa using hcongr 2 0
          · simpa using hcongr 2 1
          · simp
          · simpa using hcongr 2 3
          · simpa using hcongr 3 0
          · simpa using hcongr 3 1
          · simpa using hcongr 3 2
          · simp,
        hred_cfg 0, hred_cfg 1, hred_cfg 2, hred_cfg 3⟩
  exact lemma3_case3_contradiction_final_v3_proven c 1 h_blue R0 S0 R0' S0'
    ⟨hred_seq.1, hred_seq.2.1⟩ ⟨hred_seq.2.2.1, hred_seq.2.2.2⟩
    hdist_large hvec h_no_red_pair h_r_seq_def h_ge_1

/-
If a permuted isometric copy of a configuration has a red copy, then the original configuration has a red copy.
-/
lemma lemma_permutation_congruence (c : Point → Color) (cfg : Fin 4 → Point)
  (i j k l : Fin 4) (h_perm : {i, j, k, l} = ({0, 1, 2, 3} : Finset (Fin 4)))
  (P0 Q0 R0 S0 : Point)
  (f : Point ≃ᵃⁱ[ℝ] Point)
  (hP0 : P0 = f (cfg i)) (hQ0 : Q0 = f (cfg j)) (hR0 : R0 = f (cfg k)) (hS0 : S0 = f (cfg l))
  (h_red_copy : ∃ (p q r s : Point),
    DistanceCongruent (fun i => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ m, c (cfg' m) = Color.Red := by
  rcases h_red_copy with ⟨p, q, r, s, hcongr, hp, hq, hr, hs⟩
  let pos : Fin 4 → Fin 4 := fun m => if m = i then 0 else if m = j then 1 else if m = k then 2 else 3
  let red : Fin 4 → Point := fun m => ![p, q, r, s] (pos m)
  have hcover (m : Fin 4) : m = i ∨ m = j ∨ m = k ∨ m = l := by
    have hm : m ∈ ({0, 1, 2, 3} : Finset (Fin 4)) := by
      fin_cases m <;> simp
    rw [← h_perm] at hm
    simp at hm
    exact hm
  have hbase (m : Fin 4) : f (cfg m) = ![P0, Q0, R0, S0] (pos m) := by
    dsimp [pos]
    by_cases hmi : m = i
    · simp [hmi, hP0]
    · by_cases hmj : m = j
      · have hji : ¬ j = i := by
          intro h
          exact hmi (hmj.trans h)
        simp [hmj, hji, hQ0]
      · by_cases hmk : m = k
        · have hki : ¬ k = i := by
            intro h
            exact hmi (hmk.trans h)
          have hkj : ¬ k = j := by
            intro h
            exact hmj (hmk.trans h)
          simp [hmk, hki, hkj, hR0]
        · have hml : m = l := by
            rcases hcover m with h | h | h | h
            · exact False.elim (hmi h)
            · exact False.elim (hmj h)
            · exact False.elim (hmk h)
            · exact h
          have hli : ¬ l = i := by
            intro h
            exact hmi (hml.trans h)
          have hlj : ¬ l = j := by
            intro h
            exact hmj (hml.trans h)
          have hlk : ¬ l = k := by
            intro h
            exact hmk (hml.trans h)
          simp [hml, hli, hlj, hlk, hS0]
  refine ⟨red, ?_, ?_⟩
  · intro m n
    have hm := hbase m
    have hn := hbase n
    have hf := (f.isometry.dist_eq (cfg m) (cfg n)).symm
    rw [hf, hm, hn, hcongr (pos m) (pos n)]
  · intro m
    dsimp [red, pos]
    by_cases hmi : m = i
    · simpa [hmi] using hp
    · by_cases hmj : m = j
      · have hji : ¬ j = i := by
          intro h
          exact hmi (hmj.trans h)
        simpa [hmj, hji] using hq
      · by_cases hmk : m = k
        · have hki : ¬ k = i := by
            intro h
            exact hmi (hmk.trans h)
          have hkj : ¬ k = j := by
            intro h
            exact hmj (hmk.trans h)
          simpa [hmk, hki, hkj] using hr
        · have hml : m = l := by
            rcases hcover m with h | h | h | h
            · exact False.elim (hmi h)
            · exact False.elim (hmj h)
            · exact False.elim (hmk h)
            · exact h
          have hli : ¬ l = i := by
            intro h
            exact hmi (hml.trans h)
          have hlj : ¬ l = j := by
            intro h
            exact hmj (hml.trans h)
          have hlk : ¬ l = k := by
            intro h
            exact hmk (hml.trans h)
          simpa [hml, hli, hlj, hlk] using hs

/-
Proof of Case 3.
-/
lemma lemma_case3 (c : Point → Color) (cfg : Fin 4 → Point)
  (h_blue : ∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_case3 : Case3 c cfg) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  by_contra h_no_red_copy
  rcases h_case3 with ⟨i, j, k, l, h_perm, h_blue_dist, h_not_bisect⟩
  rcases h_blue_dist with ⟨A, B, hA_blue, hB_blue, hAB⟩
  obtain ⟨f, hfi, hfj⟩ := exists_isometry_mapping_pair (cfg i) (cfg j) A B hAB.symm
  let P0 : Point := f (cfg i)
  let Q0 : Point := f (cfg j)
  let R0 : Point := f (cfg k)
  let S0 : Point := f (cfg l)
  have hP0_blue : c P0 = Color.Blue := by
    simpa [P0, hfi] using hA_blue
  have hQ0_blue : c Q0 = Color.Blue := by
    simpa [Q0, hfj] using hB_blue
  have h_no_red_config : ¬ ∃ (p q r s : Point),
      DistanceCongruent (fun m : Fin 4 => ![P0, Q0, R0, S0] m) (fun m => ![p, q, r, s] m) ∧
      c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red := by
    rintro ⟨p, q, r, s, hcongr, hp, hq, hr, hs⟩
    exact h_no_red_copy
      (lemma_permutation_congruence c cfg i j k l h_perm P0 Q0 R0 S0 f
        rfl rfl rfl rfl ⟨p, q, r, s, hcongr, hp, hq, hr, hs⟩)
  let v : Point := 2 • (midpoint ℝ P0 Q0 - midpoint ℝ R0 S0)
  have hv_nonzero : v ≠ 0 := by
    intro hv
    have hmid_eq : midpoint ℝ P0 Q0 = midpoint ℝ R0 S0 := by
      have hdiff : midpoint ℝ P0 Q0 - midpoint ℝ R0 S0 = 0 := by
        have hscaled : (2 : ℕ) • (midpoint ℝ P0 Q0 - midpoint ℝ R0 S0) = (0 : Point) := by
          simpa only [v] using hv
        ext n
        have hcoord := congrArg (fun X : Point => X n) hscaled
        simp at hcoord
        simpa using hcoord
      exact sub_eq_zero.mp hdiff
    have hf_mid_ij :
        f (midpoint ℝ (cfg i) (cfg j)) = midpoint ℝ P0 Q0 := by
      have hmap := AffineEquiv.map_midpoint f.toAffineEquiv (cfg i) (cfg j)
      change f (midpoint ℝ (cfg i) (cfg j)) =
        midpoint ℝ (f (cfg i)) (f (cfg j)) at hmap
      simpa [P0, Q0] using hmap
    have hf_mid_kl :
        f (midpoint ℝ (cfg k) (cfg l)) = midpoint ℝ R0 S0 := by
      have hmap := AffineEquiv.map_midpoint f.toAffineEquiv (cfg k) (cfg l)
      change f (midpoint ℝ (cfg k) (cfg l)) =
        midpoint ℝ (f (cfg k)) (f (cfg l)) at hmap
      simpa [R0, S0] using hmap
    have hbisect : segments_bisect (cfg i) (cfg j) (cfg k) (cfg l) := by
      dsimp [segments_bisect]
      apply f.injective
      calc
        f (midpoint ℝ (cfg i) (cfg j)) = midpoint ℝ P0 Q0 := hf_mid_ij
        _ = midpoint ℝ R0 S0 := hmid_eq
        _ = f (midpoint ℝ (cfg k) (cfg l)) := hf_mid_kl.symm
    exact h_not_bisect hbisect
  have h_r_seq_0 : r_seq 0 = 1 := rfl
  have h_r_seq_1 : r_seq 1 = Real.sqrt 3 := by
    norm_num [r_seq]
  have h_r_seq_def_local :
      ∀ n, r_seq (n + 1) = (Real.sqrt (4 * (r_seq n) ^ 2 - 1) + Real.sqrt 3) / 2 := by
    intro n
    rfl
  by_cases hv_small : 2 * ‖v‖ < Real.sqrt 3
  · have h_red_0 : is_red_circle c P0 (r_seq 0) ∧ is_red_circle c Q0 (r_seq 0) := by
      constructor
      · intro X hX
        cases hXc : c X with
        | Red => rfl
        | Blue =>
            exfalso
            have hdist : dist P0 X = 1 := by
              rw [dist_comm, hX, h_r_seq_0]
            exact h_blue P0 X hdist ⟨hP0_blue, hXc⟩
      · intro X hX
        cases hXc : c X with
        | Red => rfl
        | Blue =>
            exfalso
            have hdist : dist Q0 X = 1 := by
              rw [dist_comm, hX, h_r_seq_0]
            exact h_blue Q0 X hdist ⟨hQ0_blue, hXc⟩
    exact lemma3_case3_small_dist_contradiction c P0 Q0 R0 S0 h_blue h_no_red_config
      h_red_0 h_r_seq_def_local (fun n => lemma_r_seq_ge_1 n h_r_seq_def_local) v rfl hv_nonzero hv_small
  · have hv_large : ‖v‖ ≥ Real.sqrt 3 / 2 := by
      have hle : Real.sqrt 3 ≤ 2 * ‖v‖ := le_of_not_gt hv_small
      linarith
    exact lemma_case3_large_dist_contradiction c P0 Q0 R0 S0 h_blue h_no_red_config
      hP0_blue hQ0_blue h_r_seq_def_local (fun n => lemma_r_seq_ge_1 n h_r_seq_def_local)
      h_r_seq_0 h_r_seq_1 v rfl hv_large

/-
Theorem 1 for distinct configurations.
-/
lemma theorem_1_distinct (c : Point → Color) (cfg : Fin 4 → Point)
  (h_blue : ∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_inj : Function.Injective cfg) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  rcases lemma_cases_exhaustive c cfg h_inj with h_case1 | h_case2 | h_case3
  · exact lemma_case1 c cfg h_case1
  · exact lemma_case2_proven c cfg h_blue h_case2
  · exact lemma_case3 c cfg h_blue h_case3

/-
Any configuration of 4 points can be extended to a configuration of 4 distinct points.
-/

end
end OpenProofs.Lib.Juhasz214

/-!
Adapted from the public Lean formalization of Rozalia Juhasz's 1979 proof.
Formal authors: Aristotle and Wouter van Doorn.
Source: https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos214.lean
Source blob: fc5f640f5e9afca68c3c14aed8894a2d09f6d3ac.
This port uses a distinct namespace and an explicit distance congruence predicate.
-/
namespace OpenProofs.Lib.Juhasz214
open scoped BigOperators Real Nat Pointwise
attribute [local instance] Classical.propDecidable
set_option relaxedAutoImplicit false
set_option autoImplicit false
noncomputable section

lemma lemma_config_extension (cfg : Fin 4 → Point) :
  ∃ (cfg' : Fin 4 → Point), Function.Injective cfg' ∧ (Set.range cfg ⊆ Set.range cfg') := by
  classical
  let s : Finset Point := Finset.univ.image cfg
  obtain ⟨x0, hx0⟩ := Infinite.exists_notMem_finset s
  obtain ⟨x1, hx1⟩ := Infinite.exists_notMem_finset (insert x0 s)
  obtain ⟨x2, hx2⟩ := Infinite.exists_notMem_finset (insert x1 (insert x0 s))
  obtain ⟨x3, hx3⟩ := Infinite.exists_notMem_finset (insert x2 (insert x1 (insert x0 s)))
  have hx10 : x1 ≠ x0 := by
    intro h
    exact hx1 (by simp [h])
  have hx1s : x1 ∉ s := by
    intro h
    exact hx1 (by simp [h])
  have hx21 : x2 ≠ x1 := by
    intro h
    exact hx2 (by simp [h])
  have hx20 : x2 ≠ x0 := by
    intro h
    exact hx2 (by simp [h])
  have hx2s : x2 ∉ s := by
    intro h
    exact hx2 (by simp [h])
  have hx32 : x3 ≠ x2 := by
    intro h
    exact hx3 (by simp [h])
  have hx31 : x3 ≠ x1 := by
    intro h
    exact hx3 (by simp [h])
  have hx30 : x3 ≠ x0 := by
    intro h
    exact hx3 (by simp [h])
  have hx3s : x3 ∉ s := by
    intro h
    exact hx3 (by simp [h])
  let fresh : Fin 4 → Point := fun i => ![x0, x1, x2, x3] i
  have hfresh_inj : Function.Injective fresh := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [fresh, hx10, hx20, hx21, hx30, hx31, hx32] at h ⊢
    all_goals
      first
      | exact hx10 h
      | exact hx10 h.symm
      | exact hx20 h
      | exact hx20 h.symm
      | exact hx21 h
      | exact hx21 h.symm
      | exact hx30 h
      | exact hx30 h.symm
      | exact hx31 h
      | exact hx31 h.symm
      | exact hx32 h
      | exact hx32 h.symm
  have hfresh_not_mem : ∀ i, fresh i ∉ s := by
    intro i
    fin_cases i <;> simp [fresh, hx0, hx1s, hx2s, hx3s]
  have hfresh_disjoint : ∀ i j, fresh i ≠ cfg j := by
    intro i j h
    have hmem : fresh i ∈ s := by
      rw [h]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    exact (hfresh_not_mem i) hmem
  let dup (i : Fin 4) : Prop := ∃ j : Fin 4, j.val < i.val ∧ cfg j = cfg i
  let cfg' : Fin 4 → Point := fun i => if dup i then fresh i else cfg i
  have hdup_of_lt_eq : ∀ {i j : Fin 4}, i.val < j.val → cfg i = cfg j → dup j := by
    intro i j hlt hcfg
    exact ⟨i, hlt, hcfg⟩
  refine ⟨cfg', ?_, ?_⟩
  · intro i j hij
    by_cases hi : dup i <;> by_cases hj : dup j
    · have hfresh : fresh i = fresh j := by
        simpa [cfg', hi, hj] using hij
      exact hfresh_inj hfresh
    · have hbad : fresh i = cfg j := by
        simpa [cfg', hi, hj] using hij
      exact False.elim ((hfresh_disjoint i j) hbad)
    · have hbad : fresh j = cfg i := by
        simpa [cfg', hi, hj] using hij.symm
      exact False.elim ((hfresh_disjoint j i) hbad)
    · have hcfg : cfg i = cfg j := by
        simpa [cfg', hi, hj] using hij
      by_cases hij_lt : i.val < j.val
      · exact False.elim (hj (hdup_of_lt_eq hij_lt hcfg))
      · by_cases hji_lt : j.val < i.val
        · exact False.elim (hi (hdup_of_lt_eq hji_lt hcfg.symm))
        · apply Fin.ext
          omega
  · intro y hy
    rcases hy with ⟨i, rfl⟩
    let p : ℕ → Prop := fun n => ∃ h : n < 4, cfg ⟨n, h⟩ = cfg i
    have hex : ∃ n, p n := ⟨i.val, i.isLt, rfl⟩
    let n := Nat.find hex
    have hn : p n := Nat.find_spec hex
    let j : Fin 4 := ⟨n, hn.1⟩
    have hnotdup : ¬ dup j := by
      rintro ⟨k, hklt, hkcfg⟩
      have hkprop : p k.val := ⟨k.isLt, by
        change cfg k = cfg i
        exact hkcfg.trans hn.2⟩
      have hmin : n ≤ k.val := Nat.find_min' hex hkprop
      change k.val < n at hklt
      omega
    refine ⟨j, ?_⟩
    simpa [cfg', hnotdup, j] using hn.2

/-
Theorem 1: Any configuration of 4 points has a red copy.
-/
theorem theorem_1 (c : Point → Color) (cfg : Fin 4 → Point)
  (h_blue : ∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue)) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  obtain ⟨cfg_ext, hcfg_ext_inj, hcfg_ext_range⟩ := lemma_config_extension cfg
  obtain ⟨cfg_ext_red, hcongr, hred⟩ := theorem_1_distinct c cfg_ext h_blue hcfg_ext_inj
  choose f hf using fun i => hcfg_ext_range ⟨i, rfl⟩
  refine ⟨fun i => cfg_ext_red (f i), ?_, ?_⟩
  · intro i j
    rw [← hcongr (f i) (f j), ← hf i, ← hf j]
  · intro i
    exact hred (f i)

/-
Definition of the coloring used in Theorem 2. The lattice is generated by a regular 2-rhombus. Blue points are within distance 1/2 of lattice points, with specific boundary conditions.
-/
def lattice_color_basis_1 : Point := !₂[(2 : ℝ), 0]
def lattice_color_basis_2 : Point := !₂[(1 : ℝ), Real.sqrt 3]

def lattice_color_set : Set Point :=
  { p | ∃ m n : ℤ, p = m • lattice_color_basis_1 + n • lattice_color_basis_2 }

def is_blue_relative (P O : Point) : Prop :=
  let v := P - O
  dist P O < 0.5 ∨ (dist P O = 0.5 ∧ (v 1 < 0 ∨ (v 1 = 0 ∧ v 0 < 0)))

noncomputable def coloring_theorem_2 (P : Point) : Color :=
  if ∃ L ∈ lattice_color_set, is_blue_relative P L then Color.Blue else Color.Red

/-
The quadratic form m^2 + mn + n^2 is at least 1 for integers m, n not both zero.
-/
lemma int_quadratic_form_ge_1 (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : m^2 + m * n + n^2 ≥ 1 := by
  cases h <;> nlinarith [ sq_nonneg ( m + n ), mul_self_pos.2 ‹_› ]

/-
The minimum distance between two distinct points in the lattice is at least 2.
-/
lemma lattice_min_dist (L1 L2 : Point)
  (h1 : L1 ∈ lattice_color_set)
  (h2 : L2 ∈ lattice_color_set)
  (h_neq : L1 ≠ L2) :
  dist L1 L2 ≥ 2 := by
    -- Let's express the coordinates of L1 and L2 in terms of the lattice basis vectors.
    obtain ⟨m1, n1, hm1⟩ := h1
    obtain ⟨m2, n2, hm2⟩ := h2
    have h_dist : dist L1 L2 = 2 * Real.sqrt ((m1 - m2) ^ 2 + (m1 - m2) * (n1 - n2) + (n1 - n2) ^ 2) := by
      norm_num [ dist_eq_norm, EuclideanSpace.norm_eq, hm1, hm2, lattice_color_basis_1, lattice_color_basis_2 ] ; ring_nf; norm_num; ring_nf;
      rw [ show (m1 : ℝ) * n1 * 4 - m1 * m2 * 8 - m1 * n2 * 4 + m1 ^ 2 * 4 -
            n1 * m2 * 4 - n1 * n2 * 8 + n1 ^ 2 * 4 + m2 * n2 * 4 +
            m2 ^ 2 * 4 + n2 ^ 2 * 4 =
            (m1 * n1 - m1 * m2 * 2 - m1 * n2 + m1 ^ 2 - n1 * m2 -
              n1 * n2 * 2 + n1 ^ 2 + m2 * n2 + m2 ^ 2 + n2 ^ 2) * 4 by ring_nf,
        Real.sqrt_mul' ] <;> norm_num
    generalize_proofs at *; (
    -- Since $m1 \neq m2$ or $n1 \neq n2$, we have $(m1 - m2) ^ 2 + (m1 - m2) * (n1 - n2) + (n1 - n2) ^ 2 \geq 1$.
    have h_ineq : (m1 - m2 : ℝ) ^ 2 + (m1 - m2) * (n1 - n2) + (n1 - n2) ^ 2 ≥ 1 := by
      norm_cast
      generalize_proofs at *; (
      exact int_quadratic_form_ge_1 ( m1 - m2 ) ( n1 - n2 ) ( by contrapose! h_neq; simp_all +decide [ sub_eq_iff_eq_add ] ) |> fun h => by linarith;)
    generalize_proofs at *; (
    exact h_dist.symm ▸ le_mul_of_one_le_right ( by norm_num ) ( Real.le_sqrt_of_sq_le ( by linarith ) ) |> le_trans ( by norm_num ) ;))

/-
Two points in the same blue region cannot be at distance 1.
-/
lemma single_disc_no_dist_1 (P Q L : Point)
  (hP : is_blue_relative P L)
  (hQ : is_blue_relative Q L) :
  dist P Q ≠ 1 := by
    unfold is_blue_relative at *;
    norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at *;
    rcases hP with ( hP | hP ) <;> rcases hQ with ( hQ | hQ ) <;> norm_num [ Real.sqrt_lt' ] at *;
    · linarith [ sq_nonneg ( P 0 - Q 0 - 2 * ( P 0 - L 0 ) ), sq_nonneg ( P 0 - Q 0 + 2 * ( P 0 - L 0 ) ), sq_nonneg ( P 1 - Q 1 - 2 * ( P 1 - L 1 ) ), sq_nonneg ( P 1 - Q 1 + 2 * ( P 1 - L 1 ) ) ];
    · rw [ Real.sqrt_eq_iff_mul_self_eq_of_pos ] at hQ <;> norm_num at *;
      cases hQ.2 <;> nlinarith [ sq_nonneg ( P 0 - L 0 - ( Q 0 - L 0 ) ), sq_nonneg ( P 0 - L 0 + ( Q 0 - L 0 ) ), sq_nonneg ( P 1 - L 1 - ( Q 1 - L 1 ) ), sq_nonneg ( P 1 - L 1 + ( Q 1 - L 1 ) ) ];
    · rw [ Real.sqrt_eq_iff_mul_self_eq_of_pos ] at hP <;> norm_num at *;
      cases hP.2 <;> nlinarith [ sq_nonneg ( P 0 - L 0 - ( Q 0 - L 0 ) ), sq_nonneg ( P 0 - L 0 + ( Q 0 - L 0 ) ), sq_nonneg ( P 1 - L 1 - ( Q 1 - L 1 ) ), sq_nonneg ( P 1 - L 1 + ( Q 1 - L 1 ) ) ];
    · rw [ Real.sqrt_eq_iff_mul_self_eq_of_pos ] at * <;> norm_num at *;
      cases hP.2 <;> cases hQ.2 <;> nlinarith [ sq_nonneg ( P 0 - Q 0 ), sq_nonneg ( P 1 - Q 1 ) ]

/-
Two points in different blue regions cannot be at distance 1.
-/
set_option maxHeartbeats 1000000 in
-- Generated lattice-coloring argument exceeds the default heartbeat limit.
lemma two_discs_no_dist_1 (P Q L1 L2 : Point)
  (hL1 : L1 ∈ lattice_color_set)
  (hL2 : L2 ∈ lattice_color_set)
  (h_neq : L1 ≠ L2)
  (hP : is_blue_relative P L1)
  (hQ : is_blue_relative Q L2) :
  dist P Q ≠ 1 := by
    -- If dist P Q = 1, then by the triangle inequality, L1, P, Q, L2 must be collinear.
    set u : Point := (1 / dist L2 L1) • (L2 - L1);
    by_contra h_contra;
    have h_collinear : dist L1 L2 = 2 ∧ dist P L1 = 0.5 ∧ dist Q L2 = 0.5 := by
      have h_collinear : dist L1 L2 ≥ 2 ∧ dist P L1 ≤ 0.5 ∧ dist Q L2 ≤ 0.5 := by
        exact ⟨ lattice_min_dist L1 L2 hL1 hL2 h_neq, by cases hP <;> norm_num at * <;> linarith, by cases hQ <;> norm_num at * <;> linarith ⟩;
      have h_collinear : dist L1 L2 ≤ dist L1 P + dist P Q + dist Q L2 := by
        exact dist_triangle4 _ _ _ _;
      norm_num [ dist_comm ] at * ; exact ⟨ by linarith, by linarith, by linarith ⟩;
    -- Since $P = L1 + 0.5 * u$ and $Q = L2 - 0.5 * u$, we have $P = L1 + 0.5 * (L2 - L1) / 2$ and $Q = L2 - 0.5 * (L2 - L1) / 2$.
    have hP_eq : P = L1 + (0.5 : ℝ) • u := by
      have h_collinear : dist P L1 = 0.5 ∧ dist P L2 = 1.5 := by
        have h_collinear : dist P L2 ≤ dist P Q + dist Q L2 := by
          exact dist_triangle _ _ _;
        have h_collinear : dist P L2 ≥ dist L1 L2 - dist P L1 := by
          have h_collinear : dist L1 L2 ≤ dist L1 P + dist P L2 := by
            exact dist_triangle _ _ _;
          linarith [ dist_comm L1 P ];
        exact ⟨ by linarith, by norm_num at *; linarith ⟩;
      norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at *;
      norm_num [ Real.sqrt_eq_iff_mul_self_eq_of_pos ] at *;
      ext i; fin_cases i <;> norm_num [ u ] <;> ring_nf at * <;> norm_num at *;
      · norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at *;
        rw [ show ( L2 0 - L1 0 ) ^ 2 + ( L2 1 - L1 1 ) ^ 2 = 4 by linarith ] ; norm_num ; ring_nf;
        grind;
      · norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at *;
        norm_num [ show ( L2 0 - L1 0 ) ^ 2 + ( L2 1 - L1 1 ) ^ 2 = 4 by linarith ] at *;
        grind
    have hQ_eq : Q = L2 - (0.5 : ℝ) • u := by
      have hQ_eq : ‖Q - L2 + (0.5 : ℝ) • u‖ = 0 := by
        have hQ_eq : ‖Q - L2 + (0.5 : ℝ) • u‖^2 = ‖Q - L2‖^2 + ‖(0.5 : ℝ) • u‖^2 + 2 * inner ℝ (Q - L2) ((0.5 : ℝ) • u) := by
          rw [ @norm_add_sq ℝ ] ; norm_num ; ring;
        have hQ_eq : inner ℝ (Q - L2) u = -0.5 := by
          have hQ_eq : inner ℝ (Q - L2) (L2 - L1) = -0.5 * dist L2 L1 := by
            have hQ_eq : ‖Q - L1‖^2 = ‖Q - L2‖^2 + ‖L2 - L1‖^2 + 2 * inner ℝ (Q - L2) (L2 - L1) := by
              rw [ show Q - L1 = ( Q - L2 ) + ( L2 - L1 ) by abel1, norm_add_sq_real ] ; ring;
            have hQ_eq : ‖Q - L1‖ = 1.5 := by
              have hQ_eq : ‖Q - L1‖ ≤ ‖Q - P‖ + ‖P - L1‖ := by
                simpa using norm_add_le ( Q - P ) ( P - L1 );
              have hQ_eq : ‖Q - L1‖ ≥ ‖L1 - L2‖ - ‖Q - L2‖ := by
                have := norm_sub_le ( Q - L1 ) ( Q - L2 ) ; simp_all +decide [ norm_sub_rev ] ;
              norm_num [ dist_eq_norm ] at *;
              linarith [ norm_sub_rev P Q ];
            norm_num [ dist_eq_norm' ] at *;
            norm_num [ norm_sub_rev ] at * ; nlinarith;
          convert congr_arg ( fun x : ℝ => x * ( 1 / dist L2 L1 ) ) hQ_eq using 1 <;> ring_nf;
          · rw [ inner_smul_right ] ; ring;
          · rw [ mul_inv_cancel₀ ( ne_of_gt ( dist_pos.mpr ( by tauto ) ) ), one_mul ];
        have hQ_eq : ‖Q - L2‖ = 0.5 ∧ ‖u‖ = 1 := by
          simp_all +decide [ dist_eq_norm' ];
          norm_num +zetaDelta at *;
          exact ⟨ by simpa only [ norm_sub_rev ] using h_collinear.2.2, by simpa [ norm_smul, h_collinear.1 ] using h_collinear.2.1 ⟩;
        norm_num [ norm_smul, hQ_eq ] at *;
        norm_num [ inner_smul_right ] at * ; aesop;
      norm_num +zetaDelta at *;
      exact eq_sub_of_add_eq <| by
        ext i
        have := congr_arg (fun x : Point => x i) hQ_eq
        norm_num at *
        linarith
    unfold is_blue_relative at *; norm_num [ hP_eq, hQ_eq ] at *;
    norm_num [ norm_smul, h_collinear ] at *;
    cases hP <;> cases hQ <;> linarith

/-
Under the coloring defined for Theorem 2, no two blue points are at distance 1 apart.
-/
lemma coloring_theorem_2_no_blue_dist_1 (P Q : Point)
  (h_dist : dist P Q = 1)
  (hP : coloring_theorem_2 P = Color.Blue)
  (hQ : coloring_theorem_2 Q = Color.Blue) :
  False := by
    -- By definition of coloring_theorem_2, there exist lattice points L_P and L_Q such that P is blue relative to L_P and Q is blue relative to L_Q.
    obtain ⟨L_P, hL_P⟩ : ∃ L_P ∈ lattice_color_set, is_blue_relative P L_P := by
      unfold coloring_theorem_2 at hP; aesop;
    obtain ⟨L_Q, hL_Q⟩ : ∃ L_Q ∈ lattice_color_set, is_blue_relative Q L_Q := by
      unfold coloring_theorem_2 at hQ; aesop;
    by_cases h_eq : L_P = L_Q;
    · exact single_disc_no_dist_1 P Q L_P hL_P.2 ( by aesop ) h_dist;
    · exact absurd ( two_discs_no_dist_1 P Q L_P L_Q hL_P.1 hL_Q.1 h_eq hL_P.2 hL_Q.2 ) ( by aesop )

/-
Definition of the configuration lattice and the set X. The lattice is generated by a regular sqrt(3)/2-rhombus. X is the set of lattice points within a specific radius of the center of a base triangle.
-/
def config_lattice_basis_1 : Point := !₂[Real.sqrt 3 / 2, 0]
def config_lattice_basis_2 : Point := !₂[Real.sqrt 3 / 4, 3 / 4]

def config_lattice : Set Point :=
  { p | ∃ m n : ℤ, p = m • config_lattice_basis_1 + n • config_lattice_basis_2 }

def config_center : Point := (1 / 3 : ℝ) • (config_lattice_basis_1 + config_lattice_basis_2)

def config_radius : ℝ := 2 * Real.sqrt 3 / 3 + 0.5

def config_X : Set Point :=
  { p ∈ config_lattice | dist p config_center < config_radius }

/-
The set X of lattice points within the specified radius is finite.
-/
lemma config_X_finite : config_X.Finite := by
  -- The set of lattice points within a bounded distance from a fixed point is finite.
  have h_bounded : ∃ M : ℝ, ∀ p ∈ config_lattice, dist p config_center < config_radius → ‖p‖ ≤ M := by
    use config_radius + ‖config_center‖ + 1;
    exact fun p hp hp' => by linarith [ norm_sub_norm_le p config_center, dist_eq_norm p config_center ] ;
  -- Since the lattice points are bounded, there are only finitely many pairs (m, n) such that m*v1 + n*v2 lies within the bounded region.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ config_lattice, dist p config_center < config_radius → ‖p‖ ≤ M := h_bounded;
  have h_finite_pairs : ∃ M' : ℝ, ∀ m n : ℤ, ‖m • config_lattice_basis_1 + n • config_lattice_basis_2‖ ≤ M → abs m ≤ M' ∧ abs n ≤ M' := by
    norm_num [ EuclideanSpace.norm_eq, config_lattice_basis_1, config_lattice_basis_2 ];
    refine ⟨ M * 2 + 1, fun m n hmn => ⟨ ?_, ?_ ⟩ ⟩ <;> rw [ Real.sqrt_le_iff ] at hmn <;> ring_nf at * <;> norm_num at *;
    · exact abs_le.mpr ⟨ by nlinarith [ sq_nonneg ( m + n : ℝ ) ], by nlinarith [ sq_nonneg ( m + n : ℝ ) ] ⟩;
    · exact abs_le.mpr ⟨ by nlinarith [ sq_nonneg ( m + n : ℝ ) ], by nlinarith [ sq_nonneg ( m + n : ℝ ) ] ⟩;
  obtain ⟨ M', hM' ⟩ := h_finite_pairs; have h_finite_pairs : Set.Finite { p : Point | ∃ m n : ℤ, p = m • config_lattice_basis_1 + n • config_lattice_basis_2 ∧ ‖p‖ ≤ M } := by
    have h_finite_pairs : Set.Finite { p : ℤ × ℤ | abs p.1 ≤ M' ∧ abs p.2 ≤ M' } := by
      exact Set.Finite.subset ( Set.Finite.prod ( Set.finite_Icc ( -⌈M'⌉₊ : ℤ ) ⌈M'⌉₊ ) ( Set.finite_Icc ( -⌈M'⌉₊ : ℤ ) ⌈M'⌉₊ ) ) fun p hp => ⟨ ⟨ by exact neg_le_of_abs_le <| by exact_mod_cast hp.1.trans <| Nat.le_ceil _, by exact le_of_abs_le <| by exact_mod_cast hp.1.trans <| Nat.le_ceil _ ⟩, ⟨ by exact neg_le_of_abs_le <| by exact_mod_cast hp.2.trans <| Nat.le_ceil _, by exact le_of_abs_le <| by exact_mod_cast hp.2.trans <| Nat.le_ceil _ ⟩ ⟩;
    exact Set.Finite.subset ( h_finite_pairs.image fun p : ℤ × ℤ => p.1 • config_lattice_basis_1 + p.2 • config_lattice_basis_2 ) fun p hp => by obtain ⟨ m, n, rfl, hp ⟩ := hp; exact ⟨ ( m, n ), ⟨ hM' m n hp |>.1, hM' m n hp |>.2 ⟩, rfl ⟩ ;;
  exact h_finite_pairs.subset fun p hp => by obtain ⟨ m, n, rfl, hp' ⟩ := hp.1; exact ⟨ m, n, rfl, hM _ hp.1 hp.2 ⟩ ;

/-
The set X consists exactly of the 12 points listed.
-/
def config_points_list : List (ℤ × ℤ) :=
  [(0,0), (1,0), (0,1), (-1,0), (0,-1), (1,-1), (-1,1), (2,0), (0,2), (1,1), (2,-1), (-1,2)]

set_option maxHeartbeats 1000000 in
-- Generated finite-lattice enumeration exceeds the default heartbeat limit.
lemma config_X_eq_list : config_X = { p | ∃ c ∈ config_points_list, p = c.1 • config_lattice_basis_1 + c.2 • config_lattice_basis_2 } := by
  unfold config_X config_points_list
  generalize_proofs at *;
  apply Set.eq_of_subset_of_subset;
  · intro p hp;
    obtain ⟨ ⟨ m, n, rfl ⟩, hp ⟩ := hp;
    norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at hp;
    unfold config_center config_radius config_lattice_basis_1 config_lattice_basis_2 at hp;
    field_simp at hp;
    rw [ ← Real.sqrt_sq ( show 0 ≤ Real.sqrt 3 * 2 + 3 * 0.5 by positivity ) ] at hp ; rw [ Real.lt_sqrt ( by positivity ) ] at hp ; ring_nf at hp ; norm_num at hp;
    rw [ Real.sq_sqrt ] at hp <;> ring_nf at hp <;> norm_num at hp ⊢;
    · -- By simplifying, we can see that the inequality holds for the given values of m and n.
      have h_simplified : (m : ℝ) ^ 2 + m * n + n^2 - m - n ≤ 3 := by
        by_contra h_contra;
        exact h_contra <| by nlinarith [ Real.sqrt_nonneg 3, Real.sq_sqrt <| show 0 ≤ 3 by norm_num, show ( m : ℝ ) ^ 2 + m * n + n ^ 2 - m - n ≥ 4 by exact_mod_cast Int.le_of_lt_add_one <| by { rw [ ← @Int.cast_lt ℝ ] ; push_cast; nlinarith [ Real.sqrt_nonneg 3, Real.sq_sqrt <| show 0 ≤ 3 by norm_num ] } ] ;
      have h_simplified : m ≤ 2 ∧ m ≥ -2 ∧ n ≤ 2 ∧ n ≥ -2 := by
        norm_cast at h_simplified;
        exact ⟨ by nlinarith only [ h_simplified, sq_nonneg ( m + n ) ], by nlinarith only [ h_simplified, sq_nonneg ( m + n ) ], by nlinarith only [ h_simplified, sq_nonneg ( m + n ) ], by nlinarith only [ h_simplified, sq_nonneg ( m + n ) ] ⟩;
      rcases h_simplified with ⟨ hm₁, hm₂, hn₁, hn₂ ⟩ ; interval_cases m <;> interval_cases n <;> norm_num at hp ⊢;
      all_goals norm_num at *;
    · field_simp;
      rcases m with ⟨ _ | _ | m ⟩ <;> rcases n with ⟨ _ | _ | n ⟩ <;> norm_num at * <;> ring_nf at * <;> nlinarith;
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := hp
    generalize_proofs at *;
    refine ⟨ ⟨ c.1, c.2, rfl ⟩, ?_ ⟩
    unfold config_center config_radius config_lattice_basis_1 config_lattice_basis_2; norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] ; ring_nf ; norm_num;
    rw [ Real.sqrt_lt' ] <;> ring_nf <;> norm_num;
    · fin_cases hc <;> norm_num <;> nlinarith [ Real.sqrt_nonneg 3, Real.sq_sqrt ( show 0 ≤ 3 by norm_num ) ];
    · positivity

/-
The covering radius of the lattice is 2*sqrt(3)/3. That is, for any point P, there is a lattice point L within distance 2*sqrt(3)/3.
-/
lemma lattice_covering_radius (P : Point) :
  ∃ L ∈ lattice_color_set, dist P L ≤ 2 * Real.sqrt 3 / 3 := by
    -- By definition of lattice_color_set, there exists a point L in the lattice such that P - L is within the parallelogram generated by lattice_color_basis_1 and lattice_color_basis_2.
    obtain ⟨L, hL⟩ : ∃ L : ℤ × ℤ, dist P (L.1 • lattice_color_basis_1 + L.2 • lattice_color_basis_2) ≤ 2 * Real.sqrt 3 / 3 := by
      obtain ⟨m, n, hm⟩ : ∃ m n : ℝ, P = m • lattice_color_basis_1 + n • lattice_color_basis_2 := by
        unfold lattice_color_basis_1 lattice_color_basis_2;
        -- We can solve the system of linear equations given by $P = m • ![2, 0] + n • ![1, Real.sqrt 3]$ to find $m$ and $n$.
        have h_solve : ∃ m n : ℝ, m * 2 + n * 1 = P 0 ∧ m * 0 + n * Real.sqrt 3 = P 1 := by
          exact ⟨ ( P 0 - P 1 / Real.sqrt 3 ) / 2, P 1 / Real.sqrt 3, by ring, by ring_nf; norm_num ⟩;
        obtain ⟨ m, n, hm, hn ⟩ := h_solve; use m, n; ext i; fin_cases i <;> norm_num <;> linarith!;
      -- Let $m = k + a$ and $n = l + b$ where $k, l \in \mathbb{Z}$ and $0 \leq a, b < 1$.
      obtain ⟨k, l, a, b, hk, hl, ha, hb⟩ : ∃ k l : ℤ, ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 ∧ m = k + a ∧ n = l + b := by
        exact ⟨ ⌊m⌋, ⌊n⌋, m - ⌊m⌋, n - ⌊n⌋, Int.fract_nonneg _, Int.fract_lt_one _, Int.fract_nonneg _, Int.fract_lt_one _, by ring, by ring ⟩;
      -- We need to show that the distance from $P$ to the nearest lattice point is at most $2\sqrt{3}/3$.
      have h_dist : dist (a • lattice_color_basis_1 + b • lattice_color_basis_2) 0 ≤ 2 * Real.sqrt 3 / 3 ∨ dist (a • lattice_color_basis_1 + b • lattice_color_basis_2) (lattice_color_basis_1) ≤ 2 * Real.sqrt 3 / 3 ∨ dist (a • lattice_color_basis_1 + b • lattice_color_basis_2) (lattice_color_basis_2) ≤ 2 * Real.sqrt 3 / 3 ∨ dist (a • lattice_color_basis_1 + b • lattice_color_basis_2) (lattice_color_basis_1 + lattice_color_basis_2) ≤ 2 * Real.sqrt 3 / 3 := by
        norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at *;
        unfold lattice_color_basis_1 lattice_color_basis_2; norm_num [ Real.sqrt_le_iff ] ; ring_nf ; norm_num;
        contrapose! hb;
        intro hb' hm' hn';
        nlinarith only [ hb, hk, hl, ha, hb', mul_nonneg ha hk, mul_nonneg ha ( sub_nonneg_of_le hl.le ), mul_nonneg ha ( sub_nonneg_of_le hb'.le ), mul_nonneg hk ( sub_nonneg_of_le hl.le ), mul_nonneg hk ( sub_nonneg_of_le hb'.le ), mul_nonneg ( sub_nonneg_of_le hl.le ) ( sub_nonneg_of_le hb'.le ) ];
      rcases h_dist with h|h|h|h <;> simp_all +decide [ dist_eq_norm ];
      · refine ⟨ k, l, ?_ ⟩ ; convert h using 1 ; ring_nf!; norm_num [ EuclideanSpace.norm_eq ] ; ring_nf!;
      · use k + 1, l;
        convert h using 2 ; ext i ; fin_cases i <;> norm_num <;> ring;
      · use k, l + 1;
        convert h using 2 ; ext i ; fin_cases i <;> norm_num <;> ring;
      · use k + 1, l + 1;
        convert h using 2 ; ext i ; fin_cases i <;> norm_num <;> ring;
    exact ⟨ _, ⟨ L.1, L.2, rfl ⟩, hL ⟩

/-
Any disc of radius `config_radius` contains a full blue region (weak inequality version).
-/
lemma lemma_A_weak (C : Point) :
  ∃ L ∈ lattice_color_set, ∀ P, is_blue_relative P L → dist P C ≤ config_radius := by
    obtain ⟨L, hL_in, hL_dist⟩ := lattice_covering_radius C
    use L, hL_in
    intro P hP
    have h_dist_PL : dist P L ≤ 0.5 := by
      unfold is_blue_relative at hP
      cases hP
      · linarith
      · linarith
    have h_tri : dist P C ≤ dist P L + dist L C := dist_triangle P L C
    rw [dist_comm L C] at h_tri
    unfold config_radius
    linarith

/-
The distance from any configuration lattice point to the center is never equal to the configuration radius.
-/
lemma lemma_boundary_irrational (C : Point) (L : Point)
  (hL : L ∈ config_lattice)
  (hC : C = config_center) :
  dist L C ≠ config_radius := by
    obtain ⟨ m, n, hm ⟩ := hL;
    norm_num [ dist_eq_norm, EuclideanSpace.norm_eq, hm, hC, config_center ];
    rw [ Real.sqrt_eq_iff_mul_self_eq_of_pos ] <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2, config_radius ] <;> ring_nf <;> norm_num;
    · by_contra h_contra;
      exact Nat.Prime.irrational_sqrt ( by norm_num : Nat.Prime 3 ) ⟨ ( 1 / 4 + - ( 3 * m * ( 1 / 4 ) ) + 3 * m * n * ( 1 / 4 ) + 3 * m ^ 2 * ( 1 / 4 ) + - ( 3 * n * ( 1 / 8 ) ) + 3 * n ^ 2 * ( 1 / 16 ) + - ( n * ( 3 / 8 ) ) + n ^ 2 * ( 9 / 16 ) - 1 / 4 - 4 / 3 ) / ( 2 / 3 ), by push_cast [ ← h_contra ] ; ring ⟩;
    · positivity

/-
If three vectors sum to zero and are not all zero, they cannot all belong to the "red boundary" set (upper half plane plus non-negative x-axis).
-/
def is_red_boundary_vector (v : Point) : Prop :=
  v 1 > 0 ∨ (v 1 = 0 ∧ v 0 ≥ 0)

lemma equilateral_triangle_not_red_boundary (v1 v2 v3 : Point)
  (h_sum : v1 + v2 + v3 = 0)
  (h_nonzero : v1 ≠ 0) :
  ¬ (is_red_boundary_vector v1 ∧ is_red_boundary_vector v2 ∧ is_red_boundary_vector v3) := by
    intro h
    have hsum0 := congr_arg (fun x : Point => x 0) h_sum
    have hsum1 := congr_arg (fun x : Point => x 1) h_sum
    norm_num [ is_red_boundary_vector ] at h
    norm_num at hsum0 hsum1
    rcases h with ⟨h1, h2, h3⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals try linarith
    exact h_nonzero <| by
      ext i
      fin_cases i
      · norm_num
        linarith [h1.2, h2.2, h3.2]
      · norm_num
        exact h1.1

/-
Definition of the Blue region relative to a lattice point L.
-/
def Blue (L : Point) : Set Point := { P | is_blue_relative P L }

/-
If three points map to an equilateral triangle on the boundary of the blue region of L, then at least one is blue.
-/

end
end OpenProofs.Lib.Juhasz214

/-!
Adapted from the public Lean formalization of Rozalia Juhasz's 1979 proof.
Formal authors: Aristotle and Wouter van Doorn.
Source: https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos214.lean
Source blob: fc5f640f5e9afca68c3c14aed8894a2d09f6d3ac.
This port uses a distinct namespace and an explicit distance congruence predicate.
-/
namespace OpenProofs.Lib.Juhasz214
open scoped BigOperators Real Nat Pointwise
attribute [local instance] Classical.propDecidable
set_option relaxedAutoImplicit false
set_option autoImplicit false
noncomputable section

lemma lemma_triangle_blue_intersection (L : Point) (p1 p2 p3 : Point) (f : Point ≃ᵃⁱ[ℝ] Point)
  (h_center : p1 + p2 + p3 = 3 • (f.symm L))
  (h_dist : dist (f p1) L = 0.5 ∧ dist (f p2) L = 0.5 ∧ dist (f p3) L = 0.5)
  (_h_tri : dist (f p1) (f p2) = 0.5 * Real.sqrt 3 ∧ dist (f p2) (f p3) = 0.5 * Real.sqrt 3 ∧ dist (f p3) (f p1) = 0.5 * Real.sqrt 3) :
  f p1 ∈ Blue L ∨ f p2 ∈ Blue L ∨ f p3 ∈ Blue L := by
    -- By `equilateral_triangle_not_red_boundary`, not all $v_i$ are in the red boundary.
    have h_not_all_red_boundary : ¬ (is_red_boundary_vector (f p1 - L) ∧ is_red_boundary_vector (f p2 - L) ∧ is_red_boundary_vector (f p3 - L)) := by
      apply equilateral_triangle_not_red_boundary;
      · have h_sum_1 : f (p1 + p2 + p3) = f p1 + f p2 + f p3 - 2 • f 0 := by
          have h_sum : ∀ (p q : Point), f (p + q) = f p + f q - f 0 := by
            intro p q; have := f.map_vadd 0 ( p + q ) ; have := f.map_vadd 0 p; have := f.map_vadd 0 q; simp_all +decide [ add_assoc ] ;
            abel1;
          rw [ h_sum, h_sum ] ; abel_nf;
        have h_sum : f (3 • f.symm L) = 3 • f (f.symm L) - 2 • f 0 := by
          have h_sum : ∀ (x y : Point), f (x + y) = f x + f y - f 0 := by
            intro x y; exact (by
            have := f.map_vadd 0 ( x + y ) ; have := f.map_vadd 0 x; have := f.map_vadd 0 y; simp_all +decide [add_left_comm,
              add_comm] ;);
          rw [ show 3 • f.symm L = f.symm L + f.symm L + f.symm L by ext i; norm_num; ring, h_sum, h_sum ] ; ext i ; norm_num ; ring;
        have hs : f p1 + f p2 + f p3 = 3 • L := by
          ext i
          have hi := congrArg (fun x : Point => x i) (by
            calc
              f p1 + f p2 + f p3 - 2 • f 0 = f (p1 + p2 + p3) := h_sum_1.symm
              _ = f (3 • f.symm L) := by rw [h_center]
              _ = 3 • L - 2 • f 0 := by simpa using h_sum)
          norm_num at hi ⊢
          linarith
        ext i
        have hi := congrArg (fun x : Point => x i) hs
        norm_num at hi ⊢
        linarith
      · intro h; norm_num [ sub_eq_zero.mp h ] at h_dist
    have hred (P : Point) (hd : dist P L = 0.5) (hn : P ∉ Blue L) :
        is_red_boundary_vector (P - L) := by
      have hb : ¬ ((P - L) 1 < 0 ∨ ((P - L) 1 = 0 ∧ (P - L) 0 < 0)) := by
        intro hb
        exact hn (Or.inr ⟨hd, hb⟩)
      have hy : 0 ≤ (P - L) 1 := le_of_not_gt (fun h => hb (Or.inl h))
      rcases lt_or_eq_of_le hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr ⟨hy.symm, le_of_not_gt (fun hx => hb (Or.inr ⟨hy.symm, hx⟩))⟩
    by_contra h
    push Not at h
    exact h_not_all_red_boundary
      ⟨hred _ h_dist.1 h.1, hred _ h_dist.2.1 h.2.1, hred _ h_dist.2.2 h.2.2⟩

/-
The cardinality of the configuration X is 12.
-/
lemma lemma_config_X_card : config_X.ncard = 12 := by
  -- Since config_X is equal to the set generated by config_points_list, and that set has 12 elements, the cardinality of config_X is 12.
  have h_card_eq : config_X = Finset.image (fun p : ℤ × ℤ => p.1 • config_lattice_basis_1 + p.2 • config_lattice_basis_2) (Finset.image (fun p : ℤ × ℤ => p) (config_points_list.toFinset)) := by
    convert config_X_eq_list using 1 ; aesop;
  rw [ h_card_eq, Set.ncard_coe_finset, Finset.card_image_of_injective ] <;> norm_num [ Function.Injective ];
  · decide +revert;
  · intros a b c d h
    have h0 := congr_arg (fun x : Point => x 0) h
    have h1 := congr_arg (fun x : Point => x 1) h
    norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] at h0 h1
    aesop

/-
If a point in the fundamental triangle is at distance at least 0.5 from all vertices, it must be the centroid (1/3, 1/3).
-/
lemma lemma_fundamental_triangle_unique_max (u v : ℝ)
  (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
  let b1 := config_lattice_basis_1
  let b2 := config_lattice_basis_2
  let P := u • b1 + v • b2
  (dist P 0 ≥ 0.5 ∧ dist P b1 ≥ 0.5 ∧ dist P b2 ≥ 0.5) →
  (u = 1/3 ∧ v = 1/3) := by
    norm_num [ config_lattice_basis_1, config_lattice_basis_2, dist_eq_norm, EuclideanSpace.norm_eq ];
    intro h₁ h₂ h₃; rw [ Real.le_sqrt ] at * <;> try positivity;
    constructor <;> ring_nf at * <;> norm_num at * <;> nlinarith [ Real.sqrt_nonneg 3, Real.sq_sqrt ( show 0 ≤ 3 by norm_num ) ]

/-
For any point P, either there is a lattice point strictly within distance 0.5, or P is the circumcenter of an equilateral triangle of lattice points with side sqrt(3)/2 at distance 0.5.
-/
set_option maxHeartbeats 1000000 in
-- Generated lattice-covering case split exceeds the default heartbeat limit.
lemma lemma_lattice_cover_cases (P : Point) :
  (∃ L ∈ config_lattice, dist P L < 0.5) ∨
  (∃ L1 L2 L3 : Point, L1 ∈ config_lattice ∧ L2 ∈ config_lattice ∧ L3 ∈ config_lattice ∧
    dist P L1 = 0.5 ∧ dist P L2 = 0.5 ∧ dist P L3 = 0.5 ∧
    dist L1 L2 = Real.sqrt 3 / 2 ∧ dist L2 L3 = Real.sqrt 3 / 2 ∧ dist L3 L1 = Real.sqrt 3 / 2) := by
      apply Classical.byContradiction
      intro h_no_close_lattice;
      -- By definition of config_lattice, there exist integers m and n such that P = m • config_lattice_basis_1 + n • config_lattice_basis_2 + u • config_lattice_basis_1 + v • config_lattice_basis_2 for some u, v in [0, 1).
      obtain ⟨m, n, u, v, hu, hv, h_eq⟩ : ∃ m n : ℤ, ∃ u v : ℝ, 0 ≤ u ∧ u < 1 ∧ 0 ≤ v ∧ v < 1 ∧ P = m • config_lattice_basis_1 + n • config_lattice_basis_2 + u • config_lattice_basis_1 + v • config_lattice_basis_2 := by
        obtain ⟨m, n, u, v, hu, hv, h_eq⟩ : ∃ m n : ℤ, ∃ u v : ℝ, P = m • config_lattice_basis_1 + n • config_lattice_basis_2 + u • config_lattice_basis_1 + v • config_lattice_basis_2 := by
          -- By definition of config_lattice_basis_1 and config_lattice_basis_2, we can express any point P as a linear combination of these basis vectors.
          obtain ⟨u, v, hu⟩ : ∃ u v : ℝ, P = u • config_lattice_basis_1 + v • config_lattice_basis_2 := by
            -- We can solve the system of linear equations given by P = u • config_lattice_basis_1 + v • config_lattice_basis_2 to find u and v.
            have h_solve : ∀ (x y : ℝ), ∃ u v : ℝ, x = u * (Real.sqrt 3 / 2) + v * (Real.sqrt 3 / 4) ∧ y = v * (3 / 4) := by
              exact fun x y => ⟨ ( x - ( y * ( 4 / 3 ) ) * ( Real.sqrt 3 / 4 ) ) / ( Real.sqrt 3 / 2 ), y * ( 4 / 3 ), by rw [ div_mul_cancel₀ _ ( by positivity ) ] ; ring, by ring ⟩;
            obtain ⟨ u, v, hu, hv ⟩ := h_solve ( P 0 ) ( P 1 ) ; use u, v; ext i; fin_cases i <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] <;> linarith!;
          exact ⟨ 0, 0, u, v, by simpa using hu ⟩;
        refine ⟨ m + ⌊u⌋, n + ⌊v⌋, u - ⌊u⌋, v - ⌊v⌋, ?_, ?_, ?_, ?_, ?_ ⟩ <;> norm_num;
        · exact Int.fract_lt_one u;
        · exact Int.fract_lt_one v;
        · rw [ Int.fract, Int.fract ] ; ext i ; norm_num ; ring_nf;
          rw [ Int.fract, Int.fract ] ; ring;
      -- Consider two cases: $u + v \leq 1$ and $u + v > 1$.
      by_cases h_case : u + v ≤ 1;
      · -- If $u + v \leq 1$, then by `lemma_fundamental_triangle_cover`, either $dist(P', V) < 0.5$ for some $V \in \{0, b_1, b_2\}$, or $dist(P', V) \geq 0.5$ for all $V \in \{0, b_1, b_2\}$.
        obtain h_dist | h_dist : (∃ V ∈ ({0, config_lattice_basis_1, config_lattice_basis_2} : Set Point), dist (u • config_lattice_basis_1 + v • config_lattice_basis_2) V < 0.5) ∨ (∀ V ∈ ({0, config_lattice_basis_1, config_lattice_basis_2} : Set Point), dist (u • config_lattice_basis_1 + v • config_lattice_basis_2) V ≥ 0.5) := by
          exact Classical.or_iff_not_imp_left.2 fun h => by push Not at h; exact h;
        · obtain ⟨ V, hV₁, hV₂ ⟩ := h_dist;
          refine h_no_close_lattice <| Or.inl ⟨ m • config_lattice_basis_1 + n • config_lattice_basis_2 + V, ?_, ?_ ⟩ <;> simp_all +decide [ dist_eq_norm ];
          · rcases hV₁ with ( rfl | rfl | rfl ) <;> [ exact ⟨ m, n, by norm_num ⟩ ; exact ⟨ m + 1, n, by ext i ; fin_cases i <;> norm_num <;> ring ⟩ ; exact ⟨ m, n + 1, by ext i ; fin_cases i <;> norm_num <;> ring ⟩ ];
          · convert hV₂ using 2 ; abel_nf;
        · -- If $dist(P', V) \geq 0.5$ for all $V \in \{0, b_1, b_2\}$, then by `lemma_fundamental_triangle_unique_max`, $u = v = 1/3$.
          have h_u_v : u = 1 / 3 ∧ v = 1 / 3 := by
            apply lemma_fundamental_triangle_unique_max u v hu h_eq.left h_case;
            exact ⟨ h_dist 0 ( by norm_num ), h_dist config_lattice_basis_1 ( by norm_num ), h_dist config_lattice_basis_2 ( by norm_num ) ⟩;
          refine h_no_close_lattice <| Or.inr ⟨ m • config_lattice_basis_1 + n • config_lattice_basis_2, m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_1, m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_2, ?_, ?_, ?_, ?_, ?_ ⟩ <;> norm_num [ h_u_v, h_eq ];
          · exact ⟨ m, n, rfl ⟩;
          · exact ⟨ m + 1, n, by ext i; fin_cases i <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] ; ring ⟩;
          · exact ⟨ m, n + 1, by ext i; fin_cases i <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] <;> ring ⟩;
          · norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ];
            unfold config_lattice_basis_1 config_lattice_basis_2; norm_num; ring_nf; norm_num;
          · norm_num [ dist_eq_norm, EuclideanSpace.norm_eq, config_lattice_basis_1, config_lattice_basis_2 ];
            ring_nf; norm_num;
            ring;
      · -- Let $u' = 1 - u$ and $v' = 1 - v$. Then $u' + v' < 1$.
        set u' := 1 - u
        set v' := 1 - v
        have h_case2 : u' + v' < 1 := by
          exact show ( 1 - u ) + ( 1 - v ) < 1 from by linarith;
        -- By `lemma_fundamental_triangle_cover`, either there is a vertex within distance 0.5, or the point is the centroid.
        by_cases h_case2_cover : dist (u' • config_lattice_basis_1 + v' • config_lattice_basis_2) 0 < 0.5 ∨ dist (u' • config_lattice_basis_1 + v' • config_lattice_basis_2) config_lattice_basis_1 < 0.5 ∨ dist (u' • config_lattice_basis_1 + v' • config_lattice_basis_2) config_lattice_basis_2 < 0.5;
        · rcases h_case2_cover with h|h|h <;> simp_all +decide [ dist_eq_norm ];
          · have := h_no_close_lattice.1 ( m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_1 + config_lattice_basis_2 ) ?_ <;> norm_num at *;
            · apply this.not_gt
              calc
                _ = ‖u' • config_lattice_basis_1 + v' • config_lattice_basis_2‖ := by
                  rw [← norm_neg]
                  congr 1
                  ext i
                  simp [u', v']
                  ring
                _ < 1 / 2 := h
            · exact ⟨ m + 1, n + 1, by ext i; fin_cases i <;> norm_num <;> ring ⟩;
          · have := h_no_close_lattice.1 ( m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_2 ) ?_ <;> norm_num at *;
            · apply this.not_gt
              calc
                _ = ‖u' • config_lattice_basis_1 + v' • config_lattice_basis_2 - config_lattice_basis_1‖ := by
                  rw [← norm_neg]
                  congr 1
                  ext i
                  simp [u', v']
                  ring
                _ < 1 / 2 := h
            · exact ⟨ m, n + 1, by ext i; fin_cases i <;> norm_num <;> ring ⟩;
          · have := h_no_close_lattice.1 ( m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_1 ) ?_ <;> norm_num at *;
            · apply this.not_gt
              calc
                _ = ‖u' • config_lattice_basis_1 + v' • config_lattice_basis_2 - config_lattice_basis_2‖ := by
                  rw [← norm_neg]
                  congr 1
                  ext i
                  simp [u', v']
                  ring
                _ < 1 / 2 := h
            · exact ⟨ m + 1, n, by ext i; fin_cases i <;> norm_num <;> ring ⟩;
        · -- By `lemma_fundamental_triangle_unique_max`, if $u' + v' < 1$ and the point is not within distance 0.5 of any vertex, then $u' = v' = 1/3$.
          have h_case2_unique : u' = 1 / 3 ∧ v' = 1 / 3 := by
            apply lemma_fundamental_triangle_unique_max u' v' (by
            exact sub_nonneg_of_le hv.le) (by
            exact sub_nonneg_of_le h_eq.2.1.le) (by
            linarith);
            exact ⟨ le_of_not_gt fun h => h_case2_cover <| Or.inl h, le_of_not_gt fun h => h_case2_cover <| Or.inr <| Or.inl h, le_of_not_gt fun h => h_case2_cover <| Or.inr <| Or.inr h ⟩;
          norm_num [ show u = 2 / 3 by linear_combination -h_case2_unique.1, show v = 2 / 3 by linear_combination -h_case2_unique.2 ] at *;
          refine h_no_close_lattice.2 ( m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_1 ) ?_ ( m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_2 ) ?_ ( m • config_lattice_basis_1 + n • config_lattice_basis_2 + config_lattice_basis_1 + config_lattice_basis_2 ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [ h_eq, dist_eq_norm ];
          any_goals rw [ EuclideanSpace.norm_eq ] ; norm_num [ config_lattice_basis_1, config_lattice_basis_2 ];
          any_goals rw [ Real.sqrt_eq_iff_mul_self_eq ] <;> ring_nf <;> norm_num;
          · exact ⟨ m + 1, n, by ext i; fin_cases i <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] ; ring ⟩;
          · exact ⟨ m, n + 1, by ext i; fin_cases i <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] <;> ring ⟩;
          · exact ⟨ m + 1, n + 1, by ext i; fin_cases i <;> norm_num [ config_lattice_basis_1, config_lattice_basis_2 ] <;> ring ⟩

/-
For an equilateral triangle with side sqrt(3)/2 and circumradius 0.5, the circumcenter is the centroid.
-/
lemma lemma_equilateral_circumcenter_is_centroid (A B C P : Point)
  (hPA : dist P A = 0.5)
  (hPB : dist P B = 0.5)
  (hPC : dist P C = 0.5)
  (hAB : dist A B = Real.sqrt 3 / 2)
  (hBC : dist B C = Real.sqrt 3 / 2)
  (hCA : dist C A = Real.sqrt 3 / 2) :
  A + B + C = 3 • P := by
  have hs (X Y : Point) (r : ℝ) (hd : dist X Y = r) :
      (X 0 - Y 0)^2 + (X 1 - Y 1)^2 = r^2 := by
    have hh := congrArg (fun t : ℝ => t^2) hd
    simpa [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using hh
  have h1 := hs P A _ hPA
  have h2 := hs P B _ hPB
  have h3 := hs P C _ hPC
  have h4 := hs A B _ hAB
  have h5 := hs B C _ hBC
  have h6 := hs C A _ hCA
  have hsum : (A 0 + B 0 + C 0 - 3 * P 0)^2 +
      (A 1 + B 1 + C 1 - 3 * P 1)^2 = 0 := by
    linear_combination 3 * h1 + 3 * h2 + 3 * h3 - h4 - h5 - h6 -
      (3 / 4) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  ext i
  fin_cases i <;> norm_num
  · nlinarith only [hsum, sq_nonneg (A 1 + B 1 + C 1 - 3 * P 1)]
  · nlinarith only [hsum, sq_nonneg (A 0 + B 0 + C 0 - 3 * P 0)]

/-
For any isometry f, the image of the configuration X contains a blue point.
-/
lemma lemma_config_intersects_blue (f : Point ≃ᵃⁱ[ℝ] Point) :
  ∃ P ∈ f '' config_X, coloring_theorem_2 P = Color.Blue := by
    by_contra! h_contra;
    -- By `lemma_A_weak`, there exists $L_{color} \in \text{lattice\_color\_set}$ such that the blue region of $L_{color}$ is contained in the disk $D(C', \text{config\_radius})$.
    obtain ⟨L_color, hL_color⟩ : ∃ L_color ∈ lattice_color_set, ∀ P, is_blue_relative P L_color → dist P (f config_center) ≤ config_radius := by
      exact lemma_A_weak (f config_center);
    -- By `lemma_lattice_cover_cases`, there are two cases for $Q = f^{-1}(L_{color})$.
    obtain ⟨Q, hQ⟩ : ∃ Q, f Q = L_color := by
      exact f.surjective L_color
    have hQ_cases : (∃ L ∈ config_lattice, dist Q L < 0.5) ∨ (∃ L1 L2 L3 : Point, L1 ∈ config_lattice ∧ L2 ∈ config_lattice ∧ L3 ∈ config_lattice ∧ dist Q L1 = 0.5 ∧ dist Q L2 = 0.5 ∧ dist Q L3 = 0.5 ∧ dist L1 L2 = Real.sqrt 3 / 2 ∧ dist L2 L3 = Real.sqrt 3 / 2 ∧ dist L3 L1 = Real.sqrt 3 / 2) := by
      exact lemma_lattice_cover_cases Q;
    obtain h | h := hQ_cases;
    · obtain ⟨ L, hL₁, hL₂ ⟩ := h;
      have hL₃ : dist (f L) L_color < 0.5 := by
        convert hL₂ using 1;
        rw [ ← hQ ];
        rw [ dist_comm, f.isometry.dist_eq ];
      have hL₄ : coloring_theorem_2 (f L) = Color.Blue := by
        exact if_pos ⟨ L_color, hL_color.1, Or.inl hL₃ ⟩;
      exact h_contra (f L) (by
      exact ⟨ L, ⟨ hL₁, by
        have hL₅ : dist (f L) (f config_center) ≤ config_radius := by
          apply hL_color.right;
          exact Or.inl hL₃;
        have hL₆ : dist (f L) (f config_center) = dist L config_center := by
          exact f.isometry.dist_eq _ _;
        refine lt_of_le_of_ne ( hL₆ ▸ hL₅ ) ?_
        apply lemma_boundary_irrational
        · assumption
        · rfl
        ⟩, rfl ⟩) hL₄;
    · obtain ⟨L1, L2, L3, hL1, hL2, hL3, hQ1, hQ2, hQ3, hL1L2, hL2L3, hL3L1⟩ := h
      have h_fL1 : dist L_color (f L1) = 0.5 ∧ dist L_color (f L2) = 0.5 ∧ dist L_color (f L3) = 0.5 := by
        aesop
      have h_fL1L2 : dist (f L1) (f L2) = Real.sqrt 3 / 2 ∧ dist (f L2) (f L3) = Real.sqrt 3 / 2 ∧ dist (f L3) (f L1) = Real.sqrt 3 / 2 := by
        exact ⟨ by simpa [ dist_comm ] using f.isometry.dist_eq L1 L2 |> fun x => x.trans hL1L2, by simpa [ dist_comm ] using f.isometry.dist_eq L2 L3 |> fun x => x.trans hL2L3, by simpa [ dist_comm ] using f.isometry.dist_eq L3 L1 |> fun x => x.trans hL3L1 ⟩;
      have h_fL1_blue : f L1 ∈ Blue L_color ∨ f L2 ∈ Blue L_color ∨ f L3 ∈ Blue L_color := by
        apply lemma_triangle_blue_intersection L_color L1 L2 L3 f;
        · have h_fL1L2 : L1 + L2 + L3 = 3 • Q := by
            apply_rules [ lemma_equilateral_circumcenter_is_centroid ];
          aesop;
        · exact ⟨ by rw [ dist_comm ] ; exact h_fL1.1, by rw [ dist_comm ] ; exact h_fL1.2.1, by rw [ dist_comm ] ; exact h_fL1.2.2 ⟩;
        · exact ⟨ by rw [ h_fL1L2.1 ] ; ring, by rw [ h_fL1L2.2.1 ] ; ring, by rw [ h_fL1L2.2.2 ] ; ring ⟩;
      obtain h | h | h := h_fL1_blue <;> simp_all +decide [ Blue ];
      · apply h_contra L1;
        · refine ⟨ hL1, ?_ ⟩
          have := hL_color.2 ( f L1 ) h; simp_all +decide [ dist_comm ] ;
          refine lt_of_le_of_ne this ?_
          apply_rules [ lemma_boundary_irrational ];
        · unfold coloring_theorem_2; aesop;
      · have h_fL2_in_X : dist (f L2) (f config_center) < config_radius := by
          refine lt_of_le_of_ne ( hL_color.2 _ h ) ?_
          have h_fL2_in_X : dist (f L2) (f config_center) ≠ config_radius := by
            have h_fL2_in_X : dist L2 config_center ≠ config_radius := by
              apply lemma_boundary_irrational
              · assumption
              · exact rfl
            convert h_fL2_in_X using 1;
            exact f.isometry.dist_eq _ _;
          exact h_fL2_in_X;
        have h_fL2_in_X : L2 ∈ config_X := by
          exact ⟨ hL2, by simpa [ dist_comm ] using h_fL2_in_X ⟩;
        exact h_contra L2 h_fL2_in_X ( by unfold coloring_theorem_2; aesop );
      · have h_fL3_in_X : f L3 ∈ f '' config_X := by
          have h_fL3_in_X : dist (f L3) (f config_center) ≤ config_radius := by
            exact hL_color.2 _ h;
          have h_fL3_in_X : dist L3 config_center < config_radius := by
            exact lt_of_le_of_ne ( by simpa [ dist_comm ] using h_fL3_in_X ) fun h => by have := lemma_boundary_irrational config_center L3 hL3 rfl; aesop;
          exact ⟨ L3, ⟨ hL3, h_fL3_in_X ⟩, rfl ⟩;
        exact h_contra L3 ( by
          exact f.injective.mem_set_image.mp h_fL3_in_X |> fun h => by aesop; ) ( by
          exact if_pos ⟨ L_color, hL_color.1, h ⟩ )

/-
There exists a coloring of the plane without blue points at distance 1 and a configuration X consisting of 12 points such that any configuration which is congruent to X contains necessarily a blue point.
-/
theorem theorem_2 :
  ∃ (c : Point → Color) (X : Set Point),
    (∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue)) ∧
    X.Finite ∧ X.ncard = 12 ∧
    ∀ (X' : Set Point), (∃ f : Point ≃ᵃⁱ[ℝ] Point, f '' X = X') → ∃ P ∈ X', c P = Color.Blue := by
      use coloring_theorem_2, config_X;
      refine ⟨ ?_, ?_, ?_, ?_ ⟩
      · exact fun P Q h => fun h' => coloring_theorem_2_no_blue_dist_1 P Q h h'.1 h'.2;
      · exact config_X_finite;
      · exact lemma_config_X_card;
      · rintro X' ⟨ f, rfl ⟩ ; exact lemma_config_intersects_blue f;

end
end OpenProofs.Lib.Juhasz214
