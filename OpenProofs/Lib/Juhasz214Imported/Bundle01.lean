import OpenProofs.Lib.Juhasz214Imported.Bundle00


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

lemma lemma_rhombus_properties (a : ℝ) (P Q R S : Point)
  (h_rhombus : regular_t_rhombus a P Q S R) :
  S - P = R - Q ∧ dist Q S = a := by
  rcases h_rhombus with ⟨hPQ, hQS, hSP, hQR, hRS, hSQ, hPR⟩
  constructor
  · let u : Point := Q - P
    let v : Point := S - P
    let z : Point := R - Q
    have hu : ‖u‖ = a := by
      dsimp [u]
      rw [← dist_eq_norm, dist_comm]
      exact hPQ
    have hv : ‖v‖ = a := by
      dsimp [v]
      rw [← dist_eq_norm]
      exact hSP
    have hz : ‖z‖ = a := by
      dsimp [z]
      rw [← dist_eq_norm, dist_comm]
      exact hQR
    have hvu : ‖v - u‖ = a := by
      dsimp [u, v]
      rw [show S - P - (Q - P) = S - Q by abel]
      rw [← dist_eq_norm]
      exact hSQ
    have huz : ‖u + z‖ = a * Real.sqrt 3 := by
      dsimp [u, z]
      rw [show Q - P + (R - Q) = R - P by abel]
      rw [← dist_eq_norm, dist_comm]
      exact hPR
    have huvz : ‖u + z - v‖ = a := by
      dsimp [u, v, z]
      rw [show Q - P + (R - Q) - (S - P) = R - S by abel]
      rw [← dist_eq_norm]
      exact hRS
    have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    have huv_inner : inner ℝ u v = a ^ 2 / 2 := by
      have h := norm_sub_sq_real v u
      rw [hvu, hv, hu] at h
      rw [real_inner_comm] at h
      nlinarith
    have huz_inner : inner ℝ u z = a ^ 2 / 2 := by
      have h := norm_add_sq_real u z
      rw [huz, hu, hz] at h
      nlinarith [hsqrt3_sq]
    have h_add_v_inner : inner ℝ (u + z) v = 3 * a ^ 2 / 2 := by
      have h := norm_sub_sq_real (u + z) v
      rw [huvz, huz, hv] at h
      nlinarith [hsqrt3_sq]
    have hzv_inner : inner ℝ z v = a ^ 2 := by
      rw [inner_add_left, huv_inner] at h_add_v_inner
      nlinarith
    have hz_eq_v : z = v := by
      have h := norm_sub_sq_real z v
      rw [hz, hv, hzv_inner] at h
      have hnorm : ‖z - v‖ = 0 := by
        exact sq_eq_zero_iff.mp (by nlinarith)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    change v = z
    exact hz_eq_v.symm
  · exact hQS

def rotate_point (theta : ℝ) (P : Point) : Point :=
  WithLp.toLp 2 ![P 0 * Real.cos theta - P 1 * Real.sin theta, P 0 * Real.sin theta + P 1 * Real.cos theta]

lemma rotate_point_norm (theta : ℝ) (P : Point) : ‖rotate_point theta P‖ = ‖P‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [rotate_point, Fin.sum_univ_two]
  ring_nf
  nlinarith [Real.sin_sq_add_cos_sq theta]

def rotate_around (C : Point) (theta : ℝ) (P : Point) : Point :=
  C + rotate_point theta (P - C)

lemma rotate_around_isometry (C : Point) (theta : ℝ) :
  Isometry (rotate_around C theta) := by
  intro X Y
  rw [edist_dist, edist_dist]
  congr 1
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : rotate_around C theta X - rotate_around C theta Y = rotate_point theta (X - Y) := by
    ext i
    fin_cases i <;> simp [rotate_around, rotate_point] <;> ring
  rw [hdiff, rotate_point_norm]

lemma lemma_exists_red_point (c : Point → Color)
  (h_blue : ∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue)) :
  ∃ P, c P = Color.Red := by
  by_cases h0 : c (0 : Point) = Color.Red
  · exact ⟨0, h0⟩
  · let E : Point := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    refine ⟨E, ?_⟩
    cases hE : c E with
    | Red => rfl
    | Blue =>
        exfalso
        have h0blue : c (0 : Point) = Color.Blue := by
          cases h : c (0 : Point) <;> simp_all
        have hdist : dist (0 : Point) E = 1 := by
          simp [E, dist_eq_norm]
        exact h_blue (0 : Point) E hdist ⟨h0blue, hE⟩

/-
Rotating a point P around C by 60 degrees results in a point at the same distance from P as P is from C.
-/
lemma rotate_equilateral (C P : Point) (theta : ℝ)
  (h_theta : theta = Real.pi / 3 ∨ theta = -Real.pi / 3) :
  dist P (rotate_around C theta P) = dist P C := by
  have hcos : Real.cos theta = 1 / 2 := by
    rcases h_theta with rfl | rfl
    · exact Real.cos_pi_div_three
    · rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have hsin_sq : Real.sin theta ^ 2 = 3 / 4 := by
    rcases h_theta with rfl | rfl
    · rw [Real.sin_pi_div_three]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
  rw [dist_eq_norm, dist_eq_norm]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [rotate_around, rotate_point, Fin.sum_univ_two]
  ring_nf
  rw [hcos, hsin_sq]
  ring

/-
If ABC is an equilateral triangle with side length t, then C is obtained by rotating A around B by 60 degrees or -60 degrees.
-/
lemma equilateral_triangle_rotation (A B C : Point) (t : ℝ)
  (h_AB : dist A B = t)
  (h_BC : dist B C = t)
  (h_CA : dist C A = t) :
  rotate_around B (Real.pi / 3) A = C ∨ rotate_around B (-Real.pi / 3) A = C := by
  by_cases hABeq : A = B
  · subst B
    have ht : t = 0 := by simpa using h_AB.symm
    have hC : C = A := by
      apply dist_eq_zero.mp
      rw [h_CA, ht]
    subst C
    left
    simp [rotate_around, rotate_point]
  · let Rpos : Point := rotate_around B (Real.pi / 3) A
    let Rneg : Point := rotate_around B (-Real.pi / 3) A
    have hRpos_ne_Rneg : Rpos ≠ Rneg := by
      intro h
      have h0 := congrArg (fun P : Point => P 0) h
      have h1 := congrArg (fun P : Point => P 1) h
      simp [Rpos, Rneg, rotate_around, rotate_point, Real.cos_pi_div_three,
        Real.sin_pi_div_three, show -Real.pi / 3 = -(Real.pi / 3) by ring,
        Real.cos_neg, Real.sin_neg] at h0 h1
      have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
      have hd0 : A 0 - B 0 = 0 := by nlinarith [hsqrt3_pos]
      have hd1 : A 1 - B 1 = 0 := by nlinarith [hsqrt3_pos]
      apply hABeq
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hd0
      · exact sub_eq_zero.mp hd1
    have hRpos_A : dist Rpos A = t := by
      calc
        dist Rpos A = dist A Rpos := dist_comm _ _
        _ = dist A B := by
          exact rotate_equilateral B A (Real.pi / 3) (Or.inl rfl)
        _ = t := h_AB
    have hRneg_A : dist Rneg A = t := by
      calc
        dist Rneg A = dist A Rneg := dist_comm _ _
        _ = dist A B := by
          exact rotate_equilateral B A (-Real.pi / 3) (Or.inr rfl)
        _ = t := h_AB
    have hfix_pos : rotate_around B (Real.pi / 3) B = B := by
      simp [rotate_around, rotate_point]
    have hfix_neg : rotate_around B (-Real.pi / 3) B = B := by
      simp [rotate_around, rotate_point]
    have hRpos_B : dist Rpos B = t := by
      calc
        dist Rpos B =
            dist (rotate_around B (Real.pi / 3) A) (rotate_around B (Real.pi / 3) B) := by
          dsimp [Rpos]
          rw [hfix_pos]
        _ = dist A B := (rotate_around_isometry B (Real.pi / 3)).dist_eq A B
        _ = t := h_AB
    have hRneg_B : dist Rneg B = t := by
      calc
        dist Rneg B =
            dist (rotate_around B (-Real.pi / 3) A) (rotate_around B (-Real.pi / 3) B) := by
          dsimp [Rneg]
          rw [hfix_neg]
        _ = dist A B := (rotate_around_isometry B (-Real.pi / 3)).dist_eq A B
        _ = t := h_AB
    have hC_B : dist C B = t := by rw [dist_comm, h_BC]
    have hfin : Module.finrank ℝ Point = 2 := by
      rw [finrank_euclideanSpace_fin]
    have hC_choice :
        C = Rpos ∨ C = Rneg :=
      EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        (V := Point) (P := Point) hfin (c₁ := A) (c₂ := B)
        (p₁ := Rpos) (p₂ := Rneg) (p := C) (r₁ := t) (r₂ := t)
        hABeq hRpos_ne_Rneg hRpos_A hRneg_A h_CA hRpos_B hRneg_B hC_B
    rcases hC_choice with hC | hC
    · left
      exact hC.symm
    · right
      exact hC.symm

lemma lemma_rhombus_rotation (a : ℝ) (P Q R S : Point)
  (h_rhombus : regular_t_rhombus a P Q S R)
  (_h_a : a > 0) :
  ∃ theta : ℝ, (theta = Real.pi / 3 ∨ theta = -Real.pi / 3) ∧
    rotate_around P theta Q = S := by
  rcases h_rhombus with ⟨hPQ, hQS, hSP, _hQR, _hRS, _hSQ, _hPR⟩
  rcases equilateral_triangle_rotation Q P S a
      (by simpa [dist_comm] using hPQ)
      (by simpa [dist_comm] using hSP)
      (by simpa [dist_comm] using hQS) with hrot | hrot
  · exact ⟨Real.pi / 3, Or.inl rfl, hrot⟩
  · exact ⟨-Real.pi / 3, Or.inr rfl, hrot⟩

set_option maxHeartbeats 1000000 in
-- Generated geometric-coloring argument exceeds the default heartbeat limit.
lemma lemma_case1_X_blue (c : Point → Color) (a b : ℝ) (P Q R S X Y : Point)
  (h_rhombus : regular_t_rhombus a P Q S R)
  (h_parallelogram : X - P = Y - Q)
  (h_dist_PQ : dist P Q = a)
  (h_dist_PX : dist P X = b)
  (h_blue_X : c X = Color.Blue)
  (h_no_blue_b : ∀ A B, dist A B = b → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_red_rhombus : c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (h_a : a > 0)
  (h_case1_Y_blue : ∀ (P' Q' R' S' X' Y' : Point),
    regular_t_rhombus a P' Q' S' R' →
    X' - P' = Y' - Q' →
    dist P' Q' = a →
    dist X' Y' = a →
    c Y' = Color.Blue →
    (∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue)) →
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c R' = Color.Red ∧ c S' = Color.Red →
    ∃ P'' Q'' R'' S'', DistanceCongruent (fun i : Fin 4 => ![P', Q', Y', X'] i) (fun i => ![P'', Q'', R'', S''] i) ∧
      c P'' = Color.Red ∧ c Q'' = Color.Red ∧ c R'' = Color.Red ∧ c S'' = Color.Red)
  (h_no_blue_a : ∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue)) :
  ∃ P' Q' R' S', DistanceCongruent (fun i : Fin 4 => ![P, Q, Y, X] i) (fun i => ![P', Q', R', S'] i) ∧
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c R' = Color.Red ∧ c S' = Color.Red := by
      obtain ⟨theta, htheta⟩ : ∃ theta : ℝ, (theta = Real.pi / 3 ∨ theta = -Real.pi / 3) ∧ rotate_around P theta Q = S := by
        exact lemma_rhombus_rotation a P Q R S h_rhombus h_a
      generalize_proofs at *; (
      obtain ⟨htheta1, htheta2⟩ := htheta;
      set X' := rotate_around P theta X;
      set Y' := rotate_around P theta Y;
      have h_dist_XY' : dist X' Y' = a := by
        have h_dist_XY' : dist X' Y' = dist X Y := by
          convert dist_eq_norm ( X' - Y' ) using 1 ; ring_nf!;
          exact iff_of_true ( by simpa [ dist_eq_norm ] using ( rotate_around_isometry P theta |> Isometry.dist_eq ) X Y ) fun b => by simp +decide [ dist_eq_norm ] ;
        generalize_proofs at *; (
        have h_dist_XY : dist X Y = dist P Q := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          ext i
          have hi := congrArg (fun Z : Point => Z i) h_parallelogram
          simp at hi ⊢
          linarith
        generalize_proofs at *; (
        rw [h_dist_XY', h_dist_XY, h_dist_PQ]));
      have h_dist_X'X : dist X' X = b := by
        have h_dist_X'X : dist X' X = dist (X - P) (rotate_point theta (X - P)) := by
          simp +zetaDelta at *;
          unfold rotate_around; simp +decide [ dist_eq_norm, EuclideanSpace.norm_eq ] ; ring_nf;
        generalize_proofs at *; (
        rcases htheta1 with ( rfl | rfl ) <;> norm_num [ dist_eq_norm, EuclideanSpace.norm_eq ] at *;
        · rw [ h_dist_X'X, ← h_dist_PX ] ; ring_nf; norm_num [ Real.sin_pi_div_three, Real.cos_pi_div_three ] ; ring_nf;
          unfold rotate_point; norm_num [ mul_div ] ; ring_nf;
          norm_num ; ring_nf;
        · rw [ h_dist_X'X, h_dist_PX.symm ] ; norm_num [ neg_div, rotate_point ] ; ring_nf;
          norm_num ; ring_nf);
      have h_congruent : DistanceCongruent (fun i => ![P, Q, Y, X] i) (fun i => ![P, S, Y', X'] i) := by
        have h_congruent : ∀ i j : Fin 4, dist ( ![P, Q, Y, X] i ) ( ![P, Q, Y, X] j ) = dist ( ![P, S, Y', X'] i ) ( ![P, S, Y', X'] j ) := by
          have h_congruent : Isometry (rotate_around P theta) := by
            exact rotate_around_isometry P theta
          generalize_proofs at *; (
          intro i j; fin_cases i <;> fin_cases j <;> simp +decide [← htheta2] ;
          all_goals rw [ ← h_congruent.dist_eq ] ;
          all_goals unfold rotate_around; norm_num [ dist_eq_norm ] ;
          all_goals unfold rotate_point; norm_num [ EuclideanSpace.norm_eq ] ;
          · ring_nf;
          · unfold Y'; norm_num [ rotate_around ] ; ring_nf;
            unfold rotate_point; norm_num; ring_nf;
          · unfold X'; norm_num [ rotate_around ] ; ring_nf;
            unfold rotate_point; norm_num; ring_nf;
          · field_simp;
            unfold Y'; norm_num [ rotate_around, rotate_point ] ; ring_nf;
          · unfold X'; norm_num [ rotate_around ] ; ring_nf;
            unfold rotate_point; norm_num; ring_nf;)
        generalize_proofs at *; (
        simp +decide [ Fin.forall_fin_succ, DistanceCongruent ] at h_congruent ⊢;
        simp_all +decide);
      have h_red_X' : c X' = Color.Red := by
        cases h' : c X' <;> tauto;
      by_cases h_blue_Y' : c Y' = Color.Blue;
      · obtain ⟨ P'', Q'', R'', S'', h_congruent'', h_red'' ⟩ := h_case1_Y_blue P S R Q X' Y' ( by
          unfold regular_t_rhombus at *; simp_all +decide [ dist_eq_norm', EuclideanSpace.norm_eq ] ;
          grind +ring ) ( by
          rw [ ← htheta2 ];
          simp +zetaDelta at *;
          convert congr_arg ( fun v => rotate_point theta v ) h_parallelogram using 1 <;> norm_num [ rotate_point, rotate_around ] ; ring_nf;
          ext i; fin_cases i <;> norm_num <;> ring; ) ( by
          convert h_rhombus.2.2.1 using 1;
          exact dist_comm _ _ ) ( by
          exact h_dist_XY' ) h_blue_Y' h_no_blue_a ( by
          tauto ) ; use P'', Q'', R'', S'' ; (
        exact ⟨ (fun i j => (h_congruent i j).trans (h_congruent'' i j)), h_red'' ⟩);
      · use P, S, Y', X';
        cases h : c Y' <;> tauto)

lemma lemma_case1_X_blue_v2 (c : Point → Color) (a b : ℝ) (P Q R S X Y : Point)
  (h_rhombus : regular_t_rhombus a P Q S R)
  (h_parallelogram : X - P = Y - Q)
  (h_dist_PQ : dist P Q = a)
  (h_dist_PX : dist P X = b)
  (h_blue_X : c X = Color.Blue)
  (h_no_blue_b : ∀ A B, dist A B = b → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_red_rhombus : c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (h_a : a > 0)
  (h_case1_Y_blue : ∀ (P' Q' R' S' X' Y' : Point),
    regular_t_rhombus a P' Q' S' R' →
    X' - P' = Y' - Q' →
    dist P' Q' = a →
    dist X' Y' = a →
    c Y' = Color.Blue →
    (∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue)) →
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c R' = Color.Red ∧ c S' = Color.Red →
    ∃ P'' Q'' R'' S'', DistanceCongruent (fun i : Fin 4 => ![P', Q', Y', X'] i) (fun i => ![P'', Q'', R'', S''] i) ∧
      c P'' = Color.Red ∧ c Q'' = Color.Red ∧ c R'' = Color.Red ∧ c S'' = Color.Red)
  (h_no_blue_a : ∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue)) :
  ∃ P' Q' R' S', DistanceCongruent (fun i : Fin 4 => ![P, Q, Y, X] i) (fun i => ![P', Q', R', S'] i) ∧
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c R' = Color.Red ∧ c S' = Color.Red := by
      -- Apply `lemma_case1_X_blue` to the configuration `{P, Q, Y, X}` and the regular t-rhombus `{P, Q, S, R}`.
      apply lemma_case1_X_blue c a b P Q R S X Y h_rhombus h_parallelogram h_dist_PQ h_dist_PX h_blue_X h_no_blue_b h_red_rhombus h_a (by
      exact h_case1_Y_blue) h_no_blue_a

lemma lemma_case1_X_blue_v3 (c : Point → Color) (a b : ℝ) (P Q R S X Y : Point)
  (h_rhombus : regular_t_rhombus a P Q S R)
  (h_parallelogram : X - P = Y - Q)
  (h_dist_PQ : dist P Q = a)
  (h_dist_PX : dist P X = b)
  (h_blue_X : c X = Color.Blue)
  (h_no_blue_b : ∀ A B, dist A B = b → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_red_rhombus : c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (h_a : a > 0)
  (h_no_blue_a : ∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue)) :
  ∃ P' Q' R' S', DistanceCongruent (fun i : Fin 4 => ![P, Q, Y, X] i) (fun i => ![P', Q', R', S'] i) ∧
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c R' = Color.Red ∧ c S' = Color.Red := by
      have := @lemma_case1_X_blue_v2 c a b P Q R S X Y h_rhombus h_parallelogram h_dist_PQ h_dist_PX h_blue_X h_no_blue_b h_red_rhombus h_a ?_ h_no_blue_a;
      · exact this;
      · intros P' Q' R' S' X' Y' h_rhombus' h_parallelogram' h_dist_PQ' h_dist_XY' h_blue_Y' h_no_blue_a' h_red_rhombus';
        apply_rules [ lemma_case1_Y_blue ]

lemma lemma_case1_geometric_step (c : Point → Color) (a b : ℝ) (P Q X Y : Point)
  (h_parallelogram : X - P = Y - Q)
  (h_dist_PQ : dist P Q = a)
  (h_dist_PX : dist P X = b)
  (h_no_blue_a : ∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_blue_b : ∀ A B, dist A B = b → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_rhombus : ∃ P_r Q_r R_r S_r, regular_t_rhombus a P_r Q_r S_r R_r ∧ c P_r = Color.Red ∧ c Q_r = Color.Red ∧ c R_r = Color.Red ∧ c S_r = Color.Red)
  (h_a : a > 0) :
  ∃ P' Q' Y' X', DistanceCongruent (fun i : Fin 4 => ![P, Q, Y, X] i) (fun i => ![P', Q', Y', X'] i) ∧
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c Y' = Color.Red ∧ c X' = Color.Red := by
  rcases h_rhombus with ⟨Pr, Qr, Rr, Sr, hred_rhombus_geom, hPr, hQr, hRr, hSr⟩
  rcases hred_rhombus_geom with ⟨hPrQr, hQrSr, hSrPr, hQrRr, hRrSr, hSrQr, hPrRr⟩
  have hpair : dist P Q = dist Pr Qr := by
    rw [h_dist_PQ, hPrQr]
  obtain ⟨f, hfP, hfQ⟩ := exists_isometry_mapping_pair P Q Pr Qr hpair
  let X0 : Point := f X
  let Y0 : Point := f Y
  let source : Fin 4 → Point := fun i => ![P, Q, Y, X] i
  let image : Fin 4 → Point := fun i => ![Pr, Qr, Y0, X0] i
  have hsource_image : DistanceCongruent source image := by
    unfold DistanceCongruent
    intro i j
    have hi : image i = f (source i) := by
      fin_cases i <;> simp [source, image, X0, Y0, hfP, hfQ]
    have hj : image j = f (source j) := by
      fin_cases j <;> simp [source, image, X0, Y0, hfP, hfQ]
    rw [hi, hj, f.dist_map]
  have hpar_image : X0 - Pr = Y0 - Qr := by
    have hx : f.linearIsometryEquiv (X - P) = f X - f P := by
      simpa using AffineIsometryEquiv.map_vsub f X P
    have hy : f.linearIsometryEquiv (Y - Q) = f Y - f Q := by
      simpa using AffineIsometryEquiv.map_vsub f Y Q
    calc
      X0 - Pr = f X - f P := by simp [X0, hfP]
      _ = f.linearIsometryEquiv (X - P) := hx.symm
      _ = f.linearIsometryEquiv (Y - Q) := by rw [h_parallelogram]
      _ = f Y - f Q := hy
      _ = Y0 - Qr := by simp [Y0, hfQ]
  have hdist_image_pair : dist Pr Qr = a := hPrQr
  have hdist_source_XY : dist X Y = a := by
    have hdist_eq : dist X Y = dist P Q := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext i
      have hi := congrArg (fun Z : Point => Z i) h_parallelogram
      simp at hi ⊢
      linarith
    exact hdist_eq.trans h_dist_PQ
  have hdist_image_XY : dist X0 Y0 = a := by
    calc
      dist X0 Y0 = dist X Y := by simp [X0, Y0, f.dist_map]
      _ = a := hdist_source_XY
  have hdist_image_PX : dist Pr X0 = b := by
    calc
      dist Pr X0 = dist (f P) (f X) := by simp [X0, hfP]
      _ = dist P X := f.dist_map P X
      _ = b := h_dist_PX
  have hred_image : c Pr = Color.Red ∧ c Qr = Color.Red ∧ c Rr = Color.Red ∧ c Sr = Color.Red :=
    ⟨hPr, hQr, hRr, hSr⟩
  have lift
      (h :
        ∃ A B C D, DistanceCongruent image (fun i : Fin 4 => ![A, B, C, D] i) ∧
          c A = Color.Red ∧ c B = Color.Red ∧ c C = Color.Red ∧ c D = Color.Red) :
      ∃ A B C D, DistanceCongruent source (fun i : Fin 4 => ![A, B, C, D] i) ∧
        c A = Color.Red ∧ c B = Color.Red ∧ c C = Color.Red ∧ c D = Color.Red := by
    rcases h with ⟨A, B, C, D, hcong, hcolors⟩
    refine ⟨A, B, C, D, ?_, hcolors⟩
    intro i j
    exact (hsource_image i j).trans (hcong i j)
  by_cases hY0_blue : c Y0 = Color.Blue
  · exact lift (lemma_case1_Y_blue c a Pr Qr Rr Sr X0 Y0
      (by exact ⟨hPrQr, hQrSr, hSrPr, hQrRr, hRrSr, hSrQr, hPrRr⟩)
      hpar_image hdist_image_pair hdist_image_XY hY0_blue h_no_blue_a hred_image h_a)
  · have hY0_red : c Y0 = Color.Red := by
      cases hY0 : c Y0 with
      | Red => rfl
      | Blue => exact False.elim (hY0_blue hY0)
    by_cases hX0_blue : c X0 = Color.Blue
    · exact lift (lemma_case1_X_blue_v3 c a b Pr Qr Rr Sr X0 Y0
        (by exact ⟨hPrQr, hQrSr, hSrPr, hQrRr, hRrSr, hSrQr, hPrRr⟩)
        hpar_image hdist_image_pair hdist_image_PX hX0_blue h_no_blue_b hred_image h_a h_no_blue_a)
    · have hX0_red : c X0 = Color.Red := by
        cases hX0 : c X0 with
        | Red => rfl
        | Blue => exact False.elim (hX0_blue hX0)
      refine ⟨Pr, Qr, Y0, X0, hsource_image, hPr, hQr, hY0_red, hX0_red⟩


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

lemma lemma_case1 (c : Point → Color) (cfg : Fin 4 → Point)
  (h_case1 : Case1 c cfg) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  rcases h_case1 with ⟨i, j, k, l, h_perm, h_bisect, h_no_blue_a_raw, h_no_blue_b_raw⟩
  let a : ℝ := dist (cfg i) (cfg k)
  let b : ℝ := dist (cfg i) (cfg l)
  have hall_red_of_no_blue_zero (h : ¬ has_blue_dist c 0) : ∀ P : Point, c P = Color.Red := by
    intro P
    cases hP : c P with
    | Red => rfl
    | Blue =>
        exfalso
        exact h ⟨P, P, hP, hP, by simp⟩
  by_cases ha0 : a = 0
  · have hall_red : ∀ P : Point, c P = Color.Red :=
      hall_red_of_no_blue_zero (by simpa [a, ha0] using h_no_blue_a_raw)
    refine ⟨cfg, ?_, ?_⟩
    · intro m n
      rfl
    · intro m
      exact hall_red (cfg m)
  by_cases hb0 : b = 0
  · have hall_red : ∀ P : Point, c P = Color.Red :=
      hall_red_of_no_blue_zero (by simpa [b, hb0] using h_no_blue_b_raw)
    refine ⟨cfg, ?_, ?_⟩
    · intro m n
      rfl
    · intro m
      exact hall_red (cfg m)
  · have ha_pos : a > 0 := lt_of_le_of_ne dist_nonneg (Ne.symm ha0)
    have h_no_blue_a : ∀ A B : Point, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue) := by
      intro A B hdist hblue
      exact h_no_blue_a_raw ⟨A, B, hblue.1, hblue.2, by simpa [a] using hdist⟩
    have h_no_blue_b : ∀ A B : Point, dist A B = b → ¬ (c A = Color.Blue ∧ c B = Color.Blue) := by
      intro A B hdist hblue
      exact h_no_blue_b_raw ⟨A, B, hblue.1, hblue.2, by simpa [b] using hdist⟩
    obtain ⟨Pr, Qr, Rr, Sr, hreg, hPr, hQr, hRr, hSr⟩ := lemma3 c a h_no_blue_a ha_pos
    have h_red_rhombus :
        ∃ P_r Q_r R_r S_r,
          regular_t_rhombus a P_r Q_r S_r R_r ∧
          c P_r = Color.Red ∧ c Q_r = Color.Red ∧ c R_r = Color.Red ∧ c S_r = Color.Red := by
      exact ⟨Pr, Qr, Sr, Rr, hreg, hPr, hQr, hSr, hRr⟩
    have h_parallelogram : cfg l - cfg i = cfg j - cfg k := by
      ext n
      have hn := congrArg (fun P : Point => P n) h_bisect
      simp [midpoint_eq_smul_add] at hn
      simp
      linarith
    obtain ⟨P', Q', Y', X', hcongr, hP', hQ', hY', hX'⟩ :=
      lemma_case1_geometric_step c a b (cfg i) (cfg k) (cfg l) (cfg j)
        h_parallelogram (by rfl) (by rfl) h_no_blue_a h_no_blue_b h_red_rhombus ha_pos
    have h_perm' : {i, k, j, l} = ({0, 1, 2, 3} : Finset (Fin 4)) := by
      rw [← h_perm]
      ext x
      simp [or_left_comm]
    let pos : Fin 4 → Fin 4 := fun m => if m = i then 0 else if m = k then 1 else if m = j then 2 else 3
    let red : Fin 4 → Point := fun m => ![P', Q', Y', X'] (pos m)
    have hcover (m : Fin 4) : m = i ∨ m = k ∨ m = j ∨ m = l := by
      have hm : m ∈ ({0, 1, 2, 3} : Finset (Fin 4)) := by
        fin_cases m <;> simp
      rw [← h_perm'] at hm
      simp at hm
      exact hm
    have hbase (m : Fin 4) : cfg m = ![cfg i, cfg k, cfg j, cfg l] (pos m) := by
      dsimp [pos]
      by_cases hmi : m = i
      · simp [hmi]
      · by_cases hmk : m = k
        · have hki : ¬ k = i := by
            intro h
            exact hmi (hmk.trans h)
          simp [hmk, hki]
        · by_cases hmj : m = j
          · have hji : ¬ j = i := by
              intro h
              exact hmi (hmj.trans h)
            have hjk : ¬ j = k := by
              intro h
              exact hmk (hmj.trans h)
            simp [hmj, hji, hjk]
          · have hml : m = l := by
              rcases hcover m with h | h | h | h
              · exact False.elim (hmi h)
              · exact False.elim (hmk h)
              · exact False.elim (hmj h)
              · exact h
            have hli : ¬ l = i := by
              intro h
              exact hmi (hml.trans h)
            have hlk : ¬ l = k := by
              intro h
              exact hmk (hml.trans h)
            have hlj : ¬ l = j := by
              intro h
              exact hmj (hml.trans h)
            simp [hml, hli, hlk, hlj]
    refine ⟨red, ?_, ?_⟩
    · intro m n
      rw [hbase m, hbase n, hcongr (pos m) (pos n)]
    · intro m
      dsimp [red, pos]
      by_cases hmi : m = i
      · simpa [hmi] using hP'
      · by_cases hmk : m = k
        · have hki : ¬ k = i := by
            intro h
            exact hmi (hmk.trans h)
          simpa [hmk, hki] using hQ'
        · by_cases hmj : m = j
          · have hji : ¬ j = i := by
              intro h
              exact hmi (hmj.trans h)
            have hjk : ¬ j = k := by
              intro h
              exact hmk (hmj.trans h)
            simpa [hmj, hji, hjk] using hY'
          · have hml : m = l := by
              rcases hcover m with h | h | h | h
              · exact False.elim (hmi h)
              · exact False.elim (hmk h)
              · exact False.elim (hmj h)
              · exact h
            have hli : ¬ l = i := by
              intro h
              exact hmi (hml.trans h)
            have hlk : ¬ l = k := by
              intro h
              exact hmk (hml.trans h)
            have hlj : ¬ l = j := by
              intro h
              exact hmj (hml.trans h)
            simpa [hml, hli, hlk, hlj] using hX'

/-
For a regular rhombus PQRS, rotating P around Q by 60 degrees (or -60 degrees) yields R, and similarly for R to S.
-/
lemma rhombus_vertex_rotation (a : ℝ) (P Q R S : Point) (h_rhombus : regular_t_rhombus a P Q R S) :
  (rotate_around Q (Real.pi / 3) P = R ∨ rotate_around Q (-Real.pi / 3) P = R) ∧
  (rotate_around Q (Real.pi / 3) R = S ∨ rotate_around Q (-Real.pi / 3) R = S) := by
  rcases h_rhombus with ⟨hPQ, hQR, hRP, hQS, hSR, _hRQ, _hPS⟩
  constructor
  · exact equilateral_triangle_rotation P Q R a hPQ hQR hRP
  · exact equilateral_triangle_rotation R Q S a (by simpa [dist_comm] using hQR) hQS (by simpa [dist_comm] using hSR)

/-
For a regular rhombus PQRS, there exists an angle theta (+/ - 60 degrees) such that rotating P around Q by theta gives R, and rotating Q around R by -theta gives S.
-/
lemma rhombus_rotation_angles (a : ℝ) (P Q R S : Point)
  (h_rhombus : regular_t_rhombus a P Q R S) :
  ∃ theta, (theta = Real.pi / 3 ∨ theta = -Real.pi / 3) ∧
  rotate_around Q theta P = R ∧
  rotate_around R (-theta) Q = S := by
  rcases h_rhombus with ⟨hPQ, hQR, hRP, hQS, hSR, hRQ, hPS⟩
  by_cases ha0 : a = 0
  · have hPQeq : P = Q := by
      apply dist_eq_zero.mp
      rw [hPQ, ha0]
    have hQReq : Q = R := by
      apply dist_eq_zero.mp
      rw [hQR, ha0]
    have hQSeq : Q = S := by
      apply dist_eq_zero.mp
      rw [hQS, ha0]
    subst Q
    subst R
    subst S
    refine ⟨Real.pi / 3, Or.inl rfl, ?_, ?_⟩ <;> simp [rotate_around, rotate_point]
  · have same_pos : ∀ {P Q R S : Point},
        rotate_around Q (Real.pi / 3) P = R →
        rotate_around R (Real.pi / 3) Q = S → S = P := by
      intro P Q R S hR hS
      subst R
      subst S
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      ext i
      fin_cases i
      · simp [rotate_around, rotate_point, Real.cos_pi_div_three, Real.sin_pi_div_three]
        ring_nf
        rw [hsqrt3_sq]
        ring
      · simp [rotate_around, rotate_point, Real.cos_pi_div_three, Real.sin_pi_div_three]
        ring_nf
        rw [hsqrt3_sq]
        ring
    have same_neg : ∀ {P Q R S : Point},
        rotate_around Q (-Real.pi / 3) P = R →
        rotate_around R (-Real.pi / 3) Q = S → S = P := by
      intro P Q R S hR hS
      subst R
      subst S
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      ext i
      fin_cases i
      · simp [rotate_around, rotate_point, Real.cos_pi_div_three, Real.sin_pi_div_three,
          show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg]
        ring_nf
        rw [hsqrt3_sq]
        ring
      · simp [rotate_around, rotate_point, Real.cos_pi_div_three, Real.sin_pi_div_three,
          show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg]
        ring_nf
        rw [hsqrt3_sq]
        ring
    have hRS : dist R S = a := by rw [dist_comm]; exact hSR
    have hSQ : dist S Q = a := by rw [dist_comm]; exact hQS
    have hPQR := equilateral_triangle_rotation P Q R a hPQ hQR hRP
    have hQRS := equilateral_triangle_rotation Q R S a hQR hRS hSQ
    rcases hPQR with hPQR_pos | hPQR_neg
    · rcases hQRS with hQRS_pos | hQRS_neg
      · have hSP := same_pos hPQR_pos hQRS_pos
        have hzero : a * Real.sqrt 3 = 0 := by
          have h := hPS
          rw [hSP, dist_self] at h
          exact h.symm
        have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
        exact False.elim (ha0 ((mul_eq_zero.mp hzero).resolve_right hsqrt3_ne))
      · refine ⟨Real.pi / 3, Or.inl rfl, hPQR_pos, ?_⟩
        rw [show -(Real.pi / 3) = -Real.pi / 3 by ring]
        exact hQRS_neg
    · rcases hQRS with hQRS_pos | hQRS_neg
      · refine ⟨-Real.pi / 3, Or.inr rfl, hPQR_neg, ?_⟩
        rw [show -(-Real.pi / 3) = Real.pi / 3 by ring]
        exact hQRS_pos
      · have hSP := same_neg hPQR_neg hQRS_neg
        have hzero : a * Real.sqrt 3 = 0 := by
          have h := hPS
          rw [hSP, dist_self] at h
          exact h.symm
        have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
        exact False.elim (ha0 ((mul_eq_zero.mp hzero).resolve_right hsqrt3_ne))

/-
Existence of compatible rotations for the rhombus.
-/
lemma lemma_rhombus_rotation_existence (a : ℝ) (P Q R S : Point)
  (h_rhombus : regular_t_rhombus a P Q S R) :
  ∃ theta : ℝ, (theta = Real.pi / 3 ∨ theta = -Real.pi / 3) ∧
    rotate_around Q theta P = S ∧
    rotate_around S (-theta) Q = R := by
  exact rhombus_rotation_angles a P Q S R h_rhombus

/-
The composition of a rotation by theta around C1 and a rotation by -theta around C2 is a translation by the vector R2(C1) - C1.
-/
lemma lemma_rotation_composition_formula (C1 C2 : Point) (theta : ℝ) :
  ∀ X, rotate_around C2 (-theta) (rotate_around C1 theta X) = X + (rotate_around C2 (-theta) C1 - C1) := by
  intro X
  have hcos : Real.cos theta ^ 2 = 1 - Real.sin theta ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  ext i
  fin_cases i <;> simp [rotate_around, rotate_point, Real.cos_neg, Real.sin_neg] <;>
    ring_nf <;> rw [hcos] <;> ring

/-
Inverse property of rotation.
-/
lemma rotate_around_inverse (C : Point) (theta : ℝ) (P : Point) :
  rotate_around C (-theta) (rotate_around C theta P) = P := by
  have hcos : Real.cos theta ^ 2 = 1 - Real.sin theta ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  ext i
  fin_cases i <;> simp [rotate_around, rotate_point, Real.cos_neg, Real.sin_neg] <;>
    ring_nf <;> rw [hcos] <;> ring

/-
Definition of rotation as an IsometryEquiv.
-/
def rotate_around_iso_equiv (C : Point) (theta : ℝ) : Point ≃ᵢ Point where
  toFun := rotate_around C theta
  invFun := rotate_around C (-theta)
  left_inv := rotate_around_inverse C theta
  right_inv := fun P => by
    have := rotate_around_inverse C (-theta) P
    rwa [neg_neg] at this
  isometry_toFun := rotate_around_isometry C theta

/-
Given the correct angle, the composition of rotations is the desired translation.
-/
lemma lemma_case2_geometry_explicit_theta (a : ℝ) (P Q R S : Point)
  (_h_rhombus : regular_t_rhombus a P Q S R)
  (theta : ℝ)
  (htheta_P : rotate_around Q theta P = S)
  (htheta_Q : rotate_around S (-theta) Q = R) :
  let rot1 := (rotate_around_iso_equiv Q theta).toRealAffineIsometryEquiv
  let rot2 := (rotate_around_iso_equiv S (-theta)).toRealAffineIsometryEquiv
  ∀ X, rot2 (rot1 X) = X + (S - P) := by
  have hPcomp : S = P + (R - Q) := by
    have h := lemma_rotation_composition_formula Q S theta P
    have hfixed : rotate_around S (-theta) S = S := by
      simp [rotate_around, rotate_point]
    rw [htheta_P, htheta_Q, hfixed] at h
    exact h
  have hvec : R - Q = S - P := by
    ext i
    have hi := congrArg (fun X : Point => X i) hPcomp
    simp at hi ⊢
    linarith
  dsimp
  intro X
  change rotate_around S (-theta) (rotate_around Q theta X) = X + (S - P)
  have h := lemma_rotation_composition_formula Q S theta X
  simpa [htheta_Q, hvec] using h

/-
Stronger version of the geometry lemma that explicitly guarantees the distance properties of the rotations.
-/
lemma lemma_case2_geometry_strong (a : ℝ) (P Q R S : Point)
  (h_rhombus : regular_t_rhombus a P Q S R) :
  ∃ (rot1 rot2 : Point ≃ᵃⁱ[ℝ] Point),
    rot1 Q = Q ∧ rot1 P = S ∧
    rot2 S = S ∧ rot2 Q = R ∧
    (∀ X, rot2 (rot1 X) = X + (S - P)) ∧
    (∀ X, dist X (rot1 X) = dist X Q) ∧
    (∀ X, dist X (rot2 X) = dist X S) := by
  obtain ⟨theta, htheta, htheta_P, htheta_Q⟩ := lemma_rhombus_rotation_existence a P Q R S h_rhombus
  let rot1 := (rotate_around_iso_equiv Q theta).toRealAffineIsometryEquiv
  let rot2 := (rotate_around_iso_equiv S (-theta)).toRealAffineIsometryEquiv
  refine ⟨rot1, rot2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change rotate_around Q theta Q = Q
    simp [rotate_around, rotate_point]
  · change rotate_around Q theta P = S
    exact htheta_P
  · change rotate_around S (-theta) S = S
    simp [rotate_around, rotate_point]
  · change rotate_around S (-theta) Q = R
    exact htheta_Q
  · exact lemma_case2_geometry_explicit_theta a P Q R S h_rhombus theta htheta_P htheta_Q
  · intro X
    change dist X (rotate_around Q theta X) = dist X Q
    exact rotate_equilateral Q X theta htheta
  · intro X
    change dist X (rotate_around S (-theta) X) = dist X S
    have hneg : -theta = Real.pi / 3 ∨ -theta = -Real.pi / 3 := by
      rcases htheta with rfl | rfl
      · right
        ring
      · left
        ring
    exact rotate_equilateral S X (-theta) hneg

/-
Given the points and distances matching the configuration, one of the three pairs must be Red, otherwise we get a contradiction with Case 2.
-/
lemma lemma_case2_pair_selection (c : Point → Color) (cfg : Fin 4 → Point)
  (h_case2 : Case2 c cfg)
  (Y X Y' X' Y_star X_star : Point)
  (h_dist_Y_Y' : dist Y Y' = dist (cfg 2) (cfg 1))
  (h_dist_X_X' : dist X X' = dist (cfg 3) (cfg 1))
  (h_dist_Y'_Y_star : dist Y' Y_star = dist (cfg 2) (cfg 0))
  (h_dist_X'_X_star : dist X' X_star = dist (cfg 3) (cfg 0))
  (h_dist_Y_Y_star : dist Y Y_star = dist (cfg 0) (cfg 1))
  (h_dist_X_X_star : dist X X_star = dist (cfg 0) (cfg 1)) :
  (c Y = Color.Red ∧ c X = Color.Red) ∨
  (c Y' = Color.Red ∧ c X' = Color.Red) ∨
  (c Y_star = Color.Red ∧ c X_star = Color.Red) := by
  have hYY' : ¬ (c Y = Color.Blue ∧ c Y' = Color.Blue) := by
    intro h
    exact h_case2 2 1 (by decide) ⟨Y, Y', h.1, h.2, h_dist_Y_Y'⟩
  have hXX' : ¬ (c X = Color.Blue ∧ c X' = Color.Blue) := by
    intro h
    exact h_case2 3 1 (by decide) ⟨X, X', h.1, h.2, h_dist_X_X'⟩
  have hY'Ystar : ¬ (c Y' = Color.Blue ∧ c Y_star = Color.Blue) := by
    intro h
    exact h_case2 2 0 (by decide) ⟨Y', Y_star, h.1, h.2, h_dist_Y'_Y_star⟩
  have hX'Xstar : ¬ (c X' = Color.Blue ∧ c X_star = Color.Blue) := by
    intro h
    exact h_case2 3 0 (by decide) ⟨X', X_star, h.1, h.2, h_dist_X'_X_star⟩
  have hYYstar : ¬ (c Y = Color.Blue ∧ c Y_star = Color.Blue) := by
    intro h
    exact h_case2 0 1 (by decide) ⟨Y, Y_star, h.1, h.2, h_dist_Y_Y_star⟩
  have hXXstar : ¬ (c X = Color.Blue ∧ c X_star = Color.Blue) := by
    intro h
    exact h_case2 0 1 (by decide) ⟨X, X_star, h.1, h.2, h_dist_X_X_star⟩
  cases hY : c Y <;> cases hX : c X <;>
    cases hY' : c Y' <;> cases hX' : c X' <;>
    cases hYstar : c Y_star <;> cases hXstar : c X_star <;> simp_all

/-
Helper lemma: if one of the candidate pairs is red, we can construct a fully red configuration.
-/
lemma lemma_case2_red_copy_from_selection (c : Point → Color) (cfg : Fin 4 → Point)
  (P Q R S : Point)
  (h_red_rhombus : c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (f : Point ≃ᵃⁱ[ℝ] Point)
  (hf0 : f (cfg 0) = P)
  (hf1 : f (cfg 1) = Q)
  (rot1 rot2 : Point ≃ᵃⁱ[ℝ] Point)
  (h_rot : rot1 Q = Q ∧ rot1 P = R ∧
           rot2 R = R ∧ rot2 Q = S)
  (Y X : Point) (hY : Y = f (cfg 2)) (hX : X = f (cfg 3))
  (Y' X' : Point) (hY' : Y' = rot1 Y) (hX' : X' = rot1 X)
  (Y_star X_star : Point) (hY_star : Y_star = rot2 Y') (hX_star : X_star = rot2 X')
  (h_red_pair : (c Y = Color.Red ∧ c X = Color.Red) ∨
                (c Y' = Color.Red ∧ c X' = Color.Red) ∨
                (c Y_star = Color.Red ∧ c X_star = Color.Red)) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  rcases h_red_pair with hYX | hYXp | hYstarXstar
  · refine ⟨fun i => f (cfg i), ?_, ?_⟩
    · intro i j
      exact (f.isometry.dist_eq (cfg i) (cfg j)).symm
    · intro i
      fin_cases i
      · simpa [hf0] using h_red_rhombus.1
      · simpa [hf1] using h_red_rhombus.2.1
      · simpa [hY] using hYX.1
      · simpa [hX] using hYX.2
  · refine ⟨fun i => rot1 (f (cfg i)), ?_, ?_⟩
    · intro i j
      exact ((rot1.isometry.dist_eq (f (cfg i)) (f (cfg j))).trans
        (f.isometry.dist_eq (cfg i) (cfg j))).symm
    · intro i
      fin_cases i
      · simpa [hf0, h_rot.2.1] using h_red_rhombus.2.2.1
      · simpa [hf1, h_rot.1] using h_red_rhombus.2.1
      · simpa [hY, hY'] using hYXp.1
      · simpa [hX, hX'] using hYXp.2
  · refine ⟨fun i => rot2 (rot1 (f (cfg i))), ?_, ?_⟩
    · intro i j
      exact ((rot2.isometry.dist_eq (rot1 (f (cfg i))) (rot1 (f (cfg j)))).trans
        ((rot1.isometry.dist_eq (f (cfg i)) (f (cfg j))).trans
          (f.isometry.dist_eq (cfg i) (cfg j)))).symm
    · intro i
      fin_cases i
      · simpa [hf0, h_rot.2.1, h_rot.2.2.1] using h_red_rhombus.2.2.1
      · simpa [hf1, h_rot.1, h_rot.2.2.2] using h_red_rhombus.2.2.2
      · simpa [hY, hY', hY_star] using hYstarXstar.1
      · simpa [hX, hX', hX_star] using hYstarXstar.2

/-
Proof of Case 2, handling the degenerate case and using helper lemmas for the main case.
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

lemma lemma_case2_proven (c : Point → Color) (cfg : Fin 4 → Point)
  (_h_blue : ∀ P Q, dist P Q = 1 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_case2 : Case2 c cfg) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  let a : ℝ := dist (cfg 0) (cfg 1)
  by_cases ha0 : a = 0
  · have h_no_blue_zero : ¬ has_blue_dist c 0 := by
      simpa [Case2, a, ha0] using h_case2 0 1 (by decide)
    have hall_red : ∀ P : Point, c P = Color.Red := by
      intro P
      cases hP : c P with
      | Red => rfl
      | Blue =>
          exfalso
          exact h_no_blue_zero ⟨P, P, hP, hP, by simp⟩
    refine ⟨cfg, ?_, ?_⟩
    · intro i j
      rfl
    · intro i
      exact hall_red (cfg i)
  · have ha_pos : a > 0 := lt_of_le_of_ne dist_nonneg (Ne.symm ha0)
    have h_no_blue_a : ∀ X Y : Point, dist X Y = a → ¬ (c X = Color.Blue ∧ c Y = Color.Blue) := by
      intro X Y hXY hXYblue
      exact (h_case2 0 1 (by decide)) ⟨X, Y, hXYblue.1, hXYblue.2, by simpa [a] using hXY⟩
    obtain ⟨P, Q, R, S, h_rhombus, hP_red, hQ_red, hR_red, hS_red⟩ :=
      lemma3 c a h_no_blue_a ha_pos
    obtain ⟨f, hf0, hf1⟩ := exists_isometry_mapping_pair (cfg 0) (cfg 1) P Q
      (by simpa [a] using h_rhombus.1.symm)
    obtain ⟨rot1, rot2, hrot1Q, hrot1P, hrot2R, hrot2Q, hcomp, hdist_rot1, hdist_rot2⟩ :=
      lemma_case2_geometry_strong a P Q S R h_rhombus
    let Y : Point := f (cfg 2)
    let X : Point := f (cfg 3)
    let Y' : Point := rot1 Y
    let X' : Point := rot1 X
    let Y_star : Point := rot2 Y'
    let X_star : Point := rot2 X'
    have hf_dist (U V : Point) : dist (f U) (f V) = dist U V :=
      f.isometry.dist_eq U V
    have hdist_Y_Y' : dist Y Y' = dist (cfg 2) (cfg 1) := by
      calc
        dist Y Y' = dist Y Q := by simpa [Y'] using hdist_rot1 Y
        _ = dist (f (cfg 2)) (f (cfg 1)) := by simp [Y, hf1]
        _ = dist (cfg 2) (cfg 1) := hf_dist (cfg 2) (cfg 1)
    have hdist_X_X' : dist X X' = dist (cfg 3) (cfg 1) := by
      calc
        dist X X' = dist X Q := by simpa [X'] using hdist_rot1 X
        _ = dist (f (cfg 3)) (f (cfg 1)) := by simp [X, hf1]
        _ = dist (cfg 3) (cfg 1) := hf_dist (cfg 3) (cfg 1)
    have hdist_Y'_Ystar : dist Y' Y_star = dist (cfg 2) (cfg 0) := by
      calc
        dist Y' Y_star = dist Y' R := by simpa [Y_star] using hdist_rot2 Y'
        _ = dist (rot1 Y) (rot1 P) := by simp [Y', hrot1P]
        _ = dist Y P := rot1.isometry.dist_eq Y P
        _ = dist (f (cfg 2)) (f (cfg 0)) := by simp [Y, hf0]
        _ = dist (cfg 2) (cfg 0) := hf_dist (cfg 2) (cfg 0)
    have hdist_X'_Xstar : dist X' X_star = dist (cfg 3) (cfg 0) := by
      calc
        dist X' X_star = dist X' R := by simpa [X_star] using hdist_rot2 X'
        _ = dist (rot1 X) (rot1 P) := by simp [X', hrot1P]
        _ = dist X P := rot1.isometry.dist_eq X P
        _ = dist (f (cfg 3)) (f (cfg 0)) := by simp [X, hf0]
        _ = dist (cfg 3) (cfg 0) := hf_dist (cfg 3) (cfg 0)
    have htrans_Y : Y_star = Y + (R - P) := by
      simpa [Y_star, Y'] using hcomp Y
    have htrans_X : X_star = X + (R - P) := by
      simpa [X_star, X'] using hcomp X
    have hPR : dist P R = a := by
      simpa [dist_comm] using h_rhombus.2.2.1
    have hdist_translate (Z : Point) : dist Z (Z + (R - P)) = a := by
      rw [dist_eq_norm]
      have hdiff : Z - (Z + (R - P)) = -(R - P) := by
        ext n
        simp
      rw [hdiff, norm_neg, ← dist_eq_norm]
      simpa [dist_comm] using hPR
    have hdist_Y_Ystar : dist Y Y_star = dist (cfg 0) (cfg 1) := by
      simpa [a, htrans_Y] using hdist_translate Y
    have hdist_X_Xstar : dist X X_star = dist (cfg 0) (cfg 1) := by
      simpa [a, htrans_X] using hdist_translate X
    have hselection := lemma_case2_pair_selection c cfg h_case2 Y X Y' X' Y_star X_star
      hdist_Y_Y' hdist_X_X' hdist_Y'_Ystar hdist_X'_Xstar hdist_Y_Ystar hdist_X_Xstar
    exact lemma_case2_red_copy_from_selection c cfg P Q R S
      ⟨hP_red, hQ_red, hR_red, hS_red⟩ f hf0 hf1 rot1 rot2
      ⟨hrot1Q, hrot1P, hrot2R, hrot2Q⟩
      Y X rfl rfl Y' X' rfl rfl Y_star X_star rfl rfl hselection

/-
Definition of reflection of a point P across a point F.
-/
def reflection (F P : Point) : Point := 2 • F - P

/-
Definition of the sequence of points $P_k, Q_k, R_k, S_k$ obtained by translating the initial configuration by multiples of $v = 2(F - M)$.
-/
def sequence_points (P0 Q0 R0 S0 : Point) (k : ℤ) : Point × Point × Point × Point :=
  let F := midpoint ℝ P0 Q0
  let M := midpoint ℝ R0 S0
  let v := 2 • (F - M)
  (P0 + k • v, Q0 + k • v, R0 + k • v, S0 + k • v)

/-
If circles around P and Q are red, and no red configuration exists, then circles around R and S form a complementary pair.
-/
lemma lemma_red_pair_implies_complementary (c : Point → Color) (r : ℝ)
  (P Q R S : Point)
  (h_red_P : is_red_circle c P r)
  (h_red_Q : is_red_circle c Q r)
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P, Q, R, S] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red) :
  complementary_pair c R S r := by
  constructor
  · intro X hXR hXred
    cases hSX : c (X + (S - R)) with
    | Blue => rfl
    | Red =>
        exfalso
        let v : Point := X - R
        have hpdist : dist (P + v) P = r := by
          have : dist (P + v) P = dist X R := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1
            ext i
            simp [v]
          simpa [this] using hXR
        have hqdist : dist (Q + v) Q = r := by
          have : dist (Q + v) Q = dist X R := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1
            ext i
            simp [v]
          simpa [this] using hXR
        have hRv : R + v = X := by
          ext i
          simp [v]
        have hSv : S + v = X + (S - R) := by
          ext i
          simp [v]
          ring
        refine h_no_red_config ⟨P + v, Q + v, R + v, S + v, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j
          fin_cases i <;> fin_cases j <;> simp
        · exact h_red_P (P + v) hpdist
        · exact h_red_Q (Q + v) hqdist
        · simpa [hRv] using hXred
        · simpa [hSv] using hSX
  · intro Y hYS hYred
    cases hRY : c (Y - (S - R)) with
    | Blue => rfl
    | Red =>
        exfalso
        let v : Point := Y - S
        have hpdist : dist (P + v) P = r := by
          have : dist (P + v) P = dist Y S := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1
            ext i
            simp [v]
          simpa [this] using hYS
        have hqdist : dist (Q + v) Q = r := by
          have : dist (Q + v) Q = dist Y S := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1
            ext i
            simp [v]
          simpa [this] using hYS
        have hRv : R + v = Y - (S - R) := by
          ext i
          simp [v]
          ring
        have hSv : S + v = Y := by
          ext i
          simp [v]
        refine h_no_red_config ⟨P + v, Q + v, R + v, S + v, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j
          fin_cases i <;> fin_cases j <;> simp
        · exact h_red_P (P + v) hpdist
        · exact h_red_Q (Q + v) hqdist
        · simpa [hRv] using hRY
        · simpa [hSv] using hYred

/-
With the correct translation vector, the sequence configuration is congruent to a permutation of the original.
-/
def sequence_points_v2 (P0 Q0 R0 S0 : Point) (k : ℤ) : Point × Point × Point × Point :=
  let F := midpoint ℝ P0 Q0
  let M := midpoint ℝ R0 S0
  let v := 2 • (M - F)
  (P0 + k • v, Q0 + k • v, R0 + k • v, S0 + k • v)

/-
The sequence of points Pk, Qk, Rk, Sk is congruent to the original configuration P0, Q0, R0, S0.
-/
lemma lemma_sequence_congruence (P0 Q0 R0 S0 : Point) (k : ℤ) :
  let (Pk, Qk, Rk, Sk) := sequence_points P0 Q0 R0 S0 k
  DistanceCongruent (fun i : Fin 4 => ![Pk, Qk, Rk, Sk] i) (fun i => ![P0, Q0, R0, S0] i) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-
The reflected configuration has no red copy if the original one doesn't.
-/
def reflected_points (P0 Q0 R0 S0 : Point) : Point × Point × Point × Point :=
  let F := midpoint ℝ P0 Q0
  (Q0, P0, reflection F R0, reflection F S0)

lemma lemma_reflected_no_red_copy (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red) :
  let (P0', Q0', R0', S0') := reflected_points P0 Q0 R0 S0
  ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0', Q0', R0', S0'] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red := by
  let F := midpoint ℝ P0 Q0
  have hreflect_dist (A B : Point) : dist (reflection F A) (reflection F B) = dist A B := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : reflection F A - reflection F B = -(A - B) := by
      ext i
      simp [reflection]
    rw [hdiff, norm_neg]
  have hP : reflection F P0 = Q0 := by
    ext i
    simp [F, reflection, midpoint_eq_smul_add]
  have hQ : reflection F Q0 = P0 := by
    ext i
    simp [F, reflection, midpoint_eq_smul_add]
  have hreflected_as_reflection :
      ∀ i : Fin 4,
        (fun i : Fin 4 => ![Q0, P0, reflection F R0, reflection F S0] i) i =
        reflection F ((fun i : Fin 4 => ![P0, Q0, R0, S0] i) i) := by
    intro i
    fin_cases i <;> simp [hP, hQ]
  have hcong_reflected :
      DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i)
        (fun i : Fin 4 => ![Q0, P0, reflection F R0, reflection F S0] i) := by
    intro i j
    rw [hreflected_as_reflection i, hreflected_as_reflection j]
    exact (hreflect_dist ((fun i : Fin 4 => ![P0, Q0, R0, S0] i) i)
      ((fun i : Fin 4 => ![P0, Q0, R0, S0] i) j)).symm
  dsimp [reflected_points, F]
  rintro ⟨p, q, r, s, hcongr, hp, hq, hr, hs⟩
  exact h_no_red_config
    ⟨p, q, r, s,
      by
        intro i j
        rw [hcong_reflected i j]
        exact hcongr i j,
      hp, hq, hr, hs⟩

/-
Generalized Step 1: If Pk, Qk are red at radius r, then Rk, Sk are red at the next radius.
-/
lemma lemma_step_1_gen (c : Point → Color) (P0 Q0 R0 S0 : Point) (k : ℤ) (r : ℝ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (_h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (_h_ge_1 : ∀ k, r_seq k ≥ 1)
  (Pk Qk Rk Sk : Point)
  (h_seq_k : (Pk, Qk, Rk, Sk) = sequence_points P0 Q0 R0 S0 k)
  (h_red_Pk : is_red_circle c Pk r)
  (h_red_Qk : is_red_circle c Qk r)
  (h_r_ge_1 : r ≥ 1) :
  let r_next := (Real.sqrt (4 * r ^ 2 - 1) + Real.sqrt 3) / 2
  is_red_circle c Rk r_next ∧ is_red_circle c Sk r_next := by
  have hseq_congr : DistanceCongruent (fun i : Fin 4 => ![Pk, Qk, Rk, Sk] i) (fun i => ![P0, Q0, R0, S0] i) := by
    have hseq_k' : sequence_points P0 Q0 R0 S0 k = (Pk, Qk, Rk, Sk) := h_seq_k.symm
    simpa [hseq_k'] using lemma_sequence_congruence P0 Q0 R0 S0 k
  have h_no_current : ¬ ∃ (p q r s : Point),
      DistanceCongruent (fun i : Fin 4 => ![Pk, Qk, Rk, Sk] i) (fun i => ![p, q, r, s] i) ∧
      c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red := by
    rintro ⟨p, q, r', s, hcongr, hp, hq, hr, hs⟩
    exact h_no_red_config
      ⟨p, q, r', s,
        by
          intro i j
          rw [← hseq_congr i j]
          exact hcongr i j,
        hp, hq, hr, hs⟩
  have hpair := lemma_red_pair_implies_complementary c r Pk Qk Rk Sk h_red_Pk h_red_Qk h_no_current
  have h_alt := lemma1 c 1 r Rk Sk h_blue hpair (by linarith)
  have hR := lemma2 c 1 r Rk h_blue h_alt.1 (by linarith) (by norm_num)
  have hS := lemma2 c 1 r Sk h_blue h_alt.2 (by linarith) (by norm_num)
  constructor
  · intro X hX
    exact hR X (by simpa using hX)
  · intro X hX
    exact hS X (by simpa using hX)

/-
The configuration {P_{k+1}, Q_{k+1}, R_k, S_k} is congruent to {Q_0, P_0, S_0, R_0}.
-/
lemma lemma_sequence_congruence_step2_correct (P0 Q0 R0 S0 : Point) (k : ℤ) :
  let (_, _, Rk, Sk) := sequence_points_v2 P0 Q0 R0 S0 k
  let (Pk_next, Qk_next, _, _ ) := sequence_points_v2 P0 Q0 R0 S0 (k + 1)
  DistanceCongruent (fun i : Fin 4 => ![Pk_next, Qk_next, Rk, Sk] i) (fun i => ![Q0, P0, S0, R0] i) := by
  let F := midpoint ℝ P0 Q0
  let M := midpoint ℝ R0 S0
  let v : Point := 2 • (M - F)
  change DistanceCongruent
    (fun i : Fin 4 => ![P0 + (k + 1) • v, Q0 + (k + 1) • v, R0 + k • v, S0 + k • v] i)
    (fun i : Fin 4 => ![Q0, P0, S0, R0] i)
  have hv : v = R0 + S0 - P0 - Q0 := by
    ext n
    simp [v, F, M, midpoint_eq_smul_add]
    ring
  have hdist_of_sub_eq (X Y Z W : Point) (h : X - Y = Z - W) : dist X Y = dist Z W := by
    rw [dist_eq_norm, dist_eq_norm, h]
  have hdist_of_sub_eq_neg (X Y Z W : Point) (h : X - Y = -(Z - W)) :
      dist X Y = dist Z W := by
    rw [dist_eq_norm, dist_eq_norm, h, norm_neg]
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [dist_comm]
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · simp [dist_comm]
  · simp
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · simp
  · simp [dist_comm]
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · apply hdist_of_sub_eq_neg
    ext n
    simp [hv]
    ring
  · simp [dist_comm]
  · simp

/-
The configuration {Rk, Sk, Pk_next, Qk_next} has no red copy.
-/
lemma lemma_step_2_no_red_copy (c : Point → Color) (P0 Q0 R0 S0 : Point) (k : ℤ)
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (Pk Qk Rk Sk : Point)
  (h_seq_k : (Pk, Qk, Rk, Sk) = sequence_points_v2 P0 Q0 R0 S0 k)
  (Pk_next Qk_next Rk_next Sk_next : Point)
  (h_seq_k_next : (Pk_next, Qk_next, Rk_next, Sk_next) = sequence_points_v2 P0 Q0 R0 S0 (k + 1)) :
  ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![Rk, Sk, Pk_next, Qk_next] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red := by
  have hseq :
      DistanceCongruent (fun i : Fin 4 => ![Pk_next, Qk_next, Rk, Sk] i)
        (fun i : Fin 4 => ![Q0, P0, S0, R0] i) := by
    have hk : sequence_points_v2 P0 Q0 R0 S0 k = (Pk, Qk, Rk, Sk) := h_seq_k.symm
    have hk_next :
        sequence_points_v2 P0 Q0 R0 S0 (k + 1) =
          (Pk_next, Qk_next, Rk_next, Sk_next) := h_seq_k_next.symm
    simpa [hk, hk_next] using lemma_sequence_congruence_step2_correct P0 Q0 R0 S0 k
  let σ : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  let τ : Fin 4 → Fin 4 := ![3, 2, 1, 0]
  have hB : ∀ i : Fin 4,
      (fun i : Fin 4 => ![P0, Q0, R0, S0] i) i =
        (fun i : Fin 4 => ![Q0, P0, S0, R0] i) (σ i) := by
    intro i
    fin_cases i <;> simp [σ]
  have hA : ∀ i : Fin 4,
      (fun i : Fin 4 => ![Pk_next, Qk_next, Rk, Sk] i) (σ i) =
        (fun i : Fin 4 => ![Rk, Sk, Pk_next, Qk_next] i) (τ i) := by
    intro i
    fin_cases i <;> simp [σ, τ]
  rintro ⟨p, q, r, s, hcongr, hp, hq, hr, hs⟩
  let ρ : Fin 4 → Point := ![p, q, r, s]
  have hT : ∀ i : Fin 4, (fun i : Fin 4 => ![s, r, q, p] i) i = ρ (τ i) := by
    intro i
    fin_cases i <;> simp [ρ, τ]
  refine h_no_red_config ⟨s, r, q, p, ?_, hs, hr, hq, hp⟩
  intro i j
  rw [hB i, hB j, ← hseq (σ i) (σ j), hA i, hA j, hT i, hT j]
  exact hcongr (τ i) (τ j)

/-
Generalized Step 2: If Rk, Sk are red at radius r, then P_{k+1}, Q_{k+1} are red at the next radius.
-/
lemma lemma_step_2_gen (c : Point → Color) (P0 Q0 R0 S0 : Point) (k : ℤ) (r : ℝ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (_h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (_h_ge_1 : ∀ k, r_seq k ≥ 1)
  (Pk Qk Rk Sk : Point)
  (h_seq_k : (Pk, Qk, Rk, Sk) = sequence_points_v2 P0 Q0 R0 S0 k)
  (Pk_next Qk_next Rk_next Sk_next : Point)
  (h_seq_k_next : (Pk_next, Qk_next, Rk_next, Sk_next) = sequence_points_v2 P0 Q0 R0 S0 (k + 1))
  (h_red_Rk : is_red_circle c Rk r)
  (h_red_Sk : is_red_circle c Sk r)
  (h_r_ge_1 : r ≥ 1) :
  let r_next := (Real.sqrt (4 * r ^ 2 - 1) + Real.sqrt 3) / 2
  is_red_circle c Pk_next r_next ∧ is_red_circle c Qk_next r_next := by
  have h_no_current := lemma_step_2_no_red_copy c P0 Q0 R0 S0 k h_no_red_config
    Pk Qk Rk Sk h_seq_k Pk_next Qk_next Rk_next Sk_next h_seq_k_next
  have hpair := lemma_red_pair_implies_complementary c r Rk Sk Pk_next Qk_next h_red_Rk h_red_Sk h_no_current
  have h_alt := lemma1 c 1 r Pk_next Qk_next h_blue hpair (by linarith)
  have hP := lemma2 c 1 r Pk_next h_blue h_alt.1 (by linarith) (by norm_num)
  have hQ := lemma2 c 1 r Qk_next h_blue h_alt.2 (by linarith) (by norm_num)
  constructor
  · intro X hX
    exact hP X (by simpa using hX)
  · intro X hX
    exact hQ X (by simpa using hX)

/-
Generalized Step 2: If Rk, Sk are red at radius r, then P_{k+1}, Q_{k+1} are red at the next radius.
-/
lemma lemma_step_2_gen_renamed (c : Point → Color) (P0 Q0 R0 S0 : Point) (k : ℤ) (r : ℝ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (Pk Qk Rk Sk : Point)
  (h_seq_k : (Pk, Qk, Rk, Sk) = sequence_points_v2 P0 Q0 R0 S0 k)
  (Pk_next Qk_next Rk_next Sk_next : Point)
  (h_seq_k_next : (Pk_next, Qk_next, Rk_next, Sk_next) = sequence_points_v2 P0 Q0 R0 S0 (k + 1))
  (h_red_Rk : is_red_circle c Rk r)
  (h_red_Sk : is_red_circle c Sk r)
  (h_r_ge_1 : r ≥ 1) :
  let r_next := (Real.sqrt (4 * r ^ 2 - 1) + Real.sqrt 3) / 2
  is_red_circle c Pk_next r_next ∧ is_red_circle c Qk_next r_next := by
  exact lemma_step_2_gen c P0 Q0 R0 S0 k r h_blue h_no_red_config h_r_seq_def h_ge_1
    Pk Qk Rk Sk h_seq_k Pk_next Qk_next Rk_next Sk_next h_seq_k_next h_red_Rk h_red_Sk h_r_ge_1

/-
For all k, the circles around Pk, Qk, Rk, Sk with radii from the sequence are red.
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

lemma lemma_case3_induction (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (h_red_0 : is_red_circle c P0 (r_seq 0) ∧ is_red_circle c Q0 (r_seq 0)) :
  ∀ k : ℕ,
    let (Pk, Qk, Rk, Sk) := sequence_points_v2 P0 Q0 R0 S0 k
    is_red_circle c Pk (r_seq (2 * k)) ∧ is_red_circle c Qk (r_seq (2 * k)) ∧
    is_red_circle c Rk (r_seq (2 * k + 1)) ∧ is_red_circle c Sk (r_seq (2 * k + 1)) := by
  intro k
  induction k with
  | zero =>
      have hstep := lemma_step_1_gen c P0 Q0 R0 S0 0 (r_seq 0)
        h_blue h_no_red_config h_r_seq_def h_ge_1
        P0 Q0 R0 S0 (by simp [sequence_points])
        h_red_0.1 h_red_0.2 (h_ge_1 0)
      rw [← h_r_seq_def 0] at hstep
      have hP0 : is_red_circle c P0 (r_seq (2 * 0)) := by simpa using h_red_0.1
      have hQ0 : is_red_circle c Q0 (r_seq (2 * 0)) := by simpa using h_red_0.2
      have hR0 : is_red_circle c R0 (r_seq (2 * 0 + 1)) := by simpa using hstep.1
      have hS0 : is_red_circle c S0 (r_seq (2 * 0 + 1)) := by simpa using hstep.2
      simpa [sequence_points_v2] using ⟨hP0, hQ0, hR0, hS0⟩
  | succ k ih =>
      let F := midpoint ℝ P0 Q0
      let M := midpoint ℝ R0 S0
      let v : Point := 2 • (M - F)
      let Pk : Point := P0 + (k : ℤ) • v
      let Qk : Point := Q0 + (k : ℤ) • v
      let Rk : Point := R0 + (k : ℤ) • v
      let Sk : Point := S0 + (k : ℤ) • v
      let Pn : Point := P0 + ((k : ℤ) + 1) • v
      let Qn : Point := Q0 + ((k : ℤ) + 1) • v
      let Rn : Point := R0 + ((k : ℤ) + 1) • v
      let Sn : Point := S0 + ((k : ℤ) + 1) • v
      have ih' :
          is_red_circle c Pk (r_seq (2 * k)) ∧
          is_red_circle c Qk (r_seq (2 * k)) ∧
          is_red_circle c Rk (r_seq (2 * k + 1)) ∧
          is_red_circle c Sk (r_seq (2 * k + 1)) := by
        simpa [Pk, Qk, Rk, Sk, v, F, M, sequence_points_v2] using ih
      have hstep2 := lemma_step_2_gen_renamed c P0 Q0 R0 S0 (k : ℤ) (r_seq (2 * k + 1))
        h_blue h_no_red_config h_r_seq_def h_ge_1
        Pk Qk Rk Sk
        (by simp [Pk, Qk, Rk, Sk, v, F, M, sequence_points_v2])
        Pn Qn Rn Sn
        (by simp [Pn, Qn, Rn, Sn, v, F, M, sequence_points_v2])
        ih'.2.2.1 ih'.2.2.2 (h_ge_1 (2 * k + 1))
      rw [← h_r_seq_def (2 * k + 1)] at hstep2
      have hidx_next : 2 * Nat.succ k = (2 * k + 1) + 1 := by omega
      have hPQn :
          is_red_circle c Pn (r_seq (2 * Nat.succ k)) ∧
          is_red_circle c Qn (r_seq (2 * Nat.succ k)) := by
        simpa [hidx_next] using hstep2
      have hseq_old_next : (Pn, Qn, Rn, Sn) =
          sequence_points P0 Q0 R0 S0 (-(Nat.succ k : ℤ)) := by
        simp [Pn, Qn, Rn, Sn, sequence_points, v, F, M]
        ext i
        simp
        ring
      have hstep1 := lemma_step_1_gen c P0 Q0 R0 S0 (-(Nat.succ k : ℤ)) (r_seq (2 * Nat.succ k))
        h_blue h_no_red_config h_r_seq_def h_ge_1
        Pn Qn Rn Sn hseq_old_next
        hPQn.1 hPQn.2 (h_ge_1 (2 * Nat.succ k))
      rw [← h_r_seq_def (2 * Nat.succ k)] at hstep1
      simpa [Pn, Qn, Rn, Sn, v, F, M, sequence_points_v2] using
        ⟨hPQn.1, hPQn.2, hstep1.1, hstep1.2⟩

/-
The reflected points R0' and S0' are red circles of radius r_seq 1 (sqrt 3).
-/
lemma lemma_reflected_red_sqrt3 (c : Point → Color) (P0 Q0 R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_config : ¬ ∃ (p q r s : Point),
    DistanceCongruent (fun i : Fin 4 => ![P0, Q0, R0, S0] i) (fun i => ![p, q, r, s] i) ∧
    c p = Color.Red ∧ c q = Color.Red ∧ c r = Color.Red ∧ c s = Color.Red)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (h_red_0 : is_red_circle c P0 (r_seq 0) ∧ is_red_circle c Q0 (r_seq 0)) :
  let (_, _, R0', S0') := reflected_points P0 Q0 R0 S0
  is_red_circle c R0' (r_seq 1) ∧ is_red_circle c S0' (r_seq 1) := by
  let F := midpoint ℝ P0 Q0
  have h_no_ref := lemma_reflected_no_red_copy c P0 Q0 R0 S0 h_no_red_config
  dsimp [reflected_points, F] at h_no_ref ⊢
  have hstep := lemma_step_1_gen c Q0 P0 (reflection F R0) (reflection F S0) 0 (r_seq 0)
    h_blue h_no_ref h_r_seq_def h_ge_1
    Q0 P0 (reflection F R0) (reflection F S0)
    (by simp [sequence_points])
    h_red_0.2 h_red_0.1 (h_ge_1 0)
  rw [← h_r_seq_def 0] at hstep
  simpa using hstep

/-
Two circles intersect if the distance between their centers is between the difference and sum of their radii.
-/
lemma lemma_circles_intersect (C1 C2 : Point) (r1 r2 : ℝ)
  (h_triangle_ineq : abs (r1 - r2) ≤ dist C1 C2 ∧ dist C1 C2 ≤ r1 + r2) :
  ∃ X, dist X C1 = r1 ∧ dist X C2 = r2 := by
  have h_abs_le_sum : abs (r1 - r2) ≤ r1 + r2 :=
    le_trans h_triangle_ineq.1 h_triangle_ineq.2
  have h_bounds := abs_le.mp h_abs_le_sum
  have hr1_nonneg : 0 ≤ r1 := by linarith
  have hr2_nonneg : 0 ≤ r2 := by linarith
  let u : Point := WithLp.toLp 2 ![(1 : ℝ), (0 : ℝ)]
  by_cases hC : C1 = C2
  · subst C2
    have h_abs_zero : abs (r1 - r2) = 0 := by
      apply le_antisymm
      · simpa using h_triangle_ineq.1
      · exact abs_nonneg _
    have hr_eq : r1 = r2 := by
      exact sub_eq_zero.mp (abs_eq_zero.mp h_abs_zero)
    refine ⟨C1 + r1 • u, ?_, ?_⟩
    · rw [dist_eq_norm]
      have hdiff : C1 + r1 • u - C1 = r1 • u := by
        ext i
        fin_cases i <;> simp [u]
      rw [hdiff, norm_smul]
      have hu_norm : ‖u‖ = 1 := by
        norm_num [u, EuclideanSpace.norm_eq]
      rw [hu_norm, Real.norm_of_nonneg hr1_nonneg]
      ring
    · rw [← hr_eq]
      rw [dist_eq_norm]
      have hdiff : C1 + r1 • u - C1 = r1 • u := by
        ext i
        fin_cases i <;> simp [u]
      rw [hdiff, norm_smul]
      have hu_norm : ‖u‖ = 1 := by
        norm_num [u, EuclideanSpace.norm_eq]
      rw [hu_norm, Real.norm_of_nonneg hr1_nonneg]
      ring
  · let d : ℝ := dist C1 C2
    let m : Point := C2 - C1
    let e : Point := (1 / d) • m
    let w : Point := rotate90 e
    let x : ℝ := (r1 ^ 2 - r2 ^ 2 + d ^ 2) / (2 * d)
    let y : ℝ := Real.sqrt (r1 ^ 2 - x ^ 2)
    have hd_pos : 0 < d := by
      dsimp [d]
      exact dist_pos.mpr hC
    have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
    have hm_norm : ‖m‖ = d := by
      dsimp [m, d]
      rw [← dist_eq_norm, dist_comm]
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
    have hnorm_combo (a b : ℝ) :
        ‖a • e + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth]
      rw [norm_smul a e, norm_smul b w, he_norm, hw_norm]
      simp [Real.norm_eq_abs, sq_abs]
    have hfac1 : 0 ≤ (r1 + r2) ^ 2 - d ^ 2 := by
      nlinarith [h_triangle_ineq.2, hd_nonneg, add_nonneg hr1_nonneg hr2_nonneg,
        sq_nonneg (r1 + r2 - d)]
    have hfac2 : 0 ≤ d ^ 2 - (r1 - r2) ^ 2 := by
      have hsqa : (abs (r1 - r2)) ^ 2 = (r1 - r2) ^ 2 := by
        exact sq_abs (r1 - r2)
      nlinarith [h_triangle_ineq.1, abs_nonneg (r1 - r2), sq_nonneg (d - abs (r1 - r2)),
        hsqa]
    have hrad_identity :
        4 * d ^ 2 * (r1 ^ 2 - x ^ 2) =
          ((r1 + r2) ^ 2 - d ^ 2) * (d ^ 2 - (r1 - r2) ^ 2) := by
      dsimp [x]
      field_simp [ne_of_gt hd_pos]
      ring
    have hrad_nonneg : 0 ≤ r1 ^ 2 - x ^ 2 := by
      have hprod : 0 ≤ ((r1 + r2) ^ 2 - d ^ 2) * (d ^ 2 - (r1 - r2) ^ 2) :=
        mul_nonneg hfac1 hfac2
      have hleft : 0 ≤ 4 * d ^ 2 * (r1 ^ 2 - x ^ 2) := by
        rwa [hrad_identity]
      nlinarith [hleft, sq_pos_of_pos hd_pos]
    have hy_sq : y ^ 2 = r1 ^ 2 - x ^ 2 := by
      dsimp [y]
      rw [Real.sq_sqrt hrad_nonneg]
    have hC2_eq : C2 = C1 + d • e := by
      ext i
      simp [e, m]
      field_simp [ne_of_gt hd_pos]
      ring
    have hdist_C1_add (a b : ℝ) :
        dist (C1 + a • e + b • w) C1 = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [dist_eq_norm]
      have hdiff : C1 + a • e + b • w - C1 = a • e + b • w := by
        ext i
        simp
        ring
      rw [hdiff]
      have hsq := hnorm_combo a b
      have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      have hsq' :
          ‖a • e + b • w‖ ^ 2 = (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        rw [hsq, Real.sq_sqrt hnonneg]
      have habs := (sq_eq_sq_iff_abs_eq_abs
        (‖a • e + b • w‖) (Real.sqrt (a ^ 2 + b ^ 2))).mp hsq'
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    have hdist_C2_add (a b : ℝ) :
        dist (C1 + a • e + b • w) C2 = Real.sqrt ((a - d) ^ 2 + b ^ 2) := by
      rw [hC2_eq, dist_eq_norm]
      have hdiff : C1 + a • e + b • w - (C1 + d • e) = (a - d) • e + b • w := by
        ext i
        simp
        ring
      rw [hdiff]
      have hsq := hnorm_combo (a - d) b
      have hnonneg : 0 ≤ (a - d) ^ 2 + b ^ 2 := by positivity
      have hsq' :
          ‖(a - d) • e + b • w‖ ^ 2 =
            (Real.sqrt ((a - d) ^ 2 + b ^ 2)) ^ 2 := by
        rw [hsq, Real.sq_sqrt hnonneg]
      have habs := (sq_eq_sq_iff_abs_eq_abs
        (‖(a - d) • e + b • w‖)
        (Real.sqrt ((a - d) ^ 2 + b ^ 2))).mp hsq'
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    refine ⟨C1 + x • e + y • w, ?_, ?_⟩
    · rw [hdist_C1_add x y]
      have hxy : x ^ 2 + y ^ 2 = r1 ^ 2 := by
        rw [hy_sq]
        ring
      rw [hxy, Real.sqrt_sq_eq_abs, abs_of_nonneg hr1_nonneg]
    · rw [hdist_C2_add x y]
      have hxy : (x - d) ^ 2 + y ^ 2 = r2 ^ 2 := by
        rw [hy_sq]
        dsimp [x]
        field_simp [ne_of_gt hd_pos]
        ring
      rw [hxy, Real.sqrt_sq_eq_abs, abs_of_nonneg hr2_nonneg]

/-
The step size of the sequence r_{n} (every two steps) is less than sqrt(3).
-/
lemma lemma_r_seq_step_bound (n : ℕ)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1) :
  r_seq (n + 2) - r_seq n < Real.sqrt 3 := by
  have hstep : ∀ m, r_seq (m + 1) - r_seq m < Real.sqrt 3 / 2 := by
    intro m
    rw [h_r_seq_def m]
    have hrad_nonneg : 0 ≤ 4 * (r_seq m) ^ 2 - 1 := by
      nlinarith [h_ge_1 m, sq_nonneg (r_seq m - 1)]
    have htwo_nonneg : 0 ≤ 2 * r_seq m := by
      nlinarith [h_ge_1 m]
    have hsqrt_lt : Real.sqrt (4 * (r_seq m) ^ 2 - 1) < 2 * r_seq m := by
      rw [Real.sqrt_lt hrad_nonneg htwo_nonneg]
      nlinarith
    linarith
  have h1 := hstep n
  have h2 := hstep (n + 1)
  linarith

/-
The sequence r_n is unbounded.
-/
lemma lemma_r_seq_unbounded
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2) :
  ∀ M : ℝ, ∃ n, r_seq n > M := by
  let δ : ℝ := (Real.sqrt 3 - 1) / 2
  have hδ_pos : 0 < δ := by
    have hsqrt3_gt_one : 1 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    dsimp [δ]
    linarith
  have h_ge_1 : ∀ n, r_seq n ≥ 1 := fun n => lemma_r_seq_ge_1 n h_r_seq_def
  have hstep : ∀ n, r_seq (n + 1) ≥ r_seq n + δ := by
    intro n
    rw [h_r_seq_def n]
    have hr : r_seq n ≥ 1 := h_ge_1 n
    have hrad_nonneg : 0 ≤ 4 * (r_seq n) ^ 2 - 1 := by
      nlinarith [sq_nonneg (r_seq n - 1)]
    have hrhs_nonneg : 0 ≤ 2 * r_seq n - 1 := by
      linarith
    have hsqrt_lower : 2 * r_seq n - 1 ≤ Real.sqrt (4 * (r_seq n) ^ 2 - 1) := by
      rw [Real.le_sqrt hrhs_nonneg hrad_nonneg]
      nlinarith
    dsimp [δ]
    linarith
  have hlinear : ∀ n, r_seq n ≥ 1 + (n : ℝ) * δ := by
    intro n
    induction n with
    | zero =>
        norm_num [r_seq]
    | succ n ih =>
        have hs := hstep n
        rw [Nat.cast_succ]
        linarith
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - 1) / δ)
  refine ⟨n, ?_⟩
  have hmul : M - 1 < (n : ℝ) * δ := by
    rw [div_lt_iff₀ hδ_pos] at hn
    simpa [mul_comm] using hn
  have htarget : M < 1 + (n : ℝ) * δ := by
    linarith
  linarith [hlinear n]

lemma lemma_circle_intersection_exists_even_constrained (d : ℝ)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_ge_1 : ∀ k, r_seq k ≥ 1)
  (h_d_large : d ≥ r_seq 2 - Real.sqrt 3) :
  ∃ k ≥ 1, let r := r_seq (2 * k)
       abs (r - Real.sqrt 3) ≤ d ∧ d ≤ r + Real.sqrt 3 := by
  classical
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
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ d ≤ r_seq (2 * k) + Real.sqrt 3
  have hP_exists : ∃ k, P k := by
    obtain ⟨n, hn⟩ := lemma_r_seq_unbounded h_r_seq_def d
    refine ⟨n + 1, ?_, ?_⟩
    · omega
    · have hnle : n ≤ 2 * (n + 1) := by omega
      have hgt : d < r_seq (2 * (n + 1)) :=
        lt_of_lt_of_le hn (hmono hnle)
      linarith
  let k : ℕ := Nat.find hP_exists
  have hkP : P k := Nat.find_spec hP_exists
  have hk_ge_one : 1 ≤ k := hkP.1
  have hr_ge_sqrt3 : Real.sqrt 3 ≤ r_seq (2 * k) := by
    calc
      Real.sqrt 3 = r_seq 1 := h_r_seq_one.symm
      _ ≤ r_seq (2 * k) := hmono (by omega)
  have hd_nonneg : 0 ≤ d := by
    have hr2_ge_sqrt3 : Real.sqrt 3 ≤ r_seq 2 := by
      calc
        Real.sqrt 3 = r_seq 1 := h_r_seq_one.symm
        _ ≤ r_seq 2 := hmono (by omega)
    linarith
  have h_lower : r_seq (2 * k) - Real.sqrt 3 ≤ d := by
    by_cases hk_one : k = 1
    · rw [hk_one]
      simpa using h_d_large
    · have hk_gt_one : 1 < k := lt_of_le_of_ne hk_ge_one (Ne.symm hk_one)
      have hprev_lt_k : k - 1 < k := by omega
      have hnot_prev : ¬ P (k - 1) := Nat.find_min hP_exists hprev_lt_k
      have hprev_ge_one : 1 ≤ k - 1 := by omega
      have hnot_prev_le : ¬ d ≤ r_seq (2 * (k - 1)) + Real.sqrt 3 := by
        intro hle
        exact hnot_prev ⟨hprev_ge_one, hle⟩
      have hprev_lt_d : r_seq (2 * (k - 1)) + Real.sqrt 3 < d :=
        lt_of_not_ge hnot_prev_le
      have hstep := lemma_r_seq_step_bound (2 * (k - 1)) h_r_seq_def h_ge_1
      have hidx : 2 * (k - 1) + 2 = 2 * k := by omega
      rw [hidx] at hstep
      linarith [hsqrt3_nonneg]
  refine ⟨k, hk_ge_one, ?_, hkP.2⟩
  exact abs_le.mpr ⟨by linarith, h_lower⟩

lemma lemma_r_seq_triangle (n : ℕ) (O : Point) (P : Point)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (hP : dist P O = r_seq (n + 1)) :
  ∃ Y Z : Point, dist Y O = r_seq n ∧ dist Z O = r_seq n ∧
    regular_triangle_side_1 (fun i => match i with | 0 => P | 1 => Y | 2 => Z) := by
  have h_ge_1 : r_seq n ≥ 1 := lemma_r_seq_ge_1 n h_r_seq_def
  have h_formula :
      dist P O =
        (Real.sqrt (4 * (r_seq n) ^ 2 - (1:ℝ) ^ 2) + (1:ℝ) * Real.sqrt 3) / 2 := by
    rw [hP, h_r_seq_def n]
    ring_nf
  obtain ⟨Y, Z, hY, hZ, hYZ, hPY, hPZ⟩ :=
    lemma2_geom_explicit (r_seq n) 1 O P (by linarith) (by norm_num) h_formula
  refine ⟨Y, Z, hY, hZ, ?_⟩
  constructor
  · exact hPY
  constructor
  · exact hYZ
  · simpa [dist_comm] using hPZ

/-
If the n-th circle is 1-alternating, then the (n+1)-th circle is red.
-/
lemma lemma_alt_implies_red_next (c : Point → Color) (O : Point) (n : ℕ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_alt : t_alternating c O (r_seq n) 1)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2) :
  is_red_circle c O (r_seq (n + 1)) := by
  intro P hP
  obtain ⟨Y, Z, hY, hZ, htri⟩ := lemma_r_seq_triangle n O P h_r_seq_def hP
  rcases htri with ⟨hPY, hYZ, hZP⟩
  cases hPcolor : c P with
  | Red =>
      rfl
  | Blue =>
      have hYred : c Y = Color.Red := by
        cases hYcolor : c Y with
        | Red => rfl
        | Blue => exact False.elim (h_blue P Y hPY ⟨hPcolor, hYcolor⟩)
      have hZred : c Z = Color.Red := by
        cases hZcolor : c Z with
        | Red => rfl
        | Blue => exact False.elim (h_blue P Z (by rw [dist_comm]; exact hZP) ⟨hPcolor, hZcolor⟩)
      exact False.elim (h_alt Y Z hY hZ hYZ (by rw [hYred, hZred]))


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

lemma lemma_complementary_next (c : Point → Color) (R0 S0 : Point) (n : ℕ)
  (h_no_red_pair : ¬ ∃ (p q : Fin 3 → Point),
    regular_triangle_side_1 p ∧
    (∀ i, q i = p i + (S0 - R0)) ∧
    (∀ i, c (p i) = Color.Red) ∧
    (∀ i, c (q i) = Color.Red))
  (h_red_n : is_red_circle c R0 (r_seq n) ∧ is_red_circle c S0 (r_seq n))
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2) :
  complementary_pair c R0 S0 (r_seq (n + 1)) := by
  let v : Point := S0 - R0
  have htranslate (A : Point) : dist (A + v) S0 = dist A R0 := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp [v]
    ring
  have htranslate_sub (A : Point) : dist (A - v) R0 = dist A S0 := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp [v]
    ring
  constructor
  · intro X hX hXred
    cases hXv : c (X + (S0 - R0)) with
    | Blue => rfl
    | Red =>
        exfalso
        obtain ⟨Y, Z, hY, hZ, htri⟩ := lemma_r_seq_triangle n R0 X h_r_seq_def hX
        let p : Fin 3 → Point := fun i => match i with | 0 => X | 1 => Y | 2 => Z
        let q : Fin 3 → Point := fun i => p i + v
        have hpred : ∀ i, c (p i) = Color.Red := by
          intro i
          fin_cases i
          · exact hXred
          · exact h_red_n.1 Y hY
          · exact h_red_n.1 Z hZ
        have hqred : ∀ i, c (q i) = Color.Red := by
          intro i
          fin_cases i
          · simpa [q, p, v] using hXv
          · have hYq : dist (Y + v) S0 = r_seq n := by
              simpa [htranslate Y] using hY
            exact h_red_n.2 (Y + v) hYq
          · have hZq : dist (Z + v) S0 = r_seq n := by
              simpa [htranslate Z] using hZ
            exact h_red_n.2 (Z + v) hZq
        exact h_no_red_pair ⟨p, q, by exact htri, by intro i; rfl, hpred, hqred⟩
  · intro Y hY hYred
    cases hYv : c (Y - (S0 - R0)) with
    | Blue => rfl
    | Red =>
        exfalso
        have hYbase : dist (Y - v) R0 = r_seq (n + 1) := by
          simpa [htranslate_sub Y] using hY
        obtain ⟨A, B, hA, hB, htri⟩ := lemma_r_seq_triangle n R0 (Y - v) h_r_seq_def hYbase
        let p : Fin 3 → Point := fun i => match i with | 0 => Y - v | 1 => A | 2 => B
        let q : Fin 3 → Point := fun i => p i + v
        have hq0 : (Y - v) + v = Y := by
          ext i
          simp [v]
        have hpred : ∀ i, c (p i) = Color.Red := by
          intro i
          fin_cases i
          · simpa [p, v] using hYv
          · exact h_red_n.1 A hA
          · exact h_red_n.1 B hB
        have hqred : ∀ i, c (q i) = Color.Red := by
          intro i
          fin_cases i
          · simpa [q, p, hq0] using hYred
          · have hAq : dist (A + v) S0 = r_seq n := by
              simpa [htranslate A] using hA
            exact h_red_n.2 (A + v) hAq
          · have hBq : dist (B + v) S0 = r_seq n := by
              simpa [htranslate B] using hB
            exact h_red_n.2 (B + v) hBq
        exact h_no_red_pair ⟨p, q, by exact htri, by intro i; rfl, hpred, hqred⟩

/-
If the n-th circles are red, and there are no red pairs of triangles, then the (n+1)-th circles are 1-alternating.
-/
lemma lemma_red_implies_alt_next (c : Point → Color) (_t : ℝ) (R0 S0 : Point) (n : ℕ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_pair : ¬ ∃ (p q : Fin 3 → Point),
    regular_triangle_side_1 p ∧
    (∀ i, q i = p i + (S0 - R0)) ∧
    (∀ i, c (p i) = Color.Red) ∧
    (∀ i, c (q i) = Color.Red))
  (h_red_n : is_red_circle c R0 (r_seq n) ∧ is_red_circle c S0 (r_seq n))
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2) :
  t_alternating c R0 (r_seq (n + 1)) 1 ∧ t_alternating c S0 (r_seq (n + 1)) 1 := by
  have hpair := lemma_complementary_next c R0 S0 n h_no_red_pair h_red_n h_r_seq_def
  have hge : r_seq (n + 1) ≥ 1 / 2 := by
    have hge1 := lemma_r_seq_ge_1 (n + 1) h_r_seq_def
    linarith
  exact lemma1 c 1 (r_seq (n + 1)) R0 S0 h_blue hpair hge

/-
If $r_1$ circles are red, then all odd $r_{2k+1}$ circles are red.
-/
lemma lemma_odd_seq_red_from_1 (c : Point → Color) (R0 S0 : Point)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_no_red_pair_general : ∀ _n : ℕ, ¬ ∃ (p q : Fin 3 → Point),
    regular_triangle_side_1 p ∧
    (∀ i, q i = p i + (S0 - R0)) ∧
    (∀ i, c (p i) = Color.Red) ∧
    (∀ i, c (q i) = Color.Red))
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2)
  (h_red_1 : is_red_circle c R0 (r_seq 1) ∧ is_red_circle c S0 (r_seq 1)) :
  ∀ k, is_red_circle c R0 (r_seq (2 * k + 1)) ∧ is_red_circle c S0 (r_seq (2 * k + 1)) := by
  intro k
  induction k with
  | zero =>
      simpa using h_red_1
  | succ k ih =>
      have halt := lemma_red_implies_alt_next c 1 R0 S0 (2 * k + 1) h_blue
        (h_no_red_pair_general (2 * k + 1)) ih h_r_seq_def
      have hRred := lemma_alt_implies_red_next c R0 ((2 * k + 1) + 1) h_blue halt.1 h_r_seq_def
      have hSred := lemma_alt_implies_red_next c S0 ((2 * k + 1) + 1) h_blue halt.2 h_r_seq_def
      constructor
      · convert hRred using 2; omega
      · convert hSred using 2; omega

lemma lemma3_case3_contradiction_final_v3_proven (c : Point → Color) (_t : ℝ)
  (h_blue : ∀ A B : Point, dist A B = 1 → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (R0 S0 R0' S0' : Point)
  (h_red_circles_1 : is_red_circle c R0 (r_seq 1) ∧ is_red_circle c S0 (r_seq 1))
  (h_red_circles'_1 : is_red_circle c R0' (r_seq 1) ∧ is_red_circle c S0' (r_seq 1))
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
  have h_r_seq_one : r_seq 1 = Real.sqrt 3 := by
    rw [h_r_seq_def 0]
    norm_num [r_seq]
  obtain ⟨k, hk_ge_one, hk_bounds⟩ :=
    lemma_circle_intersection_exists_even_constrained (dist S0 R0')
      h_r_seq_def h_ge_1 (le_of_lt h_dist_S0_R0')
  have h_inter_bounds :
      abs (r_seq (2 * k) - Real.sqrt 3) ≤ dist S0 R0' ∧
        dist S0 R0' ≤ r_seq (2 * k) + Real.sqrt 3 := by
    simpa using hk_bounds
  obtain ⟨X, hXS0, hXR0'⟩ :=
    lemma_circles_intersect S0 R0' (r_seq (2 * k)) (Real.sqrt 3) h_inter_bounds
  let n : ℕ := 2 * k - 1
  have hn_succ : n + 1 = 2 * k := by
    dsimp [n]
    omega
  obtain ⟨Y, Z, hYS0, hZS0, htri⟩ :=
    lemma_r_seq_triangle n S0 X h_r_seq_def (by
      rw [hn_succ]
      exact hXS0)
  have h_no_red_pair_general :
      ∀ _n : ℕ, ¬ ∃ (p q : Fin 3 → Point),
        regular_triangle_side_1 p ∧
        (∀ i, q i = p i + (R0 - S0)) ∧
        (∀ i, c (p i) = Color.Red) ∧
        (∀ i, c (q i) = Color.Red) := by
    intro _
    exact h_no_red_pair
  have hodd :=
    lemma_odd_seq_red_from_1 c S0 R0 h_blue h_no_red_pair_general
      h_r_seq_def ⟨h_red_circles_1.2, h_red_circles_1.1⟩
  let m : ℕ := k - 1
  have hm_idx : 2 * m + 1 = n := by
    dsimp [m, n]
    omega
  have hS0_red_n : is_red_circle c S0 (r_seq n) := by
    rw [← hm_idx]
    exact (hodd m).1
  have hR0_red_n : is_red_circle c R0 (r_seq n) := by
    rw [← hm_idx]
    exact (hodd m).2
  have htrans_vec : R0 - S0 = S0' - R0' := by
    ext i
    have hi := congrArg (fun P : Point => P i) h_vec
    simp at hi ⊢
    linarith
  have hdist_translate (P A B : Point) :
      dist (P + (B - A)) B = dist P A := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp
    ring
  let p : Fin 3 → Point := fun i => match i with | 0 => X | 1 => Y | 2 => Z
  let q : Fin 3 → Point := fun i => p i + (R0 - S0)
  have hp_tri : regular_triangle_side_1 p := by
    exact htri
  have hp_red : ∀ i, c (p i) = Color.Red := by
    intro i
    fin_cases i
    · dsimp [p]
      apply h_red_circles'_1.1
      rw [h_r_seq_one]
      exact hXR0'
    · dsimp [p]
      exact hS0_red_n Y hYS0
    · dsimp [p]
      exact hS0_red_n Z hZS0
  have hq_red : ∀ i, c (q i) = Color.Red := by
    intro i
    fin_cases i
    · dsimp [q, p]
      apply h_red_circles'_1.2
      rw [h_r_seq_one, htrans_vec, hdist_translate]
      exact hXR0'
    · dsimp [q, p]
      apply hR0_red_n
      rw [hdist_translate]
      exact hYS0
    · dsimp [q, p]
      apply hR0_red_n
      rw [hdist_translate]
      exact hZS0
  exact h_no_red_pair ⟨p, q, hp_tri, (by intro i; rfl), hp_red, hq_red⟩

lemma lemma_two_circles_contain_triangle_aux_intersection (O1 O2 : Point) (r : ℝ)
  (h_dist_ge : dist O1 O2 >= Real.sqrt 3 / 2)
  (h_dist_le : dist O1 O2 <= r)
  (h_r : r >= 2) :
  ∃ V : Point, dist V O1 = r ∧ dist V O2 = Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2 := by
  let r2 : ℝ := Real.sqrt (r ^ 2 - 1 / 4) + Real.sqrt 3 / 2
  have hr_nonneg : 0 ≤ r := by linarith
  have hsqrt_le_r : Real.sqrt (r ^ 2 - 1 / 4) ≤ r := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact hr_nonneg
    · nlinarith
  have hrad_nonneg : 0 ≤ r ^ 2 - 1 / 4 := by nlinarith
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have hsqrt3_le_two : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt_lower : r - Real.sqrt 3 / 2 ≤ Real.sqrt (r ^ 2 - 1 / 4) := by
    have hleft_nonneg : 0 ≤ r - Real.sqrt 3 / 2 := by linarith
    rw [Real.le_sqrt hleft_nonneg hrad_nonneg]
    nlinarith [hsqrt3_sq, h_r, hsqrt3_nonneg]
  have hr2_nonneg : 0 ≤ r2 := by
    dsimp [r2]
    positivity
  have htri : abs (r - r2) ≤ dist O1 O2 ∧ dist O1 O2 ≤ r + r2 := by
    constructor
    · rw [abs_sub_le_iff]
      constructor
      · have hdist_nonneg : 0 ≤ dist O1 O2 := dist_nonneg
        dsimp [r2]
        linarith
      · dsimp [r2]
        linarith
    · linarith
  obtain ⟨V, hV1, hV2⟩ := lemma_circles_intersect O1 O2 r r2 htri
  exact ⟨V, hV1, hV2⟩

lemma lemma_chord_from_midpoint (O : Point) (M : Point) (r : ℝ)
  (h_dist : dist M O = Real.sqrt (r ^ 2 - 1 / 4))
  (h_r : r ≥ 0.5) :
  ∃ B1 B2 : Point, midpoint ℝ B1 B2 = M ∧ dist B1 B2 = 1 ∧ dist B1 O = r ∧ dist B2 O = r := by
  let m : Point := M - O
  have hr_nonneg : 0 ≤ r := by linarith
  have hrad_nonneg : 0 ≤ r ^ 2 - 1 / 4 := by nlinarith
  have hm_norm : ‖m‖ = Real.sqrt (r ^ 2 - 1 / 4) := by
    simpa [m, dist_eq_norm] using h_dist
  have hm_sq : ‖m‖ ^ 2 = r ^ 2 - 1 / 4 := by
    have hsq := congrArg (fun x : ℝ => x^2) hm_norm
    change ‖m‖ ^ 2 = Real.sqrt (r ^ 2 - 1 / 4) ^ 2 at hsq
    rw [Real.sq_sqrt hrad_nonneg] at hsq
    exact hsq
  by_cases hm_zero : m = 0
  · have hr_sq : r ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have hm0 : ‖m‖ ^ 2 = 0 := by simp [hm_zero]
      nlinarith [hm_sq, hm0]
    have hr_abs : |r| = |(1 / 2 : ℝ)| := (sq_eq_sq_iff_abs_eq_abs r (1 / 2)).mp hr_sq
    have hr_half : r = 1 / 2 := by
      rwa [abs_of_nonneg hr_nonneg, abs_of_nonneg (by norm_num)] at hr_abs
    let e : Point := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u : Point := (1 / 2 : ℝ) • e
    have he_norm : ‖e‖ = 1 := by
      simp [e]
    have hu : ‖u‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm]
      norm_num
    refine ⟨M + u, M - u, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [midpoint_eq_smul_add]
      ring
    · rw [dist_eq_norm]
      have hdiff : M + u - (M - u) = (2 : ℝ) • u := by
        ext i
        simp
        ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [hu]
      norm_num
    · rw [dist_eq_norm]
      have hMO : M - O = 0 := hm_zero
      have hdiff : M + u - O = u := by
        ext i
        have hi := congrArg (fun P : Point => P i) hMO
        simp at hi ⊢
        linarith
      rw [hdiff]
      rw [hu, hr_half]
    · rw [dist_eq_norm]
      have hMO : M - O = 0 := hm_zero
      have hdiff : M - u - O = -u := by
        ext i
        have hi := congrArg (fun P : Point => P i) hMO
        simp at hi ⊢
        linarith
      rw [hdiff, norm_neg]
      rw [hu, hr_half]
  · let w : Point := rotate90 m
    let u : Point := (1 / (2 * ‖m‖) : ℝ) • w
    have hm_pos : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg m) (by
      intro h
      exact hm_zero (norm_eq_zero.mp h.symm))
    have hcoef_nonneg : 0 ≤ (1 / (2 * ‖m‖) : ℝ) := by positivity
    have hu_norm : ‖u‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hcoef_nonneg, rotate90_norm]
      field_simp [ne_of_gt hm_pos]
    have horth : inner ℝ m u = 0 := by
      simp [u, w, inner_smul_right, rotate90_inner]
    refine ⟨M + u, M - u, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [midpoint_eq_smul_add]
      ring
    · rw [dist_eq_norm]
      have hdiff : M + u - (M - u) = (2 : ℝ) • u := by
        ext i
        simp
        ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), hu_norm]
      norm_num
    · rw [dist_eq_norm]
      have hdiff : M + u - O = m + u := by
        ext i
        simp [m]
        ring
      rw [hdiff]
      have hsq : ‖m + u‖ ^ 2 = r ^ 2 := by
        rw [norm_add_sq_real, horth, hm_sq, hu_norm]
        ring
      have habs := (sq_eq_sq_iff_abs_eq_abs ‖m + u‖ r).mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr_nonneg] at habs
    · rw [dist_eq_norm]
      have hdiff : M - u - O = m - u := by
        ext i
        simp [m]
        ring
      rw [hdiff]
      have hsq : ‖m - u‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_sq_real, horth, hm_sq, hu_norm]
        ring
      have habs := (sq_eq_sq_iff_abs_eq_abs ‖m - u‖ r).mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr_nonneg] at habs

lemma lemma_segment_partition (A B : Point) (a b : ℝ)
  (ha : a ≥ 0) (hb : b ≥ 0)
  (h_dist : dist A B = a + b) :
  ∃ M : Point, M ∈ segment ℝ A B ∧ dist M A = a ∧ dist M B = b := by
  by_cases hsum : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hAB : dist A B = 0 := by simpa [hsum] using h_dist
    have hBA : B = A := by
      exact dist_eq_zero.mp (by simpa [dist_comm] using hAB)
    refine ⟨A, left_mem_segment ℝ A B, ?_, ?_⟩
    · simp [ha0]
    · simp [hb0, hBA]
  · have hsum_pos : 0 < a + b := by
      have hnonneg : 0 ≤ a + b := by linarith
      exact lt_of_le_of_ne hnonneg (Ne.symm hsum)
    let θ : ℝ := a / (a + b)
    let M : Point := (1 - θ) • A + θ • B
    have hθ_nonneg : 0 ≤ θ := by
      dsimp [θ]
      positivity
    have hθ_le_one : θ ≤ 1 := by
      dsimp [θ]
      rw [div_le_one hsum_pos]
      linarith
    have hone_minus_nonneg : 0 ≤ 1 - θ := by linarith
    refine ⟨M, ?_, ?_, ?_⟩
    · rw [segment_eq_image]
      exact ⟨θ, ⟨hθ_nonneg, hθ_le_one⟩, rfl⟩
    · have hdiff : M - A = θ • (B - A) := by
        ext i
        simp [M]
        ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθ_nonneg]
      rw [← dist_eq_norm, dist_comm, h_dist]
      dsimp [θ]
      field_simp [hsum]
    · have hdiff : M - B = (1 - θ) • (A - B) := by
        ext i
        simp [M]
        ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hone_minus_nonneg]
      rw [← dist_eq_norm, h_dist]
      dsimp [θ]
      field_simp [hsum]
      ring


end
end OpenProofs.Lib.Juhasz214
