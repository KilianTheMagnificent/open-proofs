import Mathlib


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

abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

def DistanceCongruent {ι : Type*} (p q : ι → Point) : Prop :=
  ∀ i j, dist (p i) (p j) = dist (q i) (q j)

inductive Color
| Red
| Blue
deriving DecidableEq

def t_alternating (c : Point → Color) (O : Point) (r t : ℝ) : Prop :=
  ∀ P Q : Point, dist P O = r → dist Q O = r → dist P Q = t → c P ≠ c Q

/-
Two circles of radius r centered at P and Q form a complementary pair if for any red point on one circle, the corresponding point on the other circle (via translation by Q - P) is blue.
-/
def complementary_pair (c : Point → Color) (P Q : Point) (r : ℝ) : Prop :=
  (∀ X : Point, dist X P = r → c X = Color.Red → c (X + (Q - P)) = Color.Blue) ∧
  (∀ Y : Point, dist Y Q = r → c Y = Color.Red → c (Y - (Q - P)) = Color.Blue)

/-
Given any coloring without blue points of distance t, both members of a complementary pair of radius r (r >= t/2) are t-alternating.
-/
lemma lemma1 (c : Point → Color) (t r : ℝ) (P Q : Point)
  (h_blue : ∀ A B : Point, dist A B = t → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_pair : complementary_pair c P Q r)
  (h_r : r ≥ t / 2) :
  t_alternating c P r t ∧ t_alternating c Q r t := by
  have _h_r : r ≥ t / 2 := h_r
  constructor
  · intro A B hA hB hAB hsame
    cases hAcolor : c A with
    | Red =>
        have hBred : c B = Color.Red := by
          rw [← hsame]
          exact hAcolor
        have hAblue : c (A + (Q - P)) = Color.Blue := h_pair.1 A hA hAcolor
        have hBblue : c (B + (Q - P)) = Color.Blue := h_pair.1 B hB hBred
        have hAB' : dist (A + (Q - P)) (B + (Q - P)) = t := by
          rw [dist_add_right, hAB]
        exact h_blue (A + (Q - P)) (B + (Q - P)) hAB' ⟨hAblue, hBblue⟩
    | Blue =>
        have hBblue : c B = Color.Blue := by
          rw [← hsame]
          exact hAcolor
        exact h_blue A B hAB ⟨hAcolor, hBblue⟩
  · intro A B hA hB hAB hsame
    cases hAcolor : c A with
    | Red =>
        have hBred : c B = Color.Red := by
          rw [← hsame]
          exact hAcolor
        have hAblue : c (A - (Q - P)) = Color.Blue := h_pair.2 A hA hAcolor
        have hBblue : c (B - (Q - P)) = Color.Blue := h_pair.2 B hB hBred
        have hAB' : dist (A - (Q - P)) (B - (Q - P)) = t := by
          rw [dist_sub_right, hAB]
        exact h_blue (A - (Q - P)) (B - (Q - P)) hAB' ⟨hAblue, hBblue⟩
    | Blue =>
        have hBblue : c B = Color.Blue := by
          rw [← hsame]
          exact hAcolor
        exact h_blue A B hAB ⟨hAcolor, hBblue⟩

/-
Rotation by 90 degrees preserves the norm of a vector.
-/
def rotate90 (v : Point) : Point :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -v 1 else v 0)

lemma rotate90_norm (v : Point) : ‖rotate90 v‖ = ‖v‖ := by
  simp [rotate90, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  ring_nf

/-
The inner product of a vector and its 90-degree rotation is zero.
-/
lemma rotate90_inner (v : Point) : inner ℝ v (rotate90 v) = (0 : ℝ) := by
  simp [rotate90, inner, Fin.sum_univ_two]
  ring

/-
Explicit construction for lemma2_geom using rotation.
-/
lemma lemma2_geom_explicit (r t : ℝ) (O P : Point)
  (h_r : r ≥ t / 2)
  (h_t_pos : t ≥ 0)
  (h_r1 : dist P O = (Real.sqrt (4 * r ^ 2 - t ^ 2) + t * Real.sqrt 3) / 2) :
  ∃ A B : Point, dist A O = r ∧ dist B O = r ∧ dist A B = t ∧ dist P A = t ∧ dist P B = t := by
  by_cases ht0 : t = 0
  · have hr_nonneg : 0 ≤ r := by linarith
    have hsqrt : Real.sqrt (4 * r ^ 2 - t ^ 2) = 2 * r := by
      rw [ht0]
      ring_nf
      rw [show r ^ 2 * 4 = (2 * r) ^ 2 by ring]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      ring
    have hPO : dist P O = r := by
      rw [h_r1, hsqrt, ht0]
      ring
    refine ⟨P, P, hPO, hPO, ?_, ?_, ?_⟩
    · simp [ht0]
    · simp [ht0]
    · simp [ht0]
  · have ht_pos : 0 < t := lt_of_le_of_ne h_t_pos (Ne.symm ht0)
    have hr_nonneg : 0 ≤ r := by linarith
    let d : ℝ := dist P O
    let m : Point := P - O
    let h : ℝ := Real.sqrt (r ^ 2 - (t / 2) ^ 2)
    have hrad_nonneg : 0 ≤ r ^ 2 - (t / 2) ^ 2 := by
      nlinarith [h_r, sq_nonneg (r - t / 2)]
    have hsqrt4 : Real.sqrt (4 * r ^ 2 - t ^ 2) = 2 * h := by
      have hrewrite : 4 * r ^ 2 - t ^ 2 = (2 * h) ^ 2 := by
        dsimp [h]
        rw [mul_pow, Real.sq_sqrt hrad_nonneg]
        ring
      rw [hrewrite, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    have hd_eq : d = h + t * Real.sqrt 3 / 2 := by
      dsimp [d]
      rw [h_r1, hsqrt4]
      ring
    have hsqrt3_pos : 0 < Real.sqrt 3 := by
      rw [Real.sqrt_pos]
      norm_num
    have hd_pos : 0 < d := by
      have hh_nonneg : 0 ≤ h := Real.sqrt_nonneg _
      nlinarith
    let e : Point := (1 / d) • m
    let w : Point := rotate90 e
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
    have hnorm_combo (a b : ℝ) :
        ‖a • e + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth]
      change (‖a • ((1 / d) • m)‖ ^ 2 + 2 * ((starRingEnd ℝ) a * (b * 0)) +
          ‖b • w‖ ^ 2 = a ^ 2 + b ^ 2)
      rw [norm_smul a ((1 / d) • m), norm_smul b w]
      rw [norm_smul (1 / d) m, hm_norm, hw_norm]
      simp [Real.norm_eq_abs, abs_of_pos hd_pos]
      field_simp [ne_of_gt hd_pos]
      rw [sq_abs]
    let A : Point := O + h • e + (t / 2) • w
    let B : Point := O + h • e - (t / 2) • w
    have hdist_O_add (a b : ℝ) :
        dist (O + a • e + b • w) O = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [dist_eq_norm]
      have hdiff : O + a • e + b • w - O = a • e + b • w := by
        ext i
        simp
        ring
      rw [hdiff]
      have hsq := hnorm_combo a b
      have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      have hsq' : ‖a • e + b • w‖ ^ 2 = (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        rw [hsq, Real.sq_sqrt hnonneg]
      have habs := (sq_eq_sq_iff_abs_eq_abs
        (‖a • e + b • w‖) (Real.sqrt (a ^ 2 + b ^ 2))).mp hsq'
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    have hrad_eq : Real.sqrt (h ^ 2 + (t / 2) ^ 2) = r := by
      have hsq : h ^ 2 + (t / 2) ^ 2 = r ^ 2 := by
        dsimp [h]
        rw [Real.sq_sqrt hrad_nonneg]
        ring
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hr_nonneg]
    have hAO : dist A O = r := by
      dsimp [A]
      rw [hdist_O_add h (t / 2), hrad_eq]
    have hBO : dist B O = r := by
      dsimp [B]
      have hdist := hdist_O_add h (-(t / 2))
      rw [show O + h • e - (t / 2) • w = O + h • e + (-(t / 2)) • w by
        ext i
        simp
        ring]
      rw [hdist]
      convert hrad_eq using 2
      ring
    have hAB : dist A B = t := by
      rw [dist_eq_norm]
      have hdiff : A - B = t • w := by
        ext i
        simp [A, B]
        ring
      rw [hdiff, norm_smul, hw_norm, Real.norm_of_nonneg h_t_pos]
      ring
    have hd_minus_h : d - h = t * Real.sqrt 3 / 2 := by
      rw [hd_eq]
      ring
    have hP_eq : P = O + d • e := by
      ext i
      simp [e, m]
      field_simp [ne_of_gt hd_pos]
      ring
    have hdist_P_add (b : ℝ) :
        dist P (O + h • e + b • w) =
          Real.sqrt ((d - h) ^ 2 + b ^ 2) := by
      rw [hP_eq, dist_eq_norm]
      have hdiff : O + d • e - (O + h • e + b • w) = (d - h) • e + (-b) • w := by
        ext i
        simp
        ring
      rw [hdiff]
      have hsq := hnorm_combo (d - h) (-b)
      have hnonneg : 0 ≤ (d - h) ^ 2 + b ^ 2 := by positivity
      have hsq' :
          ‖(d - h) • e + (-b) • w‖ ^ 2 =
            (Real.sqrt ((d - h) ^ 2 + b ^ 2)) ^ 2 := by
        rw [hsq]
        rw [show (d - h) ^ 2 + (-b) ^ 2 = (d - h) ^ 2 + b ^ 2 by ring]
        rw [Real.sq_sqrt hnonneg]
      have habs := (sq_eq_sq_iff_abs_eq_abs
        (‖(d - h) • e + (-b) • w‖)
        (Real.sqrt ((d - h) ^ 2 + b ^ 2))).mp hsq'
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    have hPA : dist P A = t := by
      dsimp [A]
      rw [hdist_P_add (t / 2), hd_minus_h]
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      rw [show (t * Real.sqrt 3 / 2) ^ 2 + (t / 2) ^ 2 = t ^ 2 by
        ring_nf
        rw [hsqrt3_sq]
        ring]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h_t_pos]
    have hPB : dist P B = t := by
      dsimp [B]
      rw [show O + h • e - (t / 2) • w = O + h • e + (-(t / 2)) • w by
        ext i
        simp
        ring]
      rw [hdist_P_add (-(t / 2)), hd_minus_h]
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      rw [show (t * Real.sqrt 3 / 2) ^ 2 + (-(t / 2)) ^ 2 = t ^ 2 by
        ring_nf
        rw [hsqrt3_sq]
        ring]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h_t_pos]
    exact ⟨A, B, hAO, hBO, hAB, hPA, hPB⟩

/-
Lemma 2: If a circle of radius r is t-alternating, then the circle of radius r1 consists of red points only.
-/
lemma lemma2 (c : Point → Color) (t r : ℝ) (O : Point)
  (h_blue : ∀ A B : Point, dist A B = t → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_alt : t_alternating c O r t)
  (h_r : r ≥ t / 2)
  (h_t : t ≥ 0) :
  let r1 := (Real.sqrt (4 * r ^ 2 - t ^ 2) + t * Real.sqrt 3) / 2
  ∀ P : Point, dist P O = r1 → c P = Color.Red := by
  intro r1 P hP
  obtain ⟨A, B, hA, hB, hAB, hPA, hPB⟩ :=
    lemma2_geom_explicit r t O P h_r h_t hP
  cases hPcolor : c P with
  | Red =>
      rfl
  | Blue =>
      cases hAcolor : c A with
      | Blue =>
          exact False.elim (h_blue P A hPA ⟨hPcolor, hAcolor⟩)
      | Red =>
          cases hBcolor : c B with
          | Blue =>
              exact False.elim (h_blue P B hPB ⟨hPcolor, hBcolor⟩)
          | Red =>
              exact False.elim (h_alt A B hA hB hAB (by rw [hAcolor, hBcolor]))

/-
A regular t-rhombus is a configuration of four points {A, B, C, D} such that {A, B, C} and {B, C, D} are equilateral triangles of side length t.
-/
def regular_t_rhombus (t : ℝ) (A B C D : Point) : Prop :=
  dist A B = t ∧ dist B C = t ∧ dist C A = t ∧
  dist B D = t ∧ dist D C = t ∧ dist C B = t ∧
  dist A D = t * Real.sqrt 3

/-
If no red regular t-rhombus exists, then the circles around C and D form a complementary pair.
-/
lemma lemma3_step1 (c : Point → Color) (t : ℝ)
  (h_blue : ∀ A B : Point, dist A B = t → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_t : t > 0)
  (A B C D : Point)
  (h_rhombus : regular_t_rhombus t A C D B)
  (hA : c A = Color.Blue)
  (hB : c B = Color.Blue)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red) :
  complementary_pair c C D t := by
  rcases h_rhombus with ⟨hAC, hCD, hDA, hCB, hBD, hDC, hAB⟩
  have _ : t > 0 := h_t
  have dist_of_sub_eq {P Q R S : Point} {d : ℝ}
      (hsub : P - Q = R - S) (hd : dist R S = d) :
      dist P Q = d := by
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact hd
  have forward :
      ∀ X : Point, dist X C = t → c X = Color.Red →
        c (X + (D - C)) = Color.Blue := by
    intro X hXC hX_red
    let Y : Point := X + (D - C)
    let PA : Point := X + (A - C)
    let PB : Point := X + (B - C)
    have hPA_red : c PA = Color.Red := by
      have hdist : dist PA A = t := by
        exact dist_of_sub_eq (P := PA) (Q := A) (R := X) (S := C)
          (by
            ext i
            simp [PA]
            ring) hXC
      cases hPA_color : c PA with
      | Red => rfl
      | Blue =>
          exfalso
          exact h_blue PA A hdist ⟨hPA_color, hA⟩
    have hPB_red : c PB = Color.Red := by
      have hdist : dist PB B = t := by
        exact dist_of_sub_eq (P := PB) (Q := B) (R := X) (S := C)
          (by
            ext i
            simp [PB]
            ring) hXC
      cases hPB_color : c PB with
      | Red => rfl
      | Blue =>
          exfalso
          exact h_blue PB B hdist ⟨hPB_color, hB⟩
    have h_regular : regular_t_rhombus t PA X Y PB := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact dist_of_sub_eq (P := PA) (Q := X) (R := A) (S := C)
          (by
            ext i
            simp [PA]) hAC
      · exact dist_of_sub_eq (P := X) (Q := Y) (R := C) (S := D)
          (by
            ext i
            simp [Y]) hCD
      · exact dist_of_sub_eq (P := Y) (Q := PA) (R := D) (S := A)
          (by
            ext i
            simp [Y, PA]) hDA
      · exact dist_of_sub_eq (P := X) (Q := PB) (R := C) (S := B)
          (by
            ext i
            simp [PB]) hCB
      · exact dist_of_sub_eq (P := PB) (Q := Y) (R := B) (S := D)
          (by
            ext i
            simp [PB, Y]) hBD
      · exact dist_of_sub_eq (P := Y) (Q := X) (R := D) (S := C)
          (by
            ext i
            simp [Y]) hDC
      · exact dist_of_sub_eq (P := PA) (Q := PB) (R := A) (S := B)
          (by
            ext i
            simp [PA, PB]) hAB
    cases hY_color : c Y with
    | Red =>
        exfalso
        exact h_no_red_rhombus
          ⟨PA, X, Y, PB, h_regular, hPA_red, hX_red, hY_color, hPB_red⟩
    | Blue => rfl
  constructor
  · exact forward
  · intro Y hYD hY_red
    let X : Point := Y - (D - C)
    have hXC : dist X C = t := by
      exact dist_of_sub_eq (P := X) (Q := C) (R := Y) (S := D)
        (by
          ext i
          simp [X]
          ring) hYD
    cases hX_color : c X with
    | Red =>
        exfalso
        have hY_blue : c (X + (D - C)) = Color.Blue := forward X hXC hX_color
        have hXY : X + (D - C) = Y := by
          ext i
          simp [X]
        rw [hXY, hY_red] at hY_blue
        contradiction
    | Blue => rfl

/-
Diametrically opposite points on a t-alternating circle of radius t have different colors.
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

lemma lemma3_step3 (c : Point → Color) (O : Point) (t : ℝ)
  (h_alt : t_alternating c O t t)
  (h_t : t > 0) :
  ∀ P : Point, dist P O = t → c P ≠ c (2 • O - P) := by
  have _ht_pos : 0 < t := h_t
  intro P hP
  let v : Point := P - O
  let w : Point := rotate90 v
  let P1 : Point := O + ((1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w)
  let P2 : Point := O + ((-1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w)
  have hnorm_v : ‖v‖ = t := by
    simpa [v, dist_eq_norm] using hP
  have hcombo_plus : ‖(1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt]
    · ring
    · norm_num
  have hcombo_minus : ‖(1 / 2 : ℝ) • v - (Real.sqrt 3 / 2) • w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt]
    · ring
    · norm_num
  have hP1O : dist P1 O = t := by
    rw [dist_eq_norm]
    have hdiff : P1 - O = (1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w := by
      ext i
      simp [P1]
    rw [hdiff, hcombo_plus, hnorm_v]
  have hP2O : dist P2 O = t := by
    rw [dist_eq_norm]
    have hdiff : P2 - O = (-1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w := by
      ext i
      simp [P2]
    rw [hdiff]
    have hneg : (-1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w =
        -((1 / 2 : ℝ) • v - (Real.sqrt 3 / 2) • w) := by
      ext i
      simp
      ring
    rw [hneg, norm_neg, hcombo_minus, hnorm_v]
  have hantiO : dist (2 • O - P) O = t := by
    rw [dist_eq_norm]
    have hdiff : 2 • O - P - O = O - P := by
      ext i
      simp
      ring
    rw [hdiff]
    rw [← dist_eq_norm, dist_comm, hP]
  have hPP1 : dist P P1 = t := by
    rw [dist_eq_norm]
    have hdiff : P - P1 = (1 / 2 : ℝ) • v - (Real.sqrt 3 / 2) • w := by
      ext i
      simp [P1, v]
      ring
    rw [hdiff, hcombo_minus, hnorm_v]
  have hP1P2 : dist P1 P2 = t := by
    rw [dist_eq_norm]
    have hdiff : P1 - P2 = v := by
      ext i
      simp [P1, P2]
      ring
    rw [hdiff, hnorm_v]
  have hP2anti : dist P2 (2 • O - P) = t := by
    rw [dist_eq_norm]
    have hdiff : P2 - (2 • O - P) =
        (1 / 2 : ℝ) • v + (Real.sqrt 3 / 2) • w := by
      ext i
      simp [P2, v]
      ring
    rw [hdiff, hcombo_plus, hnorm_v]
  have h01 : c P ≠ c P1 := h_alt P P1 hP hP1O hPP1
  have h12 : c P1 ≠ c P2 := h_alt P1 P2 hP1O hP2O hP1P2
  have h23 : c P2 ≠ c (2 • O - P) := h_alt P2 (2 • O - P) hP2O hantiO hP2anti
  intro hsame
  cases h0 : c P <;> cases h1 : c P1 <;> cases h2 : c P2 <;>
    simp_all

/-
If A and B are blue points at distance t*sqrt(3) and M is their common neighbor, then the circle of radius t*sqrt(3) around M is red.
-/
lemma blue_pair_implies_red_circle (c : Point → Color) (t : ℝ)
  (h_blue : ∀ A B : Point, dist A B = t → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_t : t > 0)
  (A B M : Point)
  (h_dist : dist A B = t * Real.sqrt 3)
  (hA : c A = Color.Blue)
  (hB : c B = Color.Blue)
  (hM_A : dist M A = t)
  (hM_B : dist M B = t)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red) :
  ∀ P : Point, dist P M = t * Real.sqrt 3 → c P = Color.Red := by
  let N : Point := A + B - M
  let u : Point := A - M
  let v : Point := B - M
  have ht_nonneg : 0 ≤ t := le_of_lt h_t
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have hu_norm : ‖u‖ = t := by
    change ‖A - M‖ = t
    simpa [dist_comm, dist_eq_norm] using hM_A
  have hv_norm : ‖v‖ = t := by
    change ‖B - M‖ = t
    simpa [dist_comm, dist_eq_norm] using hM_B
  have huv_dist : ‖u - v‖ = t * Real.sqrt 3 := by
    change ‖(A - M) - (B - M)‖ = t * Real.sqrt 3
    have hdiff : A - M - (B - M) = A - B := by
      ext i
      simp
    rw [hdiff, ← dist_eq_norm]
    exact h_dist
  have hinner : inner ℝ u v = -(t ^ 2) / 2 := by
    have hsq : ‖u - v‖ ^ 2 = (t * Real.sqrt 3) ^ 2 := by
      exact congrArg (fun x : ℝ => x^2) huv_dist
    rw [norm_sub_sq_real, hu_norm, hv_norm] at hsq
    rw [mul_pow, hsqrt3_sq] at hsq
    ring_nf at hsq ⊢
    linarith
  have huv_add_norm : ‖u + v‖ = t := by
    have hsq : ‖u + v‖ ^ 2 = t ^ 2 := by
      rw [norm_add_sq_real, hu_norm, hv_norm, hinner]
      ring
    have habs := (sq_eq_sq_iff_abs_eq_abs ‖u + v‖ t).mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ht_nonneg] at habs
  have hMN : dist M N = t := by
    rw [dist_eq_norm]
    have hdiff : M - N = -(u + v) := by
      ext i
      simp [N, u, v]
      ring
    rw [hdiff, norm_neg, huv_add_norm]
  have hNM : dist N M = t := by
    simpa [dist_comm] using hMN
  have hNA : dist N A = t := by
    rw [dist_eq_norm]
    have hdiff : N - A = v := by
      ext i
      simp [N, v]
      ring
    rw [hdiff, hv_norm]
  have hBN : dist B N = t := by
    rw [dist_eq_norm]
    have hdiff : B - N = -u := by
      ext i
      simp [N, u]
      ring
    rw [hdiff, norm_neg, hu_norm]
  have h_rhombus : regular_t_rhombus t A M N B := by
    exact ⟨by simpa [dist_comm] using hM_A, hMN, hNA, hM_B, hBN, hNM, h_dist⟩
  have hpair := lemma3_step1 c t h_blue h_t A B M N h_rhombus hA hB h_no_red_rhombus
  have halt : t_alternating c M t t := by
    exact (lemma1 c t t M N h_blue hpair (by linarith)).1
  have hred := lemma2 c t t M h_blue halt (by linarith) ht_nonneg
  have hradius : (Real.sqrt (4 * t ^ 2 - t ^ 2) + t * Real.sqrt 3) / 2 = t * Real.sqrt 3 := by
    have hrad : 4 * t ^ 2 - t ^ 2 = (t * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, hsqrt3_sq]
      ring
    rw [hrad, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    ring
  intro P hP
  exact hred P (by simpa [hradius] using hP)

/-
A circle of radius R contains a chord of length d for any 0 <= d <= 2R.
-/
lemma circle_has_chord (R d : ℝ) (O : Point)
  (h_R : R > 0)
  (h_d : 0 ≤ d ∧ d ≤ 2 * R) :
  ∃ X Y : Point, dist X O = R ∧ dist Y O = R ∧ dist X Y = d := by
  let h : ℝ := Real.sqrt (R^2 - (d / 2) ^ 2)
  let u : Point := WithLp.toLp 2 ![d / 2, h]
  let v : Point := WithLp.toLp 2 ![-d / 2, h]
  refine ⟨O + u, O + v, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have hdiff : O + u - O = u := by
      ext i
      simp
    rw [hdiff]
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, u, h]
    have hrad_nonneg : 0 ≤ R^2 - (d / 2) ^ 2 := by
      nlinarith [h_d.1, h_d.2, h_R]
    rw [Real.sq_sqrt hrad_nonneg]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt h_R)]
  · rw [dist_eq_norm]
    have hdiff : O + v - O = v := by
      ext i
      simp
    rw [hdiff]
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, v, h]
    have hrad_nonneg : 0 ≤ R^2 - (d / 2) ^ 2 := by
      nlinarith [h_d.1, h_d.2, h_R]
    rw [Real.sq_sqrt hrad_nonneg]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt h_R)]
  · rw [dist_eq_norm]
    have hdiff : O + u - (O + v) = u - v := by
      ext i
      simp
    rw [hdiff]
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, u, v, h]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h_d.1]

/-
If dist(O, P) = 2t, there exist P1, P2, P3 such that P1, P2 are at distance t*sqrt(3) from O and t from P, P3 is at distance t from O and P, and {P1, P, P3, P2} form a regular t-rhombus.
-/
lemma lemma3_case2_geom_corrected (t : ℝ) (O P : Point)
  (h_t : t > 0)
  (h_dist : dist O P = 2 * t) :
  ∃ P1 P2 P3 : Point,
    dist P1 O = t * Real.sqrt 3 ∧ dist P1 P = t ∧
    dist P2 O = t * Real.sqrt 3 ∧ dist P2 P = t ∧
    dist P3 O = t ∧ dist P3 P = t ∧
    regular_t_rhombus t P1 P P3 P2 := by
  have _ht_pos : 0 < t := h_t
  let v : Point := P - O
  let w : Point := rotate90 v
  let P1 : Point := O + ((3 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w)
  let P2 : Point := O + ((3 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w)
  let P3 : Point := O + ((1 / 2 : ℝ) • v)
  have hnorm_v : ‖v‖ = 2 * t := by
    rw [← h_dist, dist_comm, dist_eq_norm]
  have hsmall_plus :
      ‖(-1 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w‖ = ‖(1 / 2 : ℝ) • v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt]
    · simp [sq_abs]
      ring
    · norm_num
  have hsmall_minus :
      ‖(-1 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w‖ = ‖(1 / 2 : ℝ) • v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt]
    · simp [sq_abs]
      ring
    · norm_num
  have hlarge_plus :
      ‖(3 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w‖ = ‖(Real.sqrt 3 / 2) • v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt]
    · simp [sq_abs]
      ring
    · norm_num
  have hlarge_minus :
      ‖(3 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w‖ = ‖(Real.sqrt 3 / 2) • v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt]
    · simp [sq_abs]
      ring
    · norm_num
  have hhalf_norm : ‖(1 / 2 : ℝ) • v‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_v]
    ring
  have hlarge_norm : ‖(Real.sqrt 3 / 2) • v‖ = t * Real.sqrt 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_v]
    ring
  have hsqrt_w_norm : ‖(Real.sqrt 3 / 2) • w‖ = t * Real.sqrt 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), rotate90_norm, hnorm_v]
    ring
  refine ⟨P1, P2, P3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have hdiff : P1 - O = (3 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w := by
      ext i
      simp [P1]
    rw [hdiff, hlarge_plus, hlarge_norm]
  · rw [dist_eq_norm]
    have hdiff : P1 - P = (-1 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w := by
      ext i
      simp [P1, v]
      ring
    rw [hdiff, hsmall_plus, hhalf_norm]
  · rw [dist_eq_norm]
    have hdiff : P2 - O = (3 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w := by
      ext i
      simp [P2]
    rw [hdiff, hlarge_minus, hlarge_norm]
  · rw [dist_eq_norm]
    have hdiff : P2 - P = (-1 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w := by
      ext i
      simp [P2, v]
      ring
    rw [hdiff, hsmall_minus, hhalf_norm]
  · rw [dist_eq_norm]
    have hdiff : P3 - O = (1 / 2 : ℝ) • v := by
      ext i
      simp [P3]
    rw [hdiff, hhalf_norm]
  · rw [dist_eq_norm]
    have hdiff : P3 - P = (-1 / 2 : ℝ) • v := by
      ext i
      simp [P3, v]
      ring
    rw [hdiff]
    have hneg : (-1 / 2 : ℝ) • v = -((1 / 2 : ℝ) • v) := by
      ext i
      simp
      ring
    rw [hneg, norm_neg, hhalf_norm]
  · constructor
    · rw [dist_eq_norm]
      have hdiff : P1 - P = (-1 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w := by
        ext i
        simp [P1, v]
        ring
      rw [hdiff, hsmall_plus, hhalf_norm]
    constructor
    · rw [dist_eq_norm]
      have hdiff : P - P3 = (1 / 2 : ℝ) • v := by
        ext i
        simp [P3, v]
        ring
      rw [hdiff, hhalf_norm]
    constructor
    · rw [dist_eq_norm]
      have hdiff : P3 - P1 = (-1 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w := by
        ext i
        simp [P1, P3]
        ring
      rw [hdiff, hsmall_minus, hhalf_norm]
    constructor
    · rw [dist_eq_norm]
      have hdiff : P - P2 = (1 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w := by
        ext i
        simp [P2, v]
        ring
      have hnorm : ‖(1 / 4 : ℝ) • v + (Real.sqrt 3 / 4) • w‖ = ‖(1 / 2 : ℝ) • v‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [w, rotate90, Fin.sum_univ_two]
        ring_nf
        rw [Real.sq_sqrt]
        · simp [sq_abs]
          ring
        · norm_num
      rw [hdiff, hnorm, hhalf_norm]
    constructor
    · rw [dist_eq_norm]
      have hdiff : P2 - P3 = (1 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w := by
        ext i
        simp [P2, P3]
        ring
      have hnorm : ‖(1 / 4 : ℝ) • v - (Real.sqrt 3 / 4) • w‖ = ‖(1 / 2 : ℝ) • v‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [w, rotate90, Fin.sum_univ_two]
        ring_nf
        rw [Real.sq_sqrt]
        · simp [sq_abs]
          ring
        · norm_num
      rw [hdiff, hnorm, hhalf_norm]
    constructor
    · rw [dist_eq_norm]
      have hdiff : P3 - P = (-1 / 2 : ℝ) • v := by
        ext i
        simp [P3, v]
        ring
      rw [hdiff]
      have hneg : (-1 / 2 : ℝ) • v = -((1 / 2 : ℝ) • v) := by
        ext i
        simp
        ring
      rw [hneg, norm_neg, hhalf_norm]
    · rw [dist_eq_norm]
      have hdiff : P1 - P2 = (Real.sqrt 3 / 2) • w := by
        ext i
        simp [P1, P2]
        ring
      rw [hdiff, hsqrt_w_norm]

/-
Helper lemma for Case 1: Contradiction from alternating circle and red circles.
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

lemma lemma3_case1_helper (c : Point → Color) (t : ℝ)
  (h_t : t > 0)
  (C E N : Point)
  (h_sym : N = 2 • C - E)
  (h_dist_NC : dist N C = t * Real.sqrt 3)
  (h_gamma_N_red : ∀ P, dist P N = t * Real.sqrt 3 → c P = Color.Red)
  (h_gamma_E_red : ∀ P, dist P E = t * Real.sqrt 3 → c P = Color.Red)
  (h_gamma_C_alt : t_alternating c C t t) :
  False := by
  let v : Point := N - C
  let w : Point := rotate90 v
  let X : Point := C + ((1 / 6 : ℝ) • v + (Real.sqrt 11 / 6) • w)
  let Y : Point := 2 • C - X
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have hsqrt11_sq : (Real.sqrt 11) ^ 2 = (11 : ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have hnorm_v : ‖v‖ = t * Real.sqrt 3 := by
    simpa [v, dist_eq_norm] using h_dist_NC
  have hsum_nonneg : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = (t * Real.sqrt 3) ^ 2 := by
    have hsq := congrArg (fun x : ℝ => x^2) hnorm_v
    rw [EuclideanSpace.norm_eq] at hsq
    simp [Fin.sum_univ_two] at hsq
    rw [Real.sq_sqrt hsum_nonneg] at hsq
    exact hsq
  have ht_nonneg : 0 ≤ t := le_of_lt h_t
  have hX_C : dist X C = t := by
    rw [dist_eq_norm]
    have hdiff : X - C = (1 / 6 : ℝ) • v + (Real.sqrt 11 / 6) • w := by
      ext i
      simp [X]
    rw [hdiff]
    rw [EuclideanSpace.norm_eq]
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [hsqrt11_sq]
    ring_nf
    rw [show v 0 ^ 2 * (1 / 3) + v 1 ^ 2 * (1 / 3) = (t : ℝ) ^ 2 by
      nlinarith [hv_sq, hsqrt3_sq]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hX_N : dist X N = t * Real.sqrt 3 := by
    rw [dist_eq_norm]
    have hdiff : X - N = (-5 / 6 : ℝ) • v + (Real.sqrt 11 / 6) • w := by
      ext i
      simp [X, v]
      ring
    rw [hdiff]
    rw [EuclideanSpace.norm_eq]
    simp [w, rotate90, Fin.sum_univ_two]
    ring_nf
    rw [hsqrt11_sq]
    ring_nf
    rw [hv_sq]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hE : E = 2 • C - N := by
    ext i
    have hi := congrArg (fun P : Point => P i) h_sym
    simp at hi ⊢
    linarith
  have hY_E : dist Y E = t * Real.sqrt 3 := by
    rw [hE]
    have hdist : dist Y (2 • C - N) = dist X N := by
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : Y - (2 • C - N) = -(X - N) := by
        ext i
        simp [Y]
      rw [hdiff, norm_neg]
    rw [hdist, hX_N]
  have hX_red : c X = Color.Red := h_gamma_N_red X hX_N
  have hY_red : c Y = Color.Red := h_gamma_E_red Y hY_E
  have hdiff := lemma3_step3 c C t h_gamma_C_alt h_t X hX_C
  exact hdiff (by simpa [Y] using hX_red.trans hY_red.symm)

/-
Any two subsets of {0, 1, 2} with size at least 2 must have a non-empty intersection.
-/
def regular_triangle_side_1 (p : Fin 3 → Point) : Prop :=
  dist (p 0) (p 1) = 1 ∧ dist (p 1) (p 2) = 1 ∧ dist (p 2) (p 0) = 1

/-
Given two pairs of points with the same distance, there exists an isometry mapping the first pair to the second.
-/
lemma exists_isometry_mapping_pair (A B P Q : Point)
  (h_dist : dist A B = dist P Q) :
  ∃ f : Point ≃ᵃⁱ[ℝ] Point, f A = P ∧ f B = Q := by
  by_cases hAB : A = B
  · have hPQ : P = Q := by
      apply dist_eq_zero.mp
      rw [← h_dist, hAB, dist_self]
    let f : Point ≃ᵃⁱ[ℝ] Point := AffineIsometryEquiv.constVAdd ℝ Point (P - A)
    refine ⟨f, ?_, ?_⟩
    · ext i
      simp [f]
    · subst B
      subst Q
      ext i
      simp [f]
  · let u : Point := B - A
    let v : Point := Q - P
    have hu_ne : u ≠ 0 := by
      dsimp [u]
      exact sub_ne_zero.mpr (Ne.symm hAB)
    have hnorm : ‖u‖ = ‖v‖ := by
      dsimp [u, v]
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm B A, dist_comm Q P]
      exact h_dist
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hv_pos : 0 < ‖v‖ := by
      rwa [← hnorm]
    have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
    let u0 : Point := (‖u‖)⁻¹ • u
    let v0 : Point := (‖v‖)⁻¹ • v
    have hu0_norm : ‖u0‖ = 1 := by
      dsimp [u0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
      field_simp [ne_of_gt hu_pos]
    have hv0_norm : ‖v0‖ = 1 := by
      dsimp [v0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
      field_simp [ne_of_gt hv_pos]
    let basisSeedU : Fin 2 → Point := fun i => if i = 0 then u0 else 0
    let basisSeedV : Fin 2 → Point := fun i => if i = 0 then v0 else 0
    have hfin : Module.finrank ℝ Point = Fintype.card (Fin 2) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    have honU : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict basisSeedU) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : (i : Fin 2) = 0 := Set.mem_singleton_iff.mp i.2
      have hj : (j : Fin 2) = 0 := Set.mem_singleton_iff.mp j.2
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst j
      simp [Set.domRestrict, basisSeedU, hi, hu0_norm, inner_self_eq_norm_sq_to_K]
    have honV : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict basisSeedV) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : (i : Fin 2) = 0 := Set.mem_singleton_iff.mp i.2
      have hj : (j : Fin 2) = 0 := Set.mem_singleton_iff.mp j.2
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst j
      simp [Set.domRestrict, basisSeedV, hi, hv0_norm, inner_self_eq_norm_sq_to_K]
    obtain ⟨bU, hbU⟩ :=
      Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (𝕜 := ℝ) (E := Point) (ι := Fin 2) hfin
        (s := ({0} : Set (Fin 2))) (v := basisSeedU) honU
    obtain ⟨bV, hbV⟩ :=
      Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (𝕜 := ℝ) (E := Point) (ι := Fin 2) hfin
        (s := ({0} : Set (Fin 2))) (v := basisSeedV) honV
    let L : Point ≃ₗᵢ[ℝ] Point := bU.equiv bV (Equiv.refl (Fin 2))
    have hbU0 : bU 0 = u0 := by simpa [basisSeedU] using hbU 0 (by simp)
    have hbV0 : bV 0 = v0 := by simpa [basisSeedV] using hbV 0 (by simp)
    have hL_u0 : L u0 = v0 := by
      calc
        L u0 = L (bU 0) := by rw [hbU0]
        _ = bV 0 := by
          simp [L]
        _ = v0 := hbV0
    have hu_decomp : u = ‖u‖ • u0 := by
      dsimp [u0]
      rw [smul_smul]
      have hcoeff : ‖u‖ * ‖u‖⁻¹ = 1 := by
        field_simp [ne_of_gt hu_pos]
      rw [hcoeff, one_smul]
    have hv_decomp : v = ‖v‖ • v0 := by
      dsimp [v0]
      rw [smul_smul]
      have hcoeff : ‖v‖ * ‖v‖⁻¹ = 1 := by
        field_simp [ne_of_gt hv_pos]
      rw [hcoeff, one_smul]
    have hL_u : L u = v := by
      calc
        L u = L (‖u‖ • u0) := congrArg L hu_decomp
        _ = ‖u‖ • L u0 := by simp
        _ = ‖v‖ • v0 := by rw [hL_u0, hnorm]
        _ = v := hv_decomp.symm
    let f : Point ≃ᵃⁱ[ℝ] Point :=
      (((AffineIsometryEquiv.vaddConst ℝ A).symm).trans L.toAffineIsometryEquiv).trans
        (AffineIsometryEquiv.vaddConst ℝ P)
    refine ⟨f, ?_, ?_⟩
    · ext i
      simp [f]
    · ext i
      simp [f, u, v, hL_u]

/-
Given a configuration of 4 points and a target pair of points P, Q with the same distance as two points in the configuration, we can find a congruent configuration that maps those two points to P and Q.
-/
lemma exists_congruent_embedding (cfg : Fin 4 → Point) (i j : Fin 4) (P Q : Point)
  (h_dist : dist (cfg i) (cfg j) = dist P Q) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ cfg' i = P ∧ cfg' j = Q := by
  obtain ⟨f, hfi, hfj⟩ := exists_isometry_mapping_pair (cfg i) (cfg j) P Q h_dist
  refine ⟨fun k => f (cfg k), ?_, hfi, hfj⟩
  intro k l
  exact (f.isometry.dist_eq (cfg k) (cfg l)).symm

/-
Given two regular unit triangles R and S, and a coloring with no two blue points at distance 1, there exists an index i such that both R_i and S_i are red.
-/
lemma lemma4_pigeonhole (c : Point → Color) (R S : Fin 3 → Point)
  (hR : ∀ i j : Fin 3, i ≠ j → dist (R i) (R j) = 1)
  (hS : ∀ i j : Fin 3, i ≠ j → dist (S i) (S j) = 1)
  (h_blue : ∀ x y : Point, dist x y = 1 → ¬ (c x = Color.Blue ∧ c y = Color.Blue)) :
  ∃ i : Fin 3, c (R i) = Color.Red ∧ c (S i) = Color.Red := by
  have hR01 : ¬ (c (R 0) = Color.Blue ∧ c (R 1) = Color.Blue) :=
    h_blue (R 0) (R 1) (hR 0 1 (by decide))
  have hR02 : ¬ (c (R 0) = Color.Blue ∧ c (R 2) = Color.Blue) :=
    h_blue (R 0) (R 2) (hR 0 2 (by decide))
  have hR12 : ¬ (c (R 1) = Color.Blue ∧ c (R 2) = Color.Blue) :=
    h_blue (R 1) (R 2) (hR 1 2 (by decide))
  have hS01 : ¬ (c (S 0) = Color.Blue ∧ c (S 1) = Color.Blue) :=
    h_blue (S 0) (S 1) (hS 0 1 (by decide))
  have hS02 : ¬ (c (S 0) = Color.Blue ∧ c (S 2) = Color.Blue) :=
    h_blue (S 0) (S 2) (hS 0 2 (by decide))
  have hS12 : ¬ (c (S 1) = Color.Blue ∧ c (S 2) = Color.Blue) :=
    h_blue (S 1) (S 2) (hS 1 2 (by decide))
  have hRtwo :
      (c (R 0) = Color.Red ∧ c (R 1) = Color.Red) ∨
      (c (R 0) = Color.Red ∧ c (R 2) = Color.Red) ∨
      (c (R 1) = Color.Red ∧ c (R 2) = Color.Red) := by
    cases h0 : c (R 0) <;> cases h1 : c (R 1) <;> cases h2 : c (R 2) <;> simp_all
  have hStwo :
      (c (S 0) = Color.Red ∧ c (S 1) = Color.Red) ∨
      (c (S 0) = Color.Red ∧ c (S 2) = Color.Red) ∨
      (c (S 1) = Color.Red ∧ c (S 2) = Color.Red) := by
    cases h0 : c (S 0) <;> cases h1 : c (S 1) <;> cases h2 : c (S 2) <;> simp_all
  rcases hRtwo with hRred | hRred | hRred <;>
    rcases hStwo with hSred | hSred | hSred <;> aesop

/-
Given a family of configurations where two points are always red and the others form regular triangles, there is a configuration where all points are red.
-/
lemma lemma4_helper (c : Point → Color) (cfgk : Fin 3 → Fin 4 → Point) (i j : Fin 4)
  (h_neq : i ≠ j)
  (h_red_i : ∀ k, c (cfgk k i) = Color.Red)
  (h_red_j : ∀ k, c (cfgk k j) = Color.Red)
  (h_triangle : ∀ m, regular_triangle_side_1 (fun k => cfgk k m))
  (h_blue : ∀ x y : Point, dist x y = 1 → ¬ (c x = Color.Blue ∧ c y = Color.Blue)) :
  ∃ k, ∀ m, c (cfgk k m) = Color.Red := by
  have htri_dist (m : Fin 4) : ∀ a b : Fin 3, a ≠ b → dist (cfgk a m) (cfgk b m) = 1 := by
    intro a b hab
    rcases h_triangle m with ⟨h01, h12, h20⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact h01
    · rw [dist_comm]
      exact h20
    · rw [dist_comm]
      exact h01
    · exact h12
    · exact h20
    · rw [dist_comm]
      exact h12
  have hcomplete (m n : Fin 4) (hcover : ∀ x : Fin 4, x = i ∨ x = j ∨ x = m ∨ x = n) :
      ∃ k, ∀ x, c (cfgk k x) = Color.Red := by
    obtain ⟨k, hkm, hkn⟩ :=
      lemma4_pigeonhole c (fun k => cfgk k m) (fun k => cfgk k n)
        (htri_dist m) (htri_dist n) h_blue
    refine ⟨k, ?_⟩
    intro x
    rcases hcover x with rfl | rfl | rfl | rfl
    · exact h_red_i k
    · exact h_red_j k
    · exact hkm
    · exact hkn
  fin_cases i <;> fin_cases j <;> simp at h_neq
  · exact hcomplete 2 3 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 1 3 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 1 2 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 2 3 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 0 3 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 0 2 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 1 3 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 0 3 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 0 1 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 1 2 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 0 2 (by intro x; fin_cases x <;> simp)
  · exact hcomplete 0 1 (by intro x; fin_cases x <;> simp)

/-
Let $\{A, B, C, D\}$ be a configuration having two points with distance $a$. Given any coloring without blue points of distance $1$, if there exists a red configuration $\{P_{1}, P_{2}, P_{3}, Q_{1}, Q_{2}, Q_{3}\}$ such that $\{P_{1}, P_{2}, P_{3}\}$ is a regular triangle with unit side and $\{Q_{1}, Q_{2}, Q_{3}\}$ arises from $\{P_{1}, P_{2}, P_{3}\}$ by a translation by distance $a$, then we can find a red configuration congruent to $\{A, B, C, D\}$.
-/
lemma lemma4 (c : Point → Color) (a : ℝ) (cfg : Fin 4 → Point)
  (h_blue : ∀ x y : Point, dist x y = 1 → ¬ (c x = Color.Blue ∧ c y = Color.Blue))
  (h_dist_a : ∃ i j, i ≠ j ∧ dist (cfg i) (cfg j) = a)
  (h_exists_red : ∃ (p q : Fin 3 → Point),
    regular_triangle_side_1 p ∧
    (∃ v : Point, ‖v‖ = a ∧ ∀ i, q i = p i + v) ∧
    (∀ i, c (p i) = Color.Red) ∧
    (∀ i, c (q i) = Color.Red)) :
  ∃ cfg' : Fin 4 → Point, DistanceCongruent cfg cfg' ∧ ∀ i, c (cfg' i) = Color.Red := by
  rcases h_dist_a with ⟨i, j, hij, hdist⟩
  rcases h_exists_red with ⟨p, q, hp_tri, ⟨v, hvnorm, hq⟩, hp_red, hq_red⟩
  have hpq0 : dist (p 0) (q 0) = a := by
    rw [hq 0, dist_eq_norm]
    have hdiff : p 0 - (p 0 + v) = -v := by
      ext r
      simp
    rw [hdiff, norm_neg, hvnorm]
  have hdist_pair : dist (cfg i) (cfg j) = dist (p 0) (q 0) := hdist.trans hpq0.symm
  obtain ⟨f, hfi, hfj⟩ := exists_isometry_mapping_pair (cfg i) (cfg j) (p 0) (q 0) hdist_pair
  let cfgk : Fin 3 → Fin 4 → Point := fun k m => f (cfg m) + (p k - p 0)
  have hcfgk_i : ∀ k, cfgk k i = p k := by
    intro k
    ext r
    simp [cfgk, hfi]
  have hcfgk_j : ∀ k, cfgk k j = q k := by
    intro k
    ext r
    simp [cfgk, hfj, hq 0, hq k]
    ring
  have htriangle : ∀ m, regular_triangle_side_1 (fun k => cfgk k m) := by
    intro m
    rcases hp_tri with ⟨hp01, hp12, hp20⟩
    have hdist_translate : ∀ k l : Fin 3, dist (cfgk k m) (cfgk l m) = dist (p k) (p l) := by
      intro k l
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext r
      simp [cfgk]
    exact ⟨by rw [hdist_translate, hp01],
      by rw [hdist_translate, hp12],
      by rw [hdist_translate, hp20]⟩
  obtain ⟨k, hk_red⟩ :=
    lemma4_helper c cfgk i j hij
      (by intro k; rw [hcfgk_i k]; exact hp_red k)
      (by intro k; rw [hcfgk_j k]; exact hq_red k)
      htriangle h_blue
  refine ⟨cfgk k, ?_, hk_red⟩
  unfold DistanceCongruent
  intro m n
  have htrans :
      dist (f (cfg m) + (p k - p 0)) (f (cfg n) + (p k - p 0)) =
        dist (f (cfg m)) (f (cfg n)) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ext r
    simp
  dsimp [cfgk]
  rw [htrans, f.dist_map]

/-
Under the given conditions, G must be Blue.
-/
lemma lemma_G_blue (t : ℝ) (h_t : t > 0)
  (c : Point → Color)
  (h_blue_t : ∀ x y : Point, dist x y = t → ¬ (c x = Color.Blue ∧ c y = Color.Blue))
  (h_no_red_rhombus : ¬ ∃ P Q R S, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (A C E F G K_G : Point)
  (hA : A = (0 : Point))
  (hC : C = ![0.5 * t, t * Real.sqrt 3 / 2])
  (hE : E = ![-0.5 * t, t * Real.sqrt 3 / 2])
  (hF : F = ![-1 * t, 0])
  (hG : G = ![-1.5 * t, t * Real.sqrt 3 / 2])
  (hK_G : K_G = ![-1 * t, t * Real.sqrt 3])
  (hA_blue : c A = Color.Blue)
  (h_dist_C_red : ∀ X, dist X C = t * Real.sqrt 3 → c X = Color.Red) :
  c G = Color.Blue := by
  cases hG_color : c G with
  | Blue => rfl
  | Red =>
      exfalso
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      have ht_nonneg : 0 ≤ t := le_of_lt h_t
      have hAE : dist A E = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hA, hE]
        ring_nf
        rw [hsqrt3_sq]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hAF : dist A F = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hA, hF]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hKGC : dist K_G C = t * Real.sqrt 3 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hK_G, hC]
        ring_nf
        rw [hsqrt3_sq]
        ring_nf
        rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      have hE_red : c E = Color.Red := by
        cases hE_color : c E with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t A E hAE ⟨hA_blue, hE_color⟩)
      have hF_red : c F = Color.Red := by
        cases hF_color : c F with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t A F hAF ⟨hA_blue, hF_color⟩)
      have hKG_red : c K_G = Color.Red := h_dist_C_red K_G hKGC
      have h_rhombus : regular_t_rhombus t F E G K_G := by
        unfold regular_t_rhombus
        constructor
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hF, hE]
          ring_nf
          rw [hsqrt3_sq]
          ring_nf
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
        constructor
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hE, hG]
          ring_nf
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
        constructor
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hG, hF]
          ring_nf
          rw [hsqrt3_sq]
          ring_nf
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
        constructor
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hE, hK_G]
          ring_nf
          rw [hsqrt3_sq]
          ring_nf
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
        constructor
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hK_G, hG]
          ring_nf
          rw [hsqrt3_sq]
          ring_nf
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
        constructor
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hG, hE]
          ring_nf
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
        · rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, hF, hK_G]
          ring_nf
          rw [hsqrt3_sq]
          ring_nf
          rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      exact h_no_red_rhombus ⟨F, E, G, K_G, h_rhombus, hF_red, hE_red, hG_color, hKG_red⟩

/-
The points O, L, M1, N form a regular t-rhombus.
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

lemma lemma_rhombus_OLM1N_aux (t : ℝ) (h_t : t > 0)
  (O L M1 N : Point)
  (hO : O = ![0.5 * t, 1.5 * t * Real.sqrt 3])
  (hL : L = ![1.5 * t, 1.5 * t * Real.sqrt 3])
  (hM1 : M1 = ![1 * t, t * Real.sqrt 3])
  (hN : N = ![2 * t, t * Real.sqrt 3]) :
  regular_t_rhombus t O L M1 N := by
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have ht_nonneg : 0 ≤ t := le_of_lt h_t
  unfold regular_t_rhombus
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hO, hL]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hL, hM1]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hM1, hO]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hL, hN]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hN, hM1]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hM1, hL]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hO, hN]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-
Under the given conditions, L must be Blue.
-/
lemma lemma_L_blue (t : ℝ) (h_t : t > 0)
  (c : Point → Color)
  (h_blue_t : ∀ x y : Point, dist x y = t → ¬ (c x = Color.Blue ∧ c y = Color.Blue))
  (h_no_red_rhombus : ¬ ∃ P Q R S, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (B C L M1 N O : Point)
  (hB : B = ![1.5 * t, t * Real.sqrt 3 / 2])
  (hC : C = ![0.5 * t, t * Real.sqrt 3 / 2])
  (hL : L = ![1.5 * t, 1.5 * t * Real.sqrt 3])
  (hM1 : M1 = ![1 * t, t * Real.sqrt 3])
  (hN : N = ![2 * t, t * Real.sqrt 3])
  (hO : O = ![0.5 * t, 1.5 * t * Real.sqrt 3])
  (hB_blue : c B = Color.Blue)
  (h_dist_C_red : ∀ X, dist X C = t * Real.sqrt 3 → c X = Color.Red) :
  c L = Color.Blue := by
  cases hL_color : c L with
  | Blue => rfl
  | Red =>
      exfalso
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      have ht_nonneg : 0 ≤ t := le_of_lt h_t
      have hBM1 : dist B M1 = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hB, hM1]
        ring_nf
        rw [hsqrt3_sq]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hBN : dist B N = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hB, hN]
        ring_nf
        rw [hsqrt3_sq]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hOC : dist O C = t * Real.sqrt 3 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hO, hC]
        ring_nf
        rw [hsqrt3_sq]
        ring_nf
        rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      have hM1_red : c M1 = Color.Red := by
        cases hM1_color : c M1 with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t B M1 hBM1 ⟨hB_blue, hM1_color⟩)
      have hN_red : c N = Color.Red := by
        cases hN_color : c N with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t B N hBN ⟨hB_blue, hN_color⟩)
      have hO_red : c O = Color.Red := h_dist_C_red O hOC
      have h_rhombus := lemma_rhombus_OLM1N_aux t h_t O L M1 N hO hL hM1 hN
      exact h_no_red_rhombus ⟨O, L, M1, N, h_rhombus, hO_red, hL_color, hM1_red, hN_red⟩

/-
The points K, N, P, K' form a regular t-rhombus.
-/
lemma lemma_rhombus_KNPK_prime_aux (t : ℝ) (h_t : t > 0)
  (P N K K_prime : Point)
  (hP : P = ![3 * t, t * Real.sqrt 3])
  (hN : N = ![2 * t, t * Real.sqrt 3])
  (hK : K = ![2.5 * t, t * Real.sqrt 3 / 2])
  (hK_prime : K_prime = ![2.5 * t, 1.5 * t * Real.sqrt 3]) :
  regular_t_rhombus t K N P K_prime := by
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have ht_nonneg : 0 ≤ t := le_of_lt h_t
  unfold regular_t_rhombus
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hK, hN]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hN, hP]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hP, hK]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hN, hK_prime]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hK_prime, hP]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hP, hN]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hK, hK_prime]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-
Under the given conditions, P must be Blue.
-/
lemma lemma_P_blue_aux (t : ℝ) (h_t : t > 0)
  (c : Point → Color)
  (h_blue_t : ∀ x y : Point, dist x y = t → ¬ (c x = Color.Blue ∧ c y = Color.Blue))
  (h_no_red_rhombus : ¬ ∃ P Q R S, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (B L N K K_prime P : Point)
  (hB : B = ![1.5 * t, t * Real.sqrt 3 / 2])
  (hL : L = ![1.5 * t, 1.5 * t * Real.sqrt 3])
  (hN : N = ![2 * t, t * Real.sqrt 3])
  (hK : K = ![2.5 * t, t * Real.sqrt 3 / 2])
  (hK_prime : K_prime = ![2.5 * t, 1.5 * t * Real.sqrt 3])
  (hP : P = ![3 * t, t * Real.sqrt 3])
  (hB_blue : c B = Color.Blue)
  (hL_blue : c L = Color.Blue) :
  c P = Color.Blue := by
  cases hP_color : c P with
  | Blue => rfl
  | Red =>
      exfalso
      have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      have ht_nonneg : 0 ≤ t := le_of_lt h_t
      have hBK : dist B K = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hB, hK]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hBN : dist B N = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hB, hN]
        ring_nf
        rw [hsqrt3_sq]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hLKp : dist L K_prime = t := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, hL, hK_prime]
        ring_nf
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      have hK_red : c K = Color.Red := by
        cases hK_color : c K with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t B K hBK ⟨hB_blue, hK_color⟩)
      have hN_red : c N = Color.Red := by
        cases hN_color : c N with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t B N hBN ⟨hB_blue, hN_color⟩)
      have hKp_red : c K_prime = Color.Red := by
        cases hKp_color : c K_prime with
        | Red => rfl
        | Blue => exact False.elim (h_blue_t L K_prime hLKp ⟨hL_blue, hKp_color⟩)
      have h_rhombus := lemma_rhombus_KNPK_prime_aux t h_t P N K K_prime hP hN hK hK_prime
      exact h_no_red_rhombus ⟨K, N, P, K_prime, h_rhombus, hK_red, hN_red, hP_color, hKp_red⟩

/-
If A and B are blue and form a regular t-rhombus with C and D, and no red regular t-rhombus exists, then the circles of radius t*sqrt(3) around C and D are entirely red.
-/
lemma lemma3_case1_deduction (c : Point → Color) (t : ℝ)
  (h_blue : ∀ A B : Point, dist A B = t → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_t : t > 0)
  (A B C D : Point)
  (h_rhombus : regular_t_rhombus t A C D B)
  (hA : c A = Color.Blue)
  (hB : c B = Color.Blue)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red) :
  (∀ P, dist P C = t * Real.sqrt 3 → c P = Color.Red) ∧
  (∀ P, dist P D = t * Real.sqrt 3 → c P = Color.Red) := by
  rcases h_rhombus with ⟨hAC, hCD, hDA, hCB, hBD, _hDC, hAB⟩
  constructor
  · exact blue_pair_implies_red_circle c t h_blue h_t A B C hAB hA hB (by simpa [dist_comm] using hAC)
      hCB h_no_red_rhombus
  · exact blue_pair_implies_red_circle c t h_blue h_t A B D hAB hA hB (by simpa [dist_comm] using hDA)
      (by simpa [dist_comm] using hBD) h_no_red_rhombus

/-
Given the configuration and coloring, we derive a contradiction.
-/
lemma lemma3_case1_coloring_contradiction (c : Point → Color) (t : ℝ)
  (h_blue : ∀ A B : Point, dist A B = t → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_t : t > 0)
  (A B C D E N G L P : Point)
  (h_rhombus : regular_t_rhombus t A C D B)
  (hA : c A = Color.Blue)
  (hB : c B = Color.Blue)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (h_E : dist E A = t ∧ dist E G = t ∧ dist A G = t * Real.sqrt 3)
  (h_N : dist N L = t ∧ dist N P = t ∧ dist L P = t * Real.sqrt 3)
  (h_sym : N = 2 • C - E)
  (h_dist_NC : dist N C = t * Real.sqrt 3)
  (hG : c G = Color.Blue)
  (hL : c L = Color.Blue)
  (hP : c P = Color.Blue) :
  False := by
  have hE_red : ∀ X, dist X E = t * Real.sqrt 3 → c X = Color.Red :=
    blue_pair_implies_red_circle c t h_blue h_t A G E h_E.2.2 hA hG h_E.1 h_E.2.1
      h_no_red_rhombus
  have hN_red : ∀ X, dist X N = t * Real.sqrt 3 → c X = Color.Red :=
    blue_pair_implies_red_circle c t h_blue h_t L P N h_N.2.2 hL hP h_N.1 h_N.2.1
      h_no_red_rhombus
  have hpair := lemma3_step1 c t h_blue h_t A B C D h_rhombus hA hB h_no_red_rhombus
  have hC_alt : t_alternating c C t t := by
    have hge : t ≥ t / 2 := by linarith
    exact (lemma1 c t t C D h_blue hpair hge).1
  exact lemma3_case1_helper c t h_t C E N h_sym h_dist_NC hN_red hE_red hC_alt

/-
Definition of the sequence r_n used in the proof of Case 3. Note that r_seq n corresponds to r_{n+1} in the text.
-/
noncomputable def r_seq : ℕ → ℝ
| 0 => 1
| (n + 1) => (Real.sqrt (4 * (r_seq n) ^ 2 - 1) + Real.sqrt 3) / 2

/-
Definition of a red circle: all points on the circle are red.
-/
def is_red_circle (c : Point → Color) (O : Point) (r : ℝ) : Prop :=
  ∀ P : Point, dist P O = r → c P = Color.Red

/-
The sequence r_n is always at least 1.
-/
lemma lemma_r_seq_ge_1 (n : ℕ)
  (h_r_seq_def : ∀ k, r_seq (k + 1) = (Real.sqrt (4 * (r_seq k) ^ 2 - 1) + Real.sqrt 3) / 2) :
  r_seq n ≥ 1 := by
  induction n with
  | zero =>
      norm_num [r_seq]
  | succ n ih =>
      rw [h_r_seq_def n]
      have hnonneg : 0 ≤ 4 * (r_seq n) ^ 2 - 1 := by
        nlinarith [sq_nonneg (r_seq n), sq_nonneg (r_seq n - 1)]
      have hrad : 1 ≤ Real.sqrt (4 * (r_seq n) ^ 2 - 1) := by
        rw [Real.le_sqrt (by norm_num) hnonneg]
        nlinarith [sq_nonneg (r_seq n), sq_nonneg (r_seq n - 1)]
      have hs3 : 1 ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      linarith

/-
If there are no blue points at distance t and no blue points at distance t*sqrt(3), then there exists a red regular t-rhombus.
-/
lemma lemma3_case2 (c : Point → Color) (t : ℝ)
  (h_blue : ∀ P Q, dist P Q = t → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_t : t > 0)
  (h_no_blue_sqrt3 : ∀ P Q, dist P Q = t * Real.sqrt 3 → ¬ (c P = Color.Blue ∧ c Q = Color.Blue)) :
  ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red := by
  have hR_pos : 2 * t > 0 := by linarith
  have hd_bounds : 0 ≤ t ∧ t ≤ 2 * (2 * t) := by
    constructor <;> nlinarith
  by_cases h_exists_blue : ∃ O : Point, c O = Color.Blue
  · rcases h_exists_blue with ⟨O, hO_blue⟩
    obtain ⟨X, Y, hXO, hYO, hXY⟩ := circle_has_chord (2 * t) t O hR_pos hd_bounds
    have hred_on_circle : ∃ P : Point, dist P O = 2 * t ∧ c P = Color.Red := by
      cases hX : c X with
      | Red =>
          exact ⟨X, hXO, hX⟩
      | Blue =>
          cases hY : c Y with
          | Red =>
              exact ⟨Y, hYO, hY⟩
          | Blue =>
              exact False.elim (h_blue X Y hXY ⟨hX, hY⟩)
    rcases hred_on_circle with ⟨P, hPO, hP_red⟩
    have hOP : dist O P = 2 * t := by
      simpa [dist_comm] using hPO
    obtain ⟨P1, P2, P3, hP1O, hP1P, hP2O, hP2P, hP3O, hP3P, h_rhombus⟩ :=
      lemma3_case2_geom_corrected t O P h_t hOP
    have red_at_t (Z : Point) (hZO : dist Z O = t) : c Z = Color.Red := by
      cases hZ : c Z with
      | Red =>
          rfl
      | Blue =>
          have hOZ : dist O Z = t := by
            simpa [dist_comm] using hZO
          exact False.elim (h_blue O Z hOZ ⟨hO_blue, hZ⟩)
    have red_at_sqrt3 (Z : Point) (hZO : dist Z O = t * Real.sqrt 3) : c Z = Color.Red := by
      cases hZ : c Z with
      | Red =>
          rfl
      | Blue =>
          have hOZ : dist O Z = t * Real.sqrt 3 := by
            simpa [dist_comm] using hZO
          exact False.elim (h_no_blue_sqrt3 O Z hOZ ⟨hO_blue, hZ⟩)
    refine ⟨P1, P, P3, P2, h_rhombus, red_at_sqrt3 P1 hP1O, hP_red, red_at_t P3 hP3O, red_at_sqrt3 P2 hP2O⟩
  · have all_red (Z : Point) : c Z = Color.Red := by
      cases hZ : c Z with
      | Red =>
          rfl
      | Blue =>
          exact False.elim (h_exists_blue ⟨Z, hZ⟩)
    let O : Point := 0
    obtain ⟨X, _Y, hXO, _hYO, _hXY⟩ := circle_has_chord (2 * t) t O hR_pos hd_bounds
    have hOX : dist O X = 2 * t := by
      simpa [dist_comm] using hXO
    obtain ⟨P1, P2, P3, _hP1O, _hP1P, _hP2O, _hP2P, _hP3O, _hP3P, h_rhombus⟩ :=
      lemma3_case2_geom_corrected t O X h_t hOX
    exact ⟨P1, X, P3, P2, h_rhombus, all_red P1, all_red X, all_red P3, all_red P2⟩

/-
Under the Case 1 configuration, the circle around C of radius t*sqrt(3) is entirely red.
-/
lemma lemma_case1_C_red_condition (c : Point → Color) (t : ℝ)
  (h_blue : ∀ P Q, dist P Q = t → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_t : t > 0)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (A B C D : Point)
  (hA : A = (0 : Point))
  (hB : B = ![1.5 * t, t * Real.sqrt 3 / 2])
  (hC : C = ![0.5 * t, t * Real.sqrt 3 / 2])
  (hD : D = ![t, 0])
  (hA_blue : c A = Color.Blue)
  (hB_blue : c B = Color.Blue) :
  ∀ X, dist X C = t * Real.sqrt 3 → c X = Color.Red := by
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have ht_nonneg : 0 ≤ t := le_of_lt h_t
  have hsqrt_t3 (x : ℝ) (hx : x = t ^ 2 * 3) : Real.sqrt x = t * Real.sqrt 3 := by
    rw [hx]
    rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hAC : dist A C = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hA, hC]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hCD : dist C D = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hC, hD]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hDA : dist D A = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hD, hA]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hCB : dist C B = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hC, hB]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hBD : dist B D = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hB, hD]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hAB : dist A B = t * Real.sqrt 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hA, hB]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    exact hsqrt_t3 (t ^ 2 * 3) rfl
  have h_rhombus : regular_t_rhombus t A C D B :=
    ⟨hAC, hCD, hDA, hCB, hBD, by simpa [dist_comm] using hCD, hAB⟩
  exact (lemma3_case1_deduction c t h_blue h_t A B C D h_rhombus
    hA_blue hB_blue h_no_red_rhombus).1

/-
The specific coordinate configuration satisfies the required geometric properties.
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

lemma lemma_case1_geometry (t : ℝ) (h_t : t > 0)
  (A B C D E G N L P : Point)
  (hA : A = (0 : Point))
  (hB : B = ![1.5 * t, t * Real.sqrt 3 / 2])
  (hC : C = ![0.5 * t, t * Real.sqrt 3 / 2])
  (hD : D = ![t, 0])
  (hE : E = ![-t, 0])
  (hG : G = ![-1.5 * t, t * Real.sqrt 3 / 2])
  (hN : N = ![2 * t, t * Real.sqrt 3])
  (hL : L = ![1.5 * t, 1.5 * t * Real.sqrt 3])
  (hP : P = ![3 * t, t * Real.sqrt 3]) :
  regular_t_rhombus t A C D B ∧
  dist E A = t ∧ dist E G = t ∧ dist A G = t * Real.sqrt 3 ∧
  dist N L = t ∧ dist N P = t ∧ dist L P = t * Real.sqrt 3 ∧
  N = 2 • C - E ∧
  dist N C = t * Real.sqrt 3 := by
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = (3:ℝ) := by
    rw [Real.sq_sqrt]
    norm_num
  have ht_nonneg : 0 ≤ t := le_of_lt h_t
  have hsqrt_t3 (x : ℝ) (hx : x = t ^ 2 * 3) : Real.sqrt x = t * Real.sqrt 3 := by
    rw [hx]
    rw [show t ^ 2 * 3 = (t * Real.sqrt 3) ^ 2 by rw [mul_pow, hsqrt3_sq]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hAC : dist A C = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hA, hC]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hCD : dist C D = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hC, hD]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hDA : dist D A = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hD, hA]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hCB : dist C B = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hC, hB]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hBD : dist B D = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hB, hD]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hAB : dist A B = t * Real.sqrt 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hA, hB]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    exact hsqrt_t3 (t ^ 2 * 3) rfl
  have h_rhombus : regular_t_rhombus t A C D B := by
    exact ⟨hAC, hCD, hDA, hCB, hBD, by simpa [dist_comm] using hCD, hAB⟩
  have hEA : dist E A = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hE, hA]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hEG : dist E G = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hE, hG]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hAG : dist A G = t * Real.sqrt 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hA, hG]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    exact hsqrt_t3 (t ^ 2 * 3) rfl
  have hNL : dist N L = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hN, hL]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hNP : dist N P = t := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hN, hP]
    ring_nf
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
  have hLP : dist L P = t * Real.sqrt 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hL, hP]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    exact hsqrt_t3 (t ^ 2 * 3) rfl
  have hNsym : N = 2 • C - E := by
    ext i
    fin_cases i <;> simp [hN, hC, hE] <;> ring
  have hNC : dist N C = t * Real.sqrt 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, hN, hC]
    ring_nf
    rw [hsqrt3_sq]
    ring_nf
    exact hsqrt_t3 (t ^ 2 * 3) rfl
  exact ⟨h_rhombus, hEA, hEG, hAG, hNL, hNP, hLP, hNsym, hNC⟩

/-
The specific coordinate configuration leads to a contradiction under the Case 1 assumptions.
-/
lemma lemma_case1_explicit_contradiction (c : Point → Color) (t : ℝ)
  (h_blue : ∀ P Q, dist P Q = t → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_t : t > 0)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (A B C D E F G N L P K O M1 K_prime K_G : Point)
  (hA : A = (0 : Point))
  (hB : B = ![1.5 * t, t * Real.sqrt 3 / 2])
  (hC : C = ![0.5 * t, t * Real.sqrt 3 / 2])
  (hD : D = ![t, 0])
  (hE : E = ![-t, 0])
  (hF : F = ![-0.5 * t, t * Real.sqrt 3 / 2])
  (hG : G = ![-1.5 * t, t * Real.sqrt 3 / 2])
  (hN : N = ![2 * t, t * Real.sqrt 3])
  (hL : L = ![1.5 * t, 1.5 * t * Real.sqrt 3])
  (hP : P = ![3 * t, t * Real.sqrt 3])
  (hK : K = ![2.5 * t, t * Real.sqrt 3 / 2])
  (hO : O = ![0.5 * t, 1.5 * t * Real.sqrt 3])
  (hM1 : M1 = ![1 * t, t * Real.sqrt 3])
  (hK_prime : K_prime = ![2.5 * t, 1.5 * t * Real.sqrt 3])
  (hK_G : K_G = ![-1 * t, t * Real.sqrt 3])
  (hA_blue : c A = Color.Blue)
  (hB_blue : c B = Color.Blue) :
  False := by
  obtain ⟨h_rhombus, hEA, hEG, hAG, hNL, hNP, hLP, hsym, hNC⟩ :=
    lemma_case1_geometry t h_t A B C D E G N L P hA hB hC hD hE hG hN hL hP
  have hC_red := lemma_case1_C_red_condition c t h_blue h_t h_no_red_rhombus
    A B C D hA hB hC hD hA_blue hB_blue
  have hG_blue := lemma_G_blue t h_t c h_blue h_no_red_rhombus A C F E G K_G
    hA hC hF (by simpa using hE) hG hK_G hA_blue hC_red
  have hL_blue := lemma_L_blue t h_t c h_blue h_no_red_rhombus B C L M1 N O
    hB hC hL hM1 hN hO hB_blue hC_red
  have hP_blue := lemma_P_blue_aux t h_t c h_blue h_no_red_rhombus B L N K K_prime P
    hB hL hN hK hK_prime hP hB_blue hL_blue
  exact lemma3_case1_coloring_contradiction c t h_blue h_t A B C D E N G L P
    h_rhombus hA_blue hB_blue h_no_red_rhombus
    ⟨hEA, hEG, hAG⟩ ⟨hNL, hNP, hLP⟩ hsym hNC hG_blue hL_blue hP_blue

/-
If there exist two blue points at distance t*sqrt(3), and no red regular t-rhombus exists, then we have a contradiction.
-/
lemma lemma3_case1_complete (c : Point → Color) (t : ℝ)
  (h_blue : ∀ P Q, dist P Q = t → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_t : t > 0)
  (h_no_red_rhombus : ¬ ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (A B : Point)
  (h_dist : dist A B = t * Real.sqrt 3)
  (hA : c A = Color.Blue)
  (hB : c B = Color.Blue) :
  False := by
  let A0 : Point := 0
  let B0 : Point := WithLp.toLp 2 ![1.5 * t, t * Real.sqrt 3 / 2]
  let C0 : Point := WithLp.toLp 2 ![0.5 * t, t * Real.sqrt 3 / 2]
  let D0 : Point := WithLp.toLp 2 ![t, 0]
  let E0 : Point := WithLp.toLp 2 ![-t, 0]
  let F0 : Point := WithLp.toLp 2 ![-0.5 * t, t * Real.sqrt 3 / 2]
  let G0 : Point := WithLp.toLp 2 ![-1.5 * t, t * Real.sqrt 3 / 2]
  let N0 : Point := WithLp.toLp 2 ![2 * t, t * Real.sqrt 3]
  let L0 : Point := WithLp.toLp 2 ![1.5 * t, 1.5 * t * Real.sqrt 3]
  let P0 : Point := WithLp.toLp 2 ![3 * t, t * Real.sqrt 3]
  let K0 : Point := WithLp.toLp 2 ![2.5 * t, t * Real.sqrt 3 / 2]
  let O0 : Point := WithLp.toLp 2 ![0.5 * t, 1.5 * t * Real.sqrt 3]
  let M10 : Point := WithLp.toLp 2 ![1 * t, t * Real.sqrt 3]
  let Kp0 : Point := WithLp.toLp 2 ![2.5 * t, 1.5 * t * Real.sqrt 3]
  let KG0 : Point := WithLp.toLp 2 ![-1 * t, t * Real.sqrt 3]
  have hgeom := lemma_case1_geometry t h_t A0 B0 C0 D0 E0 G0 N0 L0 P0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hA0B0 : dist A0 B0 = t * Real.sqrt 3 := hgeom.1.2.2.2.2.2.2
  obtain ⟨f, hfA, hfB⟩ := exists_isometry_mapping_pair A0 B0 A B (by rw [hA0B0, h_dist])
  let c' : Point → Color := fun X => c (f X)
  have h_blue' : ∀ P Q, dist P Q = t → ¬ (c' P = Color.Blue ∧ c' Q = Color.Blue) := by
    intro P Q hPQ hcolors
    exact h_blue (f P) (f Q) (by rw [f.isometry.dist_eq P Q, hPQ]) hcolors
  have h_no_red' : ¬ ∃ P Q R S : Point,
      regular_t_rhombus t P Q R S ∧ c' P = Color.Red ∧ c' Q = Color.Red ∧ c' R = Color.Red ∧ c' S = Color.Red := by
    rintro ⟨P, Q, R, S, hreg, hP, hQ, hR, hS⟩
    rcases hreg with ⟨hPQ, hQR, hRP, hQS, hSR, hRQ, hPS⟩
    refine h_no_red_rhombus ⟨f P, f Q, f R, f S, ?_, hP, hQ, hR, hS⟩
    constructor
    · rw [f.isometry.dist_eq P Q, hPQ]
    constructor
    · rw [f.isometry.dist_eq Q R, hQR]
    constructor
    · rw [f.isometry.dist_eq R P, hRP]
    constructor
    · rw [f.isometry.dist_eq Q S, hQS]
    constructor
    · rw [f.isometry.dist_eq S R, hSR]
    constructor
    · rw [f.isometry.dist_eq R Q, hRQ]
    · rw [f.isometry.dist_eq P S, hPS]
  have hA0_blue : c' A0 = Color.Blue := by
    simpa [c', hfA] using hA
  have hB0_blue : c' B0 = Color.Blue := by
    simpa [c', hfB] using hB
  exact lemma_case1_explicit_contradiction c' t h_blue' h_t h_no_red'
    A0 B0 C0 D0 E0 F0 G0 N0 L0 P0 K0 O0 M10 Kp0 KG0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hA0_blue hB0_blue

/-
Given any coloring without blue points of distance t, there exists a red regular t-rhombus.
-/
lemma lemma3 (c : Point → Color) (t : ℝ)
  (h_blue : ∀ P Q, dist P Q = t → ¬ (c P = Color.Blue ∧ c Q = Color.Blue))
  (h_t : t > 0) :
  ∃ P Q R S : Point, regular_t_rhombus t P Q R S ∧ c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red := by
  by_cases h_has_blue_sqrt3 : ∃ P Q, c P = Color.Blue ∧ c Q = Color.Blue ∧ dist P Q = t * Real.sqrt 3
  · rcases h_has_blue_sqrt3 with ⟨P, Q, hP, hQ, hdist⟩
    by_contra h_no_red
    exact lemma3_case1_complete c t h_blue h_t h_no_red P Q hdist hP hQ
  · exact lemma3_case2 c t h_blue h_t (by
      intro P Q hdist hblue
      exact h_has_blue_sqrt3 ⟨P, Q, hblue.1, hblue.2, hdist⟩)

def has_blue_dist (c : Point → Color) (d : ℝ) : Prop :=
  ∃ P Q, c P = Color.Blue ∧ c Q = Color.Blue ∧ dist P Q = d

def segments_bisect (A B C D : Point) : Prop :=
  midpoint ℝ A B = midpoint ℝ C D

def Case1 (c : Point → Color) (cfg : Fin 4 → Point) : Prop :=
  ∃ i j k l, {i, j, k, l} = ({0, 1, 2, 3} : Finset (Fin 4)) ∧
    segments_bisect (cfg i) (cfg j) (cfg k) (cfg l) ∧
    ¬ has_blue_dist c (dist (cfg i) (cfg k)) ∧
    ¬ has_blue_dist c (dist (cfg i) (cfg l))

def Case2 (c : Point → Color) (cfg : Fin 4 → Point) : Prop :=
  ∀ i j, i ≠ j → ¬ has_blue_dist c (dist (cfg i) (cfg j))

def Case3 (c : Point → Color) (cfg : Fin 4 → Point) : Prop :=
  ∃ i j k l, {i, j, k, l} = ({0, 1, 2, 3} : Finset (Fin 4)) ∧
    has_blue_dist c (dist (cfg i) (cfg j)) ∧
    ¬ segments_bisect (cfg i) (cfg j) (cfg k) (cfg l)

lemma lemma_cases_exhaustive (c : Point → Color) (cfg : Fin 4 → Point)
  (h_distinct : Function.Injective cfg) :
  Case1 c cfg ∨ Case2 c cfg ∨ Case3 c cfg := by
  classical
  have not_bisect_ik :
      ∀ (i j k l : Fin 4), j ≠ k →
        segments_bisect (cfg i) (cfg j) (cfg k) (cfg l) →
        ¬ segments_bisect (cfg i) (cfg k) (cfg j) (cfg l) := by
    intro i j k l hjk h1 h2
    apply hjk
    apply h_distinct
    ext n
    have h1n := congrArg (fun p : Point => p n) h1
    have h2n := congrArg (fun p : Point => p n) h2
    simp [midpoint_eq_smul_add] at h1n h2n
    linarith
  have not_bisect_il :
      ∀ (i j k l : Fin 4), j ≠ l →
        segments_bisect (cfg i) (cfg j) (cfg k) (cfg l) →
        ¬ segments_bisect (cfg i) (cfg l) (cfg j) (cfg k) := by
    intro i j k l hjl h1 h2
    apply hjl
    apply h_distinct
    ext n
    have h1n := congrArg (fun p : Point => p n) h1
    have h2n := congrArg (fun p : Point => p n) h2
    simp [midpoint_eq_smul_add] at h1n h2n
    linarith
  have finish :
      ∀ (i j k l : Fin 4),
        {i, j, k, l} = ({0, 1, 2, 3} : Finset (Fin 4)) →
        {i, k, j, l} = ({0, 1, 2, 3} : Finset (Fin 4)) →
        {i, l, j, k} = ({0, 1, 2, 3} : Finset (Fin 4)) →
        j ≠ k → j ≠ l →
        i ≠ j →
        has_blue_dist c (dist (cfg i) (cfg j)) →
        Case1 c cfg ∨ Case2 c cfg ∨ Case3 c cfg := by
    intro i j k l hperm hperm_ik hperm_il hjk hjl _hij hblue
    by_cases hseg : segments_bisect (cfg i) (cfg j) (cfg k) (cfg l)
    · by_cases hblue_ik : has_blue_dist c (dist (cfg i) (cfg k))
      · right
        right
        refine ⟨i, k, j, l, hperm_ik, hblue_ik, ?_⟩
        exact not_bisect_ik i j k l hjk hseg
      · by_cases hblue_il : has_blue_dist c (dist (cfg i) (cfg l))
        · right
          right
          refine ⟨i, l, j, k, hperm_il, hblue_il, ?_⟩
          exact not_bisect_il i j k l hjl hseg
        · left
          exact ⟨i, j, k, l, hperm, hseg, hblue_ik, hblue_il⟩
    · right
      right
      exact ⟨i, j, k, l, hperm, hblue, hseg⟩
  by_cases hcase2 : Case2 c cfg
  · right
    left
    exact hcase2
  · rw [Case2] at hcase2
    push Not at hcase2
    rcases hcase2 with ⟨i, j, hij, hblue⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact finish 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact False.elim (hij rfl)
    · exact finish 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact False.elim (hij rfl)
    · exact finish 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact finish 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hblue
    · exact False.elim (hij rfl)

set_option maxHeartbeats 1000000 in
-- Generated geometric-coloring argument exceeds the default heartbeat limit.
lemma lemma_case1_Y_blue (c : Point → Color) (a : ℝ) (P Q R S X Y : Point)
  (h_rhombus : regular_t_rhombus a P Q S R)
  (h_parallelogram : X - P = Y - Q)
  (h_dist_PQ : dist P Q = a)
  (h_dist_XY : dist X Y = a)
  (h_blue_Y : c Y = Color.Blue)
  (h_no_blue_a : ∀ A B, dist A B = a → ¬ (c A = Color.Blue ∧ c B = Color.Blue))
  (h_red_rhombus : c P = Color.Red ∧ c Q = Color.Red ∧ c R = Color.Red ∧ c S = Color.Red)
  (h_a : a > 0) :
  ∃ P' Q' R' S', DistanceCongruent (fun i : Fin 4 => ![P, Q, Y, X] i) (fun i => ![P', Q', R', S'] i) ∧
    c P' = Color.Red ∧ c Q' = Color.Red ∧ c R' = Color.Red ∧ c S' = Color.Red := by
  have _ : dist X Y = a := h_dist_XY
  have _ : a > 0 := h_a
  rcases h_rhombus with ⟨_, hQS, hSP, hQR, hRS, hSQ, hPR⟩
  rcases h_red_rhombus with ⟨_, _, hR_red, hS_red⟩
  have hshift_rhombus : S - P = R - Q := by
    let u : Point := Q - P
    let v : Point := S - P
    let z : Point := R - Q
    have hu : ‖u‖ = a := by
      dsimp [u]
      rw [← dist_eq_norm, dist_comm]
      exact h_dist_PQ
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
  let shift : Point := S - P
  have hS_shift : S = P + shift := by
    ext i
    simp [shift]
  have hR_shift : R = Q + shift := by
    have hsub : R - Q = shift := by
      simpa [shift] using hshift_rhombus.symm
    ext i
    have hi := congrArg (fun Z : Point => Z i) hsub
    simp at hi ⊢
    linarith
  have hdist_Y_shift : dist Y (Y + shift) = a := by
    rw [dist_eq_norm]
    have hdiff : Y - (Y + shift) = -(S - P) := by
      ext i
      simp [shift]
    rw [hdiff, norm_neg, ← dist_eq_norm]
    exact hSP
  have hdist_X_shift : dist Y (X + shift) = a := by
    rw [dist_eq_norm]
    have hdiff : Y - (X + shift) = Q - S := by
      ext i
      have hi := congrArg (fun Z : Point => Z i) h_parallelogram
      simp [shift] at hi ⊢
      linarith
    rw [hdiff, ← dist_eq_norm]
    exact hQS
  have hY_shift_red : c (Y + shift) = Color.Red := by
    cases hcol : c (Y + shift) with
    | Red => rfl
    | Blue =>
        exfalso
        exact h_no_blue_a Y (Y + shift) hdist_Y_shift ⟨h_blue_Y, hcol⟩
  have hX_shift_red : c (X + shift) = Color.Red := by
    cases hcol : c (X + shift) with
    | Red => rfl
    | Blue =>
        exfalso
        exact h_no_blue_a Y (X + shift) hdist_X_shift ⟨h_blue_Y, hcol⟩
  let source : Fin 4 → Point := fun i => ![P, Q, Y, X] i
  let target : Fin 4 → Point := fun i => ![S, R, Y + shift, X + shift] i
  have htarget_shift : ∀ i : Fin 4, target i = source i + shift := by
    intro i
    fin_cases i <;> simp [source, target, hS_shift, hR_shift]
  have hcongruent : DistanceCongruent source target := by
    unfold DistanceCongruent
    intro i j
    calc
      dist (source i) (source j) = dist (source i + shift) (source j + shift) := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ext r
        simp
      _ = dist (target i) (target j) := by
        rw [← htarget_shift i, ← htarget_shift j]
  refine ⟨S, R, Y + shift, X + shift, ?_, hS_red, hR_red, hY_shift_red, hX_shift_red⟩
  exact hcongruent


end
end OpenProofs.Lib.Juhasz214
