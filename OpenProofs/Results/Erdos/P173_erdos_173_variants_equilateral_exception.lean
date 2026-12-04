import FormalConjectures.ErdosProblems.«173»

/-!
# `Erdos173.erdos_173.variants.equilateral_exception`

Upstream: `Erdos173.erdos_173.variants.equilateral_exception` (category research solved),
`FormalConjectures/ErdosProblems/173.lean` line 72.
Proof idea: Color `ℝ²` in alternating horizontal half-open strips of width `w = √3 / 2` according
to the parity of `⌊p 1 / w⌋`, and take the unit equilateral triangle `T` with vertices `(0, 0)`,
`(1, 0)`, `(1/2, √3/2)`. For any congruent copy `P, Q, R` ordered by `P 1 ≤ Q 1 ≤ R 1`, the
pairwise unit-distance equations give `(1 - u_y^2)(1 - v_y^2) = (1/2 - u_y v_y)^2`, hence
`u_y^2 - u_y v_y + v_y^2 = 3/4 = w^2`. Setting `x = (Q 1 - P 1)/w ≥ 0` and
`z = (R 1 - Q 1)/w ≥ 0` yields `x^2 + x z + z^2 = 1`, which forces `1 ≤ x + z < 2`. Thus
`⌊R 1 / w⌋ ∈ {⌊P 1 / w⌋ + 1, ⌊P 1 / w⌋ + 2}`. If `⌊R 1 / w⌋ = ⌊P 1 / w⌋ + 1`, then `P` and `R`
have opposite colors; if `⌊R 1 / w⌋ = ⌊P 1 / w⌋ + 2`, then `x + z > 1` forces `0 < x, z < 1`,
which traps `Q 1 / w ∈ (⌊P 1 / w⌋ + 1, ⌊P 1 / w⌋ + 2)` so `Q` has opposite color from `P`.
-/

open Affine
open scoped Congruent EuclideanGeometry
open Erdos173

namespace OpenProofs.Erdos173

private noncomputable def e173_pt (x y : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma e173_pt_0 (x y : ℝ) : (e173_pt x y) 0 = x := rfl
private lemma e173_pt_1 (x y : ℝ) : (e173_pt x y) 1 = y := rfl

private lemma e173_dist_sq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private noncomputable def e173_w : ℝ := Real.sqrt 3 / 2

private lemma e173_w_pos : 0 < e173_w := by
  unfold e173_w; positivity

private lemma e173_w_sq : e173_w ^ 2 = 3 / 4 := by
  unfold e173_w
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private noncomputable def e173_stripColor (p : ℝ²) : Fin 2 :=
  if Int.floor (p 1 / e173_w) % 2 = 0 then 0 else 1

private lemma e173_mod_eq_of_color_eq {p q : ℝ²}
    (h : e173_stripColor p = e173_stripColor q) :
    Int.floor (p 1 / e173_w) % 2 = Int.floor (q 1 / e173_w) % 2 := by
  unfold e173_stripColor at h
  have hp := Int.emod_two_eq_zero_or_one (Int.floor (p 1 / e173_w))
  have hq := Int.emod_two_eq_zero_or_one (Int.floor (q 1 / e173_w))
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · omega

private lemma e173_no_mono_ordered {P Q R : ℝ²}
    (hPQ_le : P 1 ≤ Q 1) (hQR_le : Q 1 ≤ R 1)
    (hdPQ : dist P Q = 1) (hdQR : dist Q R = 1) (hdRP : dist R P = 1)
    (hcPQ : e173_stripColor P = e173_stripColor Q)
    (hcQR : e173_stripColor Q = e173_stripColor R) : False := by
  set ux := Q 0 - P 0; set uy := Q 1 - P 1
  set vx := R 0 - P 0; set vy := R 1 - P 1
  have h1 : ux ^ 2 + uy ^ 2 = 1 := by
    have h := e173_dist_sq P Q; rw [hdPQ, one_pow] at h; linarith
  have h2 : vx ^ 2 + vy ^ 2 = 1 := by
    have h := e173_dist_sq R P; rw [hdRP, one_pow] at h; linarith
  have h3 : (ux - vx) ^ 2 + (uy - vy) ^ 2 = 1 := by
    have h := e173_dist_sq Q R; rw [hdQR, one_pow] at h
    have hx : Q 0 - R 0 = ux - vx := by simp [ux, vx]
    have hy : Q 1 - R 1 = uy - vy := by simp [uy, vy]
    rw [hx, hy] at h; linarith
  have hdot : ux * vx + uy * vy = 1 / 2 := by linarith
  have hquad_y : uy ^ 2 - uy * vy + vy ^ 2 = 3 / 4 := by
    have hmul : (1 - uy ^ 2) * (1 - vy ^ 2) = (1 / 2 - uy * vy) ^ 2 := by
      have hu : ux ^ 2 = 1 - uy ^ 2 := by linarith
      have hv : vx ^ 2 = 1 - vy ^ 2 := by linarith
      have huv : ux * vx = 1 / 2 - uy * vy := by linarith
      calc (1 - uy ^ 2) * (1 - vy ^ 2) = ux ^ 2 * vx ^ 2 := by rw [hu, hv]
        _ = (ux * vx) ^ 2 := by ring
        _ = (1 / 2 - uy * vy) ^ 2 := by rw [huv]
    linarith
  have hw := e173_w_pos
  have hw2 := e173_w_sq
  set x := (Q 1 - P 1) / e173_w
  set z := (R 1 - Q 1) / e173_w
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hw.le
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hw.le
  have huy : uy = e173_w * x := by simp [uy, x, mul_div_cancel₀ _ hw.ne']
  have hvy : vy = e173_w * (x + z) := by
    have : x + z = (R 1 - P 1) / e173_w := by simp [x, z]; ring
    rw [this]; simp [vy, mul_div_cancel₀ _ hw.ne']
  have hxz_eq : x ^ 2 + x * z + z ^ 2 = 1 := by
    have h := hquad_y
    rw [huy, hvy] at h
    have hfac : (e173_w * x) ^ 2 - e173_w * x * (e173_w * (x + z)) + (e173_w * (x + z)) ^ 2 =
        e173_w ^ 2 * (x ^ 2 + x * z + z ^ 2) := by ring
    rw [hfac, hw2] at h
    linarith
  have hsum_ge : 1 ≤ x + z := by nlinarith only [hxz_eq, hx0, hz0]
  have hsum_lt : x + z < 2 := by nlinarith only [hxz_eq, hx0, hz0]
  have hRP_div : R 1 / e173_w - P 1 / e173_w = x + z := by simp [x, z]; ring
  set kP := Int.floor (P 1 / e173_w)
  set kQ := Int.floor (Q 1 / e173_w)
  set kR := Int.floor (R 1 / e173_w)
  have hmodPQ : kP % 2 = kQ % 2 := e173_mod_eq_of_color_eq hcPQ
  have hmodQR : kQ % 2 = kR % 2 := e173_mod_eq_of_color_eq hcQR
  have hkP_le : (kP : ℝ) ≤ P 1 / e173_w := Int.floor_le _
  have hkP_lt : P 1 / e173_w < (kP : ℝ) + 1 := Int.lt_floor_add_one _
  have hkR_le : (kR : ℝ) ≤ R 1 / e173_w := Int.floor_le _
  have hkR_lt : R 1 / e173_w < (kR : ℝ) + 1 := Int.lt_floor_add_one _
  have hkPR_ge : kP + 1 ≤ kR := by
    have : (kP : ℝ) < (kR : ℝ) := by linarith only [hkP_le, hkR_lt, hRP_div, hsum_ge]
    have : kP < kR := by exact_mod_cast this
    omega
  have hkPR_le : kR ≤ kP + 2 := by
    have : (kR : ℝ) < (kP : ℝ) + 3 := by linarith only [hkP_lt, hkR_le, hRP_div, hsum_lt]
    have : kR < kP + 3 := by exact_mod_cast this
    omega
  have hkR_eq : kR = kP + 2 := by omega
  have hkR_cast : (kR : ℝ) = (kP : ℝ) + 2 := by exact_mod_cast hkR_eq
  have hsum_gt : 1 < x + z := by linarith only [hkP_lt, hkR_le, hkR_cast, hRP_div]
  have hx_pos : 0 < x := by
    by_contra h
    have hx0' : x = 0 := le_antisymm (not_lt.mp h) hx0
    rw [hx0'] at hxz_eq hsum_gt
    nlinarith only [hxz_eq, hsum_gt, hz0]
  have hz_pos : 0 < z := by
    by_contra h
    have hz0' : z = 0 := le_antisymm (not_lt.mp h) hz0
    rw [hz0'] at hxz_eq hsum_gt
    nlinarith only [hxz_eq, hsum_gt, hx0]
  have hx_lt : x < 1 := by nlinarith only [hxz_eq, hx_pos, hz_pos]
  have hz_lt : z < 1 := by nlinarith only [hxz_eq, hx_pos, hz_pos]
  have hQP_div : Q 1 / e173_w = P 1 / e173_w + x := by simp [x]; ring
  have hRQ_div : Q 1 / e173_w = R 1 / e173_w - z := by simp [z]; ring
  have hkQ_eq : kQ = kP + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem erdos_173.variants.equilateral_exception : ∃ (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²),
    dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) ∧
    dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧
    ¬ HasMonochromaticCopy c T := by
  let p : Fin 3 → ℝ² := ![e173_pt 0 0, e173_pt 1 0, e173_pt (1 / 2) e173_w]
  have hind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : ℝ²),
      Finset.weightedVSubOfPoint_apply] at hsum
    have h0 : (∑ j : Fin 3, w j • (p j -ᵥ (0 : ℝ²))) 0 = 0 := congrArg (fun v : ℝ² => v 0) hsum
    have h1 : (∑ j : Fin 3, w j • (p j -ᵥ (0 : ℝ²))) 1 = 0 := congrArg (fun v : ℝ² => v 1) hsum
    have hp0 : p 0 = e173_pt 0 0 := rfl
    have hp1 : p 1 = e173_pt 1 0 := rfl
    have hp2 : p 2 = e173_pt (1 / 2) e173_w := rfl
    simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hp0, hp1, hp2, e173_pt_0, e173_pt_1] at h0 h1 hw
    have hw2 : w 2 = 0 := by
      have hmul : w 2 * e173_w = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right e173_w_pos.ne'
    have hw1 : w 1 = 0 := by linarith
    have hw0 : w 0 = 0 := by linarith
    fin_cases i <;> assumption
  let T : Triangle ℝ ℝ² := ⟨p, hind⟩
  have hT0 : T.points 0 = e173_pt 0 0 := rfl
  have hT1 : T.points 1 = e173_pt 1 0 := rfl
  have hT2 : T.points 2 = e173_pt (1 / 2) e173_w := rfl
  have hd01 : dist (T.points 0) (T.points 1) = 1 := by
    have hsq : dist (T.points 0) (T.points 1) ^ 2 = 1 ^ 2 := by
      rw [e173_dist_sq, hT0, hT1, e173_pt_0, e173_pt_0, e173_pt_1, e173_pt_1]
      norm_num
    nlinarith [dist_nonneg (x := T.points 0) (y := T.points 1)]
  have hd12 : dist (T.points 1) (T.points 2) = 1 := by
    have hsq : dist (T.points 1) (T.points 2) ^ 2 = 1 ^ 2 := by
      rw [e173_dist_sq, hT1, hT2, e173_pt_0, e173_pt_0, e173_pt_1, e173_pt_1]
      have hw2 := e173_w_sq
      nlinarith
    nlinarith [dist_nonneg (x := T.points 1) (y := T.points 2)]
  have hd20 : dist (T.points 2) (T.points 0) = 1 := by
    have hsq : dist (T.points 2) (T.points 0) ^ 2 = 1 ^ 2 := by
      rw [e173_dist_sq, hT2, hT0, e173_pt_0, e173_pt_0, e173_pt_1, e173_pt_1]
      have hw2 := e173_w_sq
      nlinarith
    nlinarith [dist_nonneg (x := T.points 2) (y := T.points 0)]
  refine ⟨e173_stripColor, T, by rw [hd01, hd12], by rw [hd12, hd20], ?_⟩
  rintro ⟨T', hcong, col, hcol⟩
  rw [EuclideanGeometry.triangle_congruent_iff_dist_eq] at hcong
  have e01 : dist (T'.points 0) (T'.points 1) = 1 := (hcong 0 1).trans hd01
  have e12 : dist (T'.points 1) (T'.points 2) = 1 := (hcong 1 2).trans hd12
  have e20 : dist (T'.points 2) (T'.points 0) = 1 := (hcong 2 0).trans hd20
  have c01 : e173_stripColor (T'.points 0) = e173_stripColor (T'.points 1) := by
    rw [hcol 0, hcol 1]
  have c12 : e173_stripColor (T'.points 1) = e173_stripColor (T'.points 2) := by
    rw [hcol 1, hcol 2]
  have c20 : e173_stripColor (T'.points 2) = e173_stripColor (T'.points 0) := by
    rw [hcol 2, hcol 0]
  rcases le_total (T'.points 0 1) (T'.points 1 1) with h01 | h10
  · rcases le_total (T'.points 1 1) (T'.points 2 1) with h12 | h21
    · exact e173_no_mono_ordered h01 h12 e01 e12 e20 c01 c12
    · rcases le_total (T'.points 0 1) (T'.points 2 1) with h02 | h20
      · exact e173_no_mono_ordered h02 h21 (by rw [dist_comm]; exact e20)
          (by rw [dist_comm]; exact e12) (by rw [dist_comm]; exact e01) c20.symm c12.symm
      · exact e173_no_mono_ordered h20 h01 e20 e01 e12 c20 c01
  · rcases le_total (T'.points 0 1) (T'.points 2 1) with h02 | h20
    · exact e173_no_mono_ordered h10 h02 (by rw [dist_comm]; exact e01)
        (by rw [dist_comm]; exact e20) (by rw [dist_comm]; exact e12) c01.symm c20.symm
    · rcases le_total (T'.points 1 1) (T'.points 2 1) with h12 | h21
      · exact e173_no_mono_ordered h12 h20 e12 e20 e01 c12 c20
      · exact e173_no_mono_ordered h21 h10 (by rw [dist_comm]; exact e12)
          (by rw [dist_comm]; exact e01) (by rw [dist_comm]; exact e20) c12.symm c01.symm

end OpenProofs.Erdos173
