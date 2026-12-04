import FormalConjectures.ErdosProblems.«213»
import OpenProofs.Lib.OrdinaryLineSeven

/-! Exact algebraic certificates for the scaled Kreisel-Kurz configuration. -/
namespace OpenProofs.Lib.IntegralHeptagon
open EuclideanGeometry
open OrdinaryLineCounting
open scoped Classical

noncomputable def ih_point (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ) * Real.sqrt 2002]
def ih_norm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 2002 * p.2 ^ 2
def ih_area (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
def ih_circle (p q r s : ℤ × ℤ) : ℤ :=
  ih_area p q r * (ih_norm s - ih_norm p) -
  ih_area p q s * (ih_norm r - ih_norm p) +
  ih_area p r s * (ih_norm q - ih_norm p)

lemma ih_sqrt_ne : Real.sqrt (2002 : ℝ) ≠ 0 := by positivity

lemma ih_point_injective : Function.Injective ih_point := by
  intro p q he
  apply Prod.ext
  · have h := congrArg (fun x : ℝ² => x 0) he
    simpa [ih_point] using h
  · have h := congrArg (fun x : ℝ² => x 1) he
    have h' : (p.2 : ℝ) * Real.sqrt 2002 = (q.2 : ℝ) * Real.sqrt 2002 := by
      simpa [ih_point] using h
    exact_mod_cast mul_right_cancel₀ ih_sqrt_ne h'

lemma ih_center_sq (p : ℤ × ℤ) (c : ℝ²) :
    dist (ih_point p) c ^ 2 = (ih_norm p : ℝ) -
      2 * c 0 * (p.1 : ℝ) - 2 * c 1 * Real.sqrt 2002 * (p.2 : ℝ) + c 0 ^ 2 + c 1 ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  dsimp [ih_point, ih_norm]
  push_cast
  linear_combination (p.2 : ℝ) ^ 2 * (Real.sq_sqrt (by norm_num : 0 ≤ (2002 : ℝ)))

lemma ih_dist_sq (p q : ℤ × ℤ) :
    dist (ih_point p) (ih_point q) ^ 2 =
      (((p.1 - q.1) ^ 2 + 2002 * (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
  rw [ih_center_sq]
  dsimp [ih_point, ih_norm]
  push_cast
  linear_combination ((q.2 : ℝ) ^ 2 - 2 * (p.2 : ℝ) * (q.2 : ℝ)) *
    (Real.sq_sqrt (by norm_num : 0 ≤ (2002 : ℝ)))

lemma ih_collinear {p q r : ℤ × ℤ} (hpq : p ≠ q)
    (hc : Collinear ℝ {ih_point p, ih_point q, ih_point r}) : ih_area p q r = 0 := by
  have hm := hc.mem_affineSpan_of_mem_of_ne (by simp : ih_point p ∈ ({ih_point p, ih_point q, ih_point r} : Set ℝ²))
    (by simp : ih_point q ∈ ({ih_point p, ih_point q, ih_point r} : Set ℝ²))
    (by simp : ih_point r ∈ ({ih_point p, ih_point q, ih_point r} : Set ℝ²))
    (ih_point_injective.ne hpq)
  have hd := (ol_det_iff (ih_point_injective.ne hpq)).mp hm
  have he : ol_det (ih_point p) (ih_point q) (ih_point r) =
      (ih_area p q r : ℝ) * Real.sqrt 2002 := by
    dsimp [ol_det, ih_point, ih_area]
    push_cast
    ring
  rw [he] at hd
  have hz := (mul_eq_zero.mp hd).resolve_right ih_sqrt_ne
  exact_mod_cast hz

lemma ih_cospherical {p q r s : ℤ × ℤ}
    (hc : Cospherical ({ih_point p, ih_point q, ih_point r, ih_point s} : Set ℝ²)) :
    ih_circle p q r s = 0 := by
  obtain ⟨c, ρ, h⟩ := hc
  have ep := congrArg (fun t : ℝ => t ^ 2) (h (ih_point p) (by simp))
  have eq := congrArg (fun t : ℝ => t ^ 2) (h (ih_point q) (by simp))
  have er := congrArg (fun t : ℝ => t ^ 2) (h (ih_point r) (by simp))
  have es := congrArg (fun t : ℝ => t ^ 2) (h (ih_point s) (by simp))
  rw [ih_center_sq] at ep eq er es
  suffices hz : (ih_circle p q r s : ℝ) = 0 by exact_mod_cast hz
  dsimp [ih_circle, ih_area, ih_norm] at *
  push_cast at *
  linear_combination
    (((q.1 : ℝ) - p.1) * ((r.2 : ℝ) - p.2) - ((q.2 : ℝ) - p.2) * ((r.1 : ℝ) - p.1)) * (es - ep) -
    (((q.1 : ℝ) - p.1) * ((s.2 : ℝ) - p.2) - ((q.2 : ℝ) - p.2) * ((s.1 : ℝ) - p.1)) * (er - ep) +
    (((r.1 : ℝ) - p.1) * ((s.2 : ℝ) - p.2) - ((r.2 : ℝ) - p.2) * ((s.1 : ℝ) - p.1)) * (eq - ep)

end OpenProofs.Lib.IntegralHeptagon
