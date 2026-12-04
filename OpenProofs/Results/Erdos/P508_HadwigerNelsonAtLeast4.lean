import FormalConjectures.ErdosProblems.«508»

/-!
# `Erdos508.HadwigerNelsonAtLeast4`

Upstream: `Erdos508.HadwigerNelsonAtLeast4` (category research solved), `FormalConjectures/ErdosProblems/508.lean` line 88.
Proof idea: Embed the 7-vertex Moser spindle into `ℝ²` as two unit-edge diamonds sharing the origin `O = (0, 0)` and connected by a unit edge between their opposite tips `P = (√11 / 2, 1 / 2)` and `Q = (√11 / 2, -1 / 2)`. In any proper coloring of the unit-distance graph with at most 3 colors, each diamond forces its tip to receive the same color as `O`, contradicting that `P` and `Q` are at distance 1 and must have distinct colors.
-/

open SimpleGraph
open scoped EuclideanGeometry
open Erdos508

namespace OpenProofs.Erdos508

private lemma moser_adj {x₁ y₁ x₂ y₂ : ℝ} (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 1) :
    (UnitDistancePlaneGraph Set.univ).Adj
      ⟨!₂[x₁, y₁], Set.mem_univ _⟩ ⟨!₂[x₂, y₂], Set.mem_univ _⟩ := by
  change dist (⟨!₂[x₁, y₁], Set.mem_univ _⟩ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    ⟨!₂[x₂, y₂], Set.mem_univ _⟩ = 1
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs]
  rw [h, Real.sqrt_one]

private lemma moser_diamond_eq_color {m : ℕ}
    (c : (UnitDistancePlaneGraph Set.univ).Coloring (Fin m)) (hm : m ≤ 3)
    {s : ℝ} (hs : s ^ 2 = 1) :
    c ⟨!₂[Real.sqrt 11 / 2, s / 2], Set.mem_univ _⟩ =
      c ⟨!₂[0, 0], Set.mem_univ _⟩ := by
  let s3 : ℝ := Real.sqrt 3
  let s11 : ℝ := Real.sqrt 11
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs11 : s11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hs3_ne : s3 ≠ 0 := by positivity
  let vO : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨!₂[0, 0], Set.mem_univ _⟩
  let vA : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨!₂[s11 / 4 - 1 / (4 * s3), s * (1 / 4 + s11 / (4 * s3))], Set.mem_univ _⟩
  let vB : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨!₂[s11 / 4 + 1 / (4 * s3), s * (1 / 4 - s11 / (4 * s3))], Set.mem_univ _⟩
  let vP : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨!₂[s11 / 2, s / 2], Set.mem_univ _⟩
  have hOA : (UnitDistancePlaneGraph Set.univ).Adj vO vA := moser_adj (by
    field_simp [hs3_ne]
    ring_nf
    rw [hs, hs3, hs11]
    norm_num)
  have hOB : (UnitDistancePlaneGraph Set.univ).Adj vO vB := moser_adj (by
    field_simp [hs3_ne]
    ring_nf
    rw [hs, hs3, hs11]
    norm_num)
  have hAB : (UnitDistancePlaneGraph Set.univ).Adj vA vB := moser_adj (by
    field_simp [hs3_ne]
    ring_nf
    rw [hs, hs3, hs11]
    norm_num)
  have hAP : (UnitDistancePlaneGraph Set.univ).Adj vA vP := moser_adj (by
    field_simp [hs3_ne]
    ring_nf
    rw [hs, hs3, hs11]
    norm_num)
  have hBP : (UnitDistancePlaneGraph Set.univ).Adj vB vP := moser_adj (by
    field_simp [hs3_ne]
    ring_nf
    rw [hs, hs3, hs11]
    norm_num)
  have cOA : (c vO).val ≠ (c vA).val := fun h => c.valid hOA (Fin.ext h)
  have cOB : (c vO).val ≠ (c vB).val := fun h => c.valid hOB (Fin.ext h)
  have cAB : (c vA).val ≠ (c vB).val := fun h => c.valid hAB (Fin.ext h)
  have cAP : (c vA).val ≠ (c vP).val := fun h => c.valid hAP (Fin.ext h)
  have cBP : (c vB).val ≠ (c vP).val := fun h => c.valid hBP (Fin.ext h)
  have hOlt : (c vO).val < m := (c vO).isLt
  have hAlt : (c vA).val < m := (c vA).isLt
  have hBlt : (c vB).val < m := (c vB).isLt
  have hPlt : (c vP).val < m := (c vP).isLt
  change c vP = c vO
  exact Fin.ext (by omega)

theorem HadwigerNelsonAtLeast4 : 4 ≤ χ(ℝ²) := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, le_chromaticNumber_iff_coloring]
  intro m c
  by_contra h
  have hm : m ≤ 3 := by omega
  have hP := moser_diamond_eq_color c hm (s := 1) (by norm_num)
  have hQ := moser_diamond_eq_color c hm (s := -1) (by norm_num)
  have hPQ : (UnitDistancePlaneGraph Set.univ).Adj
      ⟨!₂[Real.sqrt 11 / 2, (1 : ℝ) / 2], Set.mem_univ _⟩
      ⟨!₂[Real.sqrt 11 / 2, (-1 : ℝ) / 2], Set.mem_univ _⟩ := moser_adj (by norm_num)
  exact c.valid hPQ (hP.trans hQ.symm)

end OpenProofs.Erdos508
