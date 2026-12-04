import FormalConjectures.Paper.MonochromaticQuantumGraph
import OpenProofs.Lib.MonochromaticQuantumGraph6x3Normal

/-! The six-vertex obstruction and its transfer to larger colour sets and other coefficients. -/

open MonochromaticQuantumGraph

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3

theorem noComplexThree : ¬ ∃ W : WeightsN 6 3 ℂ, EqSystemN 6 3 W := by
  rintro ⟨W, hW⟩
  exact Matchings.threeColorsImpossible W hW

/-- Keep the selected colours and apply the coefficient map to each edge weight. -/
def pullWeights {N d D : ℕ} {K L : Type} [Semiring K] [Semiring L]
    (colors : Fin d ↪ Fin D) (f : K →+* L) (W : WeightsN N D K) : WeightsN N d L :=
  fun e => f (W ⟨e.u, e.v, colors e.i, colors e.j⟩)

private theorem pullMatching {N d D : ℕ} {K L : Type} [Semiring K] [Semiring L]
    (colors : Fin d ↪ Fin D) (f : K →+* L) (W : WeightsN N D K) (ι : V N → Fin d) :
    ∀ n vs, pmSumListAux (pullWeights colors f W) ι n vs =
      f (pmSumListAux W (colors ∘ ι) n vs)
  | 0, _ => (map_one f).symm
  | 1, _ => (map_zero f).symm
  | _ + 2, [] => (map_one f).symm
  | _ + 2, [_] => (map_zero f).symm
  | n + 2, v :: w :: ws => by
    simp only [pmSumListAux, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply, map_mul]
    rw [pullMatching colors f W ι n]
    rfl

/-- A solution remains a solution after restricting colours and mapping coefficients. -/
theorem pullSolution {N d D : ℕ} {K L : Type} [Semiring K] [Semiring L]
    (colors : Fin d ↪ Fin D) (f : K →+* L) {W : WeightsN N D K}
    (hW : EqSystemN N D W) : EqSystemN N d (pullWeights colors f W) := by
  intro ι
  have hmono : allEqual (colors ∘ ι) ↔ allEqual ι := by
    simp only [allEqual, allEqualList, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
  change pmSumListAux _ ι _ _ = _
  rw [pullMatching]
  change f (pmSumN N D W (colors ∘ ι)) = _
  rw [hW, if_congr hmono rfl rfl]
  split <;> simp

/-- Any hypothetical solution at a larger colour count gives a complex three-colour solution. -/
theorem noSolutionFromComplexThree {K : Type} [Semiring K] (f : K →+* ℂ)
    (core : ¬ ∃ W : WeightsN 6 3 ℂ, EqSystemN 6 3 W) (D : ℕ) (hD : 3 ≤ D) :
    ¬ ∃ W : WeightsN 6 D K, EqSystemN 6 D W := by
  rintro ⟨W, hW⟩
  exact core ⟨_, pullSolution (Fin.castLEEmb hD) f hW⟩

theorem noTrinaryFromComplexThree
    (core : ¬ ∃ W : WeightsN 6 3 ℂ, EqSystemN 6 3 W) (D : ℕ) (hD : 3 ≤ D) :
    ¬ ∃ W : WeightsN 6 D ℤ, (∀ e, W e = -1 ∨ W e = 0 ∨ W e = 1) ∧ EqSystemN 6 D W := by
  rintro ⟨W, _, hW⟩
  exact noSolutionFromComplexThree (Int.castRingHom ℂ) core D hD ⟨W, hW⟩

end OpenProofs.Lib.MonochromaticQuantumGraph6x3
