import FormalConjectures.WrittenOnTheWallII.GraphConjecture3
import OpenProofs.Lib.SpanningTreeLeaves

/-!
# `WrittenOnTheWallII.GraphConjecture3.conjecture3`

Upstream: `WrittenOnTheWallII.GraphConjecture3.conjecture3` (category research solved), `FormalConjectures/WrittenOnTheWallII/GraphConjecture3.lean` line 46.
Proof idea: Pick a vertex `v₀` attaining `MaxTemp G = deg(v₀) / (n - deg(v₀))`. Extending `{v₀}`
to a maximum-size independent set `D` containing `v₀` yields an independent dominating set disjoint
from `N(v₀)`, whence `G.indepDominationNumber ≤ |D| ≤ n - deg(v₀)`. Meanwhile, extending the star
centered at `v₀` via `OpenProofs.Lib.degree_le_Ls` gives `deg(v₀) ≤ Ls G`. Multiplying gives
`G.indepDominationNumber * MaxTemp G ≤ (n - deg(v₀)) * (deg(v₀) / (n - deg(v₀))) = deg(v₀) ≤ Ls G`.
-/

universe u

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture3

namespace OpenProofs.WrittenOnTheWallII.GraphConjecture3

variable {α : Type u} [Fintype α] [DecidableEq α]

theorem conjecture3 {G : SimpleGraph α} [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) :
    G.indepDominationNumber * MaxTemp G ≤ Ls G := by
  have hmem_max : MaxTemp G ∈ Finset.univ.image (temp_v G) :=
    Finset.max'_mem (Finset.univ.image (temp_v G)) (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨v₀, -, hv₀⟩ := Finset.mem_image.mp hmem_max
  have hlt : G.degree v₀ < Fintype.card α := G.degree_lt_card_verts v₀
  have hMT : MaxTemp G = (G.degree v₀ : ℝ) / ((Fintype.card α : ℝ) - (G.degree v₀ : ℝ)) := by
    rw [← hv₀, temp_v, if_neg (by omega)]
  -- Extend `{v₀}` to a maximal independent set `D` containing `v₀`.
  let cand : Finset (Finset α) :=
    Finset.univ.powerset.filter fun s => v₀ ∈ s ∧ G.IsIndepSet (s : Set α)
  have hcand_ne : cand.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.mem_singleton_self v₀, ?_⟩⟩
    simp [SimpleGraph.IsIndepSet]
  obtain ⟨D, hD_mem, hD_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  obtain ⟨-, hv₀D, hD_indep⟩ := Finset.mem_filter.mp hD_mem
  have hD_dom : G.IsDominating (D : Set α) := by
    intro w
    by_cases hwD : w ∈ D
    · exact Or.inl hwD
    · right
      by_contra hno
      have hins_indep : G.IsIndepSet ((insert w D : Finset α) : Set α) := by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxD <;> rcases hy with rfl | hyD
        · exact hxy rfl
        · exact hno ⟨y, hyD, hadj⟩
        · exact hno ⟨x, hxD, hadj.symm⟩
        · exact hD_indep hxD hyD hxy hadj
      have hins_mem : insert w D ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.mem_insert_of_mem hv₀D, hins_indep⟩
      have hle := hD_max (insert w D) hins_mem
      rw [Finset.card_insert_of_notMem hwD] at hle
      omega
  have hi_le_D : G.indepDominationNumber ≤ D.card :=
    Nat.sInf_le ⟨D, ⟨hD_indep, hD_dom, rfl⟩⟩
  have hdisj : Disjoint D (G.neighborFinset v₀) := by
    rw [Finset.disjoint_left]
    intro w hwD hwn
    have hadj : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp hwn
    exact hD_indep hv₀D hwD hadj.ne hadj
  have hsum_le : D.card + G.degree v₀ ≤ Fintype.card α := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hi_real : (G.indepDominationNumber : ℝ) ≤ (Fintype.card α : ℝ) - (G.degree v₀ : ℝ) := by
    have h1 : G.indepDominationNumber + G.degree v₀ ≤ Fintype.card α := by omega
    have h2 : (G.indepDominationNumber : ℝ) + (G.degree v₀ : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast h1
    exact le_sub_iff_add_le.mpr h2
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) - (G.degree v₀ : ℝ) := by
    have hlt_r : (G.degree v₀ : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hlt
    exact sub_pos.mpr hlt_r
  have hdeg_nonneg : (0 : ℝ) ≤ (G.degree v₀ : ℝ) := Nat.cast_nonneg _
  have hdeg_Ls : (G.degree v₀ : ℝ) ≤ Ls G := OpenProofs.Lib.degree_le_Ls G h_conn v₀
  calc
    (G.indepDominationNumber : ℝ) * MaxTemp G
        = (G.indepDominationNumber : ℝ) *
            ((G.degree v₀ : ℝ) / ((Fintype.card α : ℝ) - (G.degree v₀ : ℝ))) := by rw [hMT]
    _ ≤ ((Fintype.card α : ℝ) - (G.degree v₀ : ℝ)) *
            ((G.degree v₀ : ℝ) / ((Fintype.card α : ℝ) - (G.degree v₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hi_real (div_nonneg hdeg_nonneg hpos.le)
    _ = (G.degree v₀ : ℝ) := mul_div_cancel₀ _ (ne_of_gt hpos)
    _ ≤ Ls G := hdeg_Ls

end OpenProofs.WrittenOnTheWallII.GraphConjecture3
