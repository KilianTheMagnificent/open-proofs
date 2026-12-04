import FormalConjectures.ErdosProblems.«1022»
import OpenProofs.Lib.PropertyBCounterexample

/-!
# `Erdos1022.erdos_1022.variants.lt_two`

Upstream: `Erdos1022.erdos_1022.variants.lt_two` (category research solved), `FormalConjectures/ErdosProblems/1022.lean` line 71.
Proof idea: a finite tagged-vertex construction has no valid two-coloring, while every induced nonempty vertex set contains fewer than twice as many edges as vertices. Mapping the construction into the natural numbers contradicts the defining coloring property whenever c is at least two. The parameter max t 1 covers every edge-size threshold.
-/

open Erdos1022
open Finset OpenProofs.Lib.PropertyBCounterexample

namespace OpenProofs.Erdos1022

theorem erdos_1022.variants.lt_two :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  classical
  intro t c hc
  by_contra! hge
  let m := max t 1
  have hm : 0 < m := by omega
  obtain ⟨f, hf⟩ := exists_injective_nat (Vertex m)
  let e : Vertex m ↪ ℕ := ⟨f, hf⟩
  let F := (family m).image (fun A => A.map e)
  have hcolor : F.HasPropertyB := by
    apply hc F
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      rw [card_map, family_uniform m hB]
      omega
    · intro X hX
      have hstrict := op_map_strict_density e (family m)
        (fun A hA => card_pos.mp (by rw [family_uniform m hA]; omega))
        (family_strict_density m hm) X hX
      have hr : ((F.hypergraphInduce X).card : ℝ) < 2 * (X.card : ℝ) := by
        exact_mod_cast hstrict
      exact hr.trans_le (mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg _))
  exact family_not_propertyB m hm (op_pullback_propertyB e (family m) hcolor)

end OpenProofs.Erdos1022
