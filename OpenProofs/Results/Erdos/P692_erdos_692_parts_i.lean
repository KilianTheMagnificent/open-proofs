import FormalConjectures.ErdosProblems.«692»
import OpenProofs.Results.Erdos.P692_erdos_692_variants_cambie_three

/-!
# `Erdos692.erdos_692.parts.i`

Upstream: `Erdos692.erdos_692.parts.i` (category research solved), `FormalConjectures/ErdosProblems/692.lean` line 71.
Proof idea: Using `OpenProofs.Erdos692.erdos692_exists_density`, choose a density function
`δ : ℕ → ℕ → ℝ` with `∀ a b, IsDelta₁ a b (δ a b)`. By
`OpenProofs.Erdos692.erdos_692.variants.cambie_three`, `δ 3 7 < δ 3 6` and `δ 3 7 < δ 3 8`,
which directly contradicts `UnimodularOn (δ 3) 4` (for any peak `M > 4`, either `M ≤ 7` gives
`δ 3 8 ≤ δ 3 7` by antitonicity on `Ici M`, or `8 ≤ M` gives `δ 3 6 ≤ δ 3 7` by monotonicity
on `Ioc 4 M`).
-/

open Filter
open Erdos692

namespace OpenProofs.Erdos692

theorem erdos_692.parts.i :
    ¬ ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) → ∀ n, UnimodularOn (δ n) (n + 1) := by
  intro hall
  choose δ hδ using OpenProofs.Erdos692.erdos692_exists_density
  have hcambie : δ 3 7 < δ 3 6 ∧ δ 3 7 < δ 3 8 :=
    OpenProofs.Erdos692.erdos_692.variants.cambie_three δ hδ
  obtain ⟨M, -, hmono, hanti⟩ := hall δ hδ 3
  by_cases hM : M ≤ 7
  · have hle : δ 3 8 ≤ δ 3 7 := hanti (Set.mem_Ici.mpr hM) (Set.mem_Ici.mpr (by omega)) (by decide)
    linarith
  · have hle : δ 3 6 ≤ δ 3 7 :=
      hmono ⟨by decide, by omega⟩ ⟨by decide, by omega⟩ (by decide)
    linarith

end OpenProofs.Erdos692
