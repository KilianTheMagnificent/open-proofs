import FormalConjectures.ErdosProblems.«1034»
import OpenProofs.Results.Erdos.P1034_erdos_1034_variants_upper_bound

/-!
# `Erdos1034.erdos_1034`

Upstream: `Erdos1034.erdos_1034` (category research solved), `FormalConjectures/ErdosProblems/1034.lean` line 56.
Proof idea: Immediate corollary of `OpenProofs.Erdos1034.erdos_1034.variants.upper_bound` with
`ε = 1 / 30`: for sufficiently large `n ≥ 1`, there exists `G` on `Fin n` with `e(G) > n^2 / 4`
such that every triangle `T` and set `Y` with `JoinedToTwo G T Y` satisfies
`|Y| ≤ (2 - √(5/2) + 1/30) n < (1/2 - 1/30) n` since `(47 / 30)^2 = 2209 / 900 < 5 / 2`.
-/

open Filter
open Erdos1034

namespace OpenProofs.Erdos1034

theorem erdos_1034 :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) →
        ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
          JoinedToTwo G T Y ∧ (1 / 2 - ε) * (n : ℝ) < (Y.card : ℝ) := by
  intro hconj
  have h1 := hconj (1 / 30) (by norm_num)
  have h2 := OpenProofs.Erdos1034.erdos_1034.variants.upper_bound (1 / 30) (by norm_num)
  obtain ⟨n, hn1, hlb, ⟨G, hedge, hub⟩⟩ :=
    ((eventually_ge_atTop 1).and (h1.and h2)).exists
  obtain ⟨T, hT, Y, hY, hYgt⟩ := hlb G hedge
  have hYle := hub T hT Y hY
  have hsqrt : (47 / 30 : ℝ) < Real.sqrt (5 / 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  nlinarith

end OpenProofs.Erdos1034
