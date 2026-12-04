import FormalConjectures.ErdosProblems.«1008»
import OpenProofs.Results.Erdos.P1008_erdos_1008

/-!
# `Erdos1008.erdos_1008.variants.lower_bound`

Upstream: `Erdos1008.erdos_1008.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/1008.lean` line 78.
Proof idea: Immediate corollary of the stronger `m^(2/3)` bound in `OpenProofs.Results.Erdos.P1008_erdos_1008`: for any graph `G`, `m = G.edgeSet.ncard` is either `0` (where both `m^(1/2)` and `m^(2/3)` vanish) or `≥ 1` (where `m^(1/2) ≤ m^(2/3)`).
-/

open SimpleGraph
open Erdos1008

namespace OpenProofs.Erdos1008

theorem erdos_1008.variants.lower_bound :
    ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc, hmain⟩ := OpenProofs.Erdos1008.erdos_1008
  refine ⟨c, hc, fun V _ G => ?_⟩
  obtain ⟨H, hHG, hfree, hcard⟩ := hmain V G
  refine ⟨H, hHG, hfree, le_trans ?_ hcard⟩
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rcases Nat.eq_zero_or_pos G.edgeSet.ncard with h0 | hpos
  · simp [h0]
  · have hge1 : (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hpos
    exact Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)

end OpenProofs.Erdos1008
