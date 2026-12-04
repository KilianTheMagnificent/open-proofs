import FormalConjectures.ErdosProblems.«669»
import OpenProofs.Lib.OrchardCubic

/-!
# `Erdos669.erdos_669.variants.upper_bound`

Upstream: `Erdos669.erdos_669.variants.upper_bound` (category research solved), `FormalConjectures/ErdosProblems/669.lean` line 229.
Proof idea: By `OpenProofs.Lib.card_lines_mul_choose_two_le`, every `n`-point set `S` satisfies
`(linesWithAtLeastPointsFor k S).ncard * k.choose 2 ≤ n.choose 2`, since pairs of points on distinct
lines are disjoint. Taking the supremum over `S` and dividing by `k.choose 2 > 0` yields the bound.
-/

open Filter
open scoped Topology EuclideanGeometry
open Erdos669

namespace OpenProofs.Erdos669

theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  have hk2 : 0 < k.choose 2 := Nat.choose_pos hk
  have hnat : maxLinesAtLeast k n ≤ n.choose 2 / k.choose 2 := by
    refine csSup_le' ?_
    rintro _ ⟨S, rfl, rfl⟩
    rw [Nat.le_div_iff_mul_le hk2]
    exact (OpenProofs.Lib.card_lines_mul_choose_two_le S k
      (linesWithAtLeastPointsFor k (S : Set ℝ²))
      (fun L hL => by
        obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
        exact ⟨p, Finset.mem_coe.1 hp, q, Finset.mem_coe.1 hq, hpq, rfl⟩)
      (fun L hL => hL.2)).2
  have hmul : maxLinesAtLeast k n * k.choose 2 ≤ n.choose 2 :=
    (Nat.mul_le_mul_right (k.choose 2) hnat).trans (Nat.div_mul_le_self _ _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk2)]
  exact_mod_cast hmul

end OpenProofs.Erdos669
