import FormalConjectures.ErdosProblems.«669»
import OpenProofs.Lib.OrchardCubic

/-!
# `Erdos669.erdos_669.variants.k_two`

Upstream: `Erdos669.erdos_669.variants.k_two` (category research solved), `FormalConjectures/ErdosProblems/669.lean` line 191.
Proof idea: The parabola construction in `OpenProofs.Lib.exists_parabola_finset` gives an `n`-point
set with `n.choose 2` ordinary lines, showing `n.choose 2 ≤ maxLinesExactly 2 n ≤ maxLinesAtLeast 2 n`.
The double-counting upper bound `OpenProofs.Lib.card_lines_mul_choose_two_le` with `k = 2` gives
`maxLinesAtLeast 2 n ≤ n.choose 2`.
-/

open Filter
open scoped Topology EuclideanGeometry
open Erdos669

namespace OpenProofs.Erdos669

theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  have hlo : n.choose 2 ≤ maxLinesExactly 2 n := by
    obtain ⟨S, hScard, hSlines⟩ := OpenProofs.Lib.exists_parabola_finset n
    exact le_csSup (lineCountsExactly_bddAbove 2 n) ⟨S, hScard, hSlines⟩
  have hmid : maxLinesExactly 2 n ≤ maxLinesAtLeast 2 n :=
    erdos_669.variants.exactly_le_atLeast 2 n
  have hhi : maxLinesAtLeast 2 n ≤ n.choose 2 := by
    refine csSup_le' ?_
    rintro _ ⟨S, rfl, rfl⟩
    have hup := OpenProofs.Lib.card_lines_mul_choose_two_le S 2
      (linesWithAtLeastPointsFor 2 (S : Set ℝ²))
      (fun L hL => by
        obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
        exact ⟨p, Finset.mem_coe.1 hp, q, Finset.mem_coe.1 hq, hpq, rfl⟩)
      (fun L hL => hL.2)
    simpa using hup.2
  exact ⟨by omega, by omega⟩

end OpenProofs.Erdos669
