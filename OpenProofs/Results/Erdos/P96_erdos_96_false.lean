import FormalConjectures.ErdosProblems.«96»
import OpenProofs.Lib.ConvexUnitDist

/-!
# Disproof of `Erdos96.erdos_96` (variant, tier b)

Reference: `OpenProofs.Statements.Erdos96Neg.erdos_96_false`, the negation of the upstream
statement `Erdos96.erdos_96` (Erdős Problem #96 / Erdős–Moser conjecture on unit distances
determined by the vertices of a convex `n`-gon).

Attribution: Erdős Problems #96 and #97 were disproved in 2026 via the breakthrough work of
OpenAI / Alon–Bloom–Gowers–Litt–Sawin–Shankar–Tsimerman–Wang–Matchett Wood and
Liam Kruer, Jensen Kohlmeyer, and Liam Price (combining middle-levels graphs, products of small
correction rotations, and independent radius perturbations). This file and its companion library
`OpenProofs.Lib.ConvexUnitDist` give a clean-room elementary formalization of the disproof.
-/

open Filter
open EuclideanGeometry
open scoped EuclideanGeometry

namespace OpenProofs.Erdos96

theorem erdos_96_false :
    ¬ ((fun n => (Erdos96.maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let K : ℕ := Nat.floor (max C 0) + 1
  have hCK : C < (K : ℝ) := by
    have h1 : max C 0 < (Nat.floor (max C 0) : ℝ) + 1 :=
      Nat.lt_floor_add_one (max C 0)
    have h2 : C ≤ max C 0 := le_max_left C 0
    have h3 : ((Nat.floor (max C 0) + 1 : ℕ) : ℝ) = (Nat.floor (max C 0) : ℝ) + 1 := by
      push_cast; ring
    rw [← h3] at h1
    exact lt_of_le_of_lt h2 h1
  obtain ⟨P, hcard, hconv, hunit⟩ :=
    OpenProofs.Lib.ConvexUnitDist.exists_convexIndep_high_unitDist K (max N₀ 1)
  have hN₀_le : N₀ ≤ P.card := le_trans (le_max_left N₀ 1) hcard
  have hpos_card : 1 ≤ P.card := le_trans (le_max_right N₀ 1) hcard
  have hmem : unitDistNum P ∈ Erdos96.convexUnitDistanceCounts P.card :=
    ⟨P, rfl, hconv, rfl⟩
  have hle_sup : unitDistNum P ≤ Erdos96.maxConvexUnitDistances P.card :=
    le_csSup (Erdos96.convexUnitDistanceCounts_bddAbove P.card) hmem
  have hbound := hN₀ P.card hN₀_le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hK_le : (K : ℝ) * (P.card : ℝ) ≤ (Erdos96.maxConvexUnitDistances P.card : ℝ) := by
    have h1 : K * P.card ≤ Erdos96.maxConvexUnitDistances P.card := le_trans hunit hle_sup
    exact_mod_cast h1
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos_card)
  nlinarith

end OpenProofs.Erdos96
