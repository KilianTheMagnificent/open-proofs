import FormalConjectures.ErdosProblems.«1008»
import OpenProofs.Results.Erdos.P1008_erdos_1008_variants_folkman

/-!
# `Erdos1008.erdos_1008.variants.three_quarters`

Upstream: `Erdos1008.erdos_1008.variants.three_quarters` (category research solved), `FormalConjectures/ErdosProblems/1008.lean` line 57.
Proof idea: Direct consequence of Folkman's counterexample (`OpenProofs.Results.Erdos.P1008_erdos_1008_variants_folkman`). Suppose `c > 0` works for every finite graph with exponent `3 / 4`. Choose an integer `n ≥ 1` with `c * n ^ (1 / 4) > 2`, i.e., `n > (2 / c) ^ 4`, and apply the hypothesis to `G = K_{n, n^2}` (which has `n ^ 3` edges). The resulting `C_4`-free subgraph `H ≤ G` has at least `c * (n ^ 3) ^ (3 / 4) = c * n ^ (9 / 4) > 2 * n ^ 2 ≥ n ^ 2 + n.choose 2` edges, contradicting Folkman's theorem that every subgraph of `K_{n, n^2}` with more than `n ^ 2 + n.choose 2` edges contains `C_4`.
-/

open SimpleGraph
open Erdos1008

namespace OpenProofs.Erdos1008

theorem erdos_1008.variants.three_quarters :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  rintro ⟨c, hc, hmain⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / c) ^ 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn_nat_pos : 0 < n := by exact_mod_cast hn_pos
  have hfolk := OpenProofs.Erdos1008.erdos_1008.variants.folkman n
  obtain ⟨H, hHG, hfree, hcard⟩ :=
    hmain (Fin n ⊕ Fin (n ^ 2)) (completeBipartiteGraph (Fin n) (Fin (n ^ 2)))
  rw [hfolk.1] at hcard
  have hpow_eq : ((n ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add hn_pos]
    congr 1
    norm_num
  have hquarter : 2 / c < (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((2 / c) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) (by simpa [Real.rpow_natCast] using hn) (by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h1
  have hc_mul : 2 < c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have := mul_lt_mul_of_pos_left hquarter hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hgt_2n2 : 2 * (n : ℝ) ^ 2 < (H.edgeSet.ncard : ℝ) := by
    have h1 : 2 * (n : ℝ) ^ 2 < c * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hc_mul (by positivity)
    have h2 : c * ((n ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = c * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by
      rw [hpow_eq, Real.rpow_two]
      ring
    linarith
  have hchoose_le : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
    rw [sq]
    omega
  have hsum_le : ((n ^ 2 + n.choose 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have : n ^ 2 + n.choose 2 ≤ 2 * n ^ 2 := by omega
    exact_mod_cast this
  have hgt_nat : n ^ 2 + n.choose 2 < H.edgeSet.ncard := by
    have hltR : ((n ^ 2 + n.choose 2 : ℕ) : ℝ) < (H.edgeSet.ncard : ℝ) := lt_of_le_of_lt hsum_le hgt_2n2
    exact_mod_cast hltR
  exact hfree (hfolk.2 H hHG hgt_nat)

end OpenProofs.Erdos1008
