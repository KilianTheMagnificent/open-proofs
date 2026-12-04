import FormalConjectures.ErdosProblems.«698»
import OpenProofs.Results.Erdos.P698_erdos_698_variants_bergman

/-!
# `Erdos698.erdos_698`

Upstream: `Erdos698.erdos_698` (category research solved), `FormalConjectures/ErdosProblems/698.lean` line 51.
Proof idea: Direct corollary of `OpenProofs.Erdos698.erdos698_bergman_nat`, which gives
`n * (2 ^ i) ^ 2 ≤ 16 * i ^ 3 * g ^ 2`. Since `i ^ 3 ≤ (2 ^ i) ^ 2` for all `i : ℕ`, cancelling
`(2 ^ i) ^ 2 > 0` yields `n ≤ 16 * g ^ 2`, so `h n = Nat.sqrt (n / 16)` satisfies `h n ≤ g` and
`h n → ∞`.
-/

open Filter
open Erdos698

namespace OpenProofs.Erdos698

private lemma erdos698_cube_le_sq_two_pow : ∀ i : ℕ, i ^ 3 ≤ (2 ^ i) ^ 2 := by
  intro i
  induction i with
  | zero => norm_num
  | succ i ih =>
    rcases i with _ | _ | i
    · norm_num
    · norm_num
    · set k := i + 1 + 1
      have hstep : (k + 1) ^ 3 ≤ 4 * k ^ 3 := by
        calc (k + 1) ^ 3 = (i + 3) ^ 3 := by rfl
          _ = i ^ 3 + 9 * i ^ 2 + 27 * i + 27 := by ring
          _ ≤ 4 * i ^ 3 + 24 * i ^ 2 + 48 * i + 32 := by omega
          _ = 4 * k ^ 3 := by dsimp only [k]; ring
      calc (k + 1) ^ 3 ≤ 4 * k ^ 3 := hstep
        _ ≤ 4 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left 4 ih
        _ = (2 ^ (k + 1)) ^ 2 := by rw [pow_succ]; ring

theorem erdos_698 :
    ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧
      ∀ n i j : ℕ, 2 ≤ i → i < j → j ≤ n / 2 →
        h n ≤ Nat.gcd (n.choose i) (n.choose j) := by
  refine ⟨fun n => Nat.sqrt (n / 16), ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨16 * b ^ 2, fun n hn => ?_⟩
    by_contra hlt
    have hs : Nat.sqrt (n / 16) + 1 ≤ b := by omega
    have hlt2 := Nat.lt_succ_sqrt (n / 16)
    have hdiv : b ^ 2 ≤ n / 16 := by omega
    nlinarith
  · intro n i j hi hij hj
    set g := Nat.gcd (n.choose i) (n.choose j)
    have h1 := OpenProofs.Erdos698.erdos698_bergman_nat n i j hi hij hj
    have hcube := erdos698_cube_le_sq_two_pow i
    have h2 : n * (2 ^ i) ^ 2 ≤ (16 * g ^ 2) * (2 ^ i) ^ 2 := by
      calc n * (2 ^ i) ^ 2
          ≤ 16 * i ^ 3 * g ^ 2 := h1
        _ = 16 * g ^ 2 * i ^ 3 := by ring
        _ ≤ 16 * g ^ 2 * (2 ^ i) ^ 2 := Nat.mul_le_mul_left _ hcube
    have h3 : n ≤ 16 * g ^ 2 :=
      Nat.le_of_mul_le_mul_right h2 (pow_pos (pow_pos (by omega : 0 < 2) i) 2)
    have hsq := Nat.sqrt_le (n / 16)
    have hdiv : n / 16 ≤ g ^ 2 := by omega
    nlinarith

end OpenProofs.Erdos698
