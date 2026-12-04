import FormalConjectures.ErdosProblems.«1050»
import OpenProofs.Results.Erdos.P1049_erdos_1049_variants_geq_2_integer

/-!
# `Erdos1050.erdos_1050.variants.two_pow_sub_one`

Upstream: `Erdos1050.erdos_1050.variants.two_pow_sub_one` (category research solved), `FormalConjectures/ErdosProblems/1050.lean` line 61.
Proof idea: Direct corollary of `OpenProofs.Erdos1049.erdos_1049.variants.geq_2_integer` at `t = 2`,
reindexing the series between `ℕ+` and `ℕ` via `n ↦ ⟨n + 1, Nat.succ_pos n⟩`.
-/

open Erdos1050

namespace OpenProofs.Erdos1050

theorem erdos_1050.variants.two_pow_sub_one :
    Irrational (∑' n : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1)) := by
  have h := OpenProofs.Erdos1049.erdos_1049.variants.geq_2_integer 2 (by norm_num)
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun n => (n : ℕ) - 1
      left_inv := fun n => by simp
      right_inv := fun n => Subtype.ext (Nat.sub_add_cancel n.pos) }
  have heq : (∑' n : ℕ+, (1 : ℝ) / (((2 : ℤ) : ℝ) ^ (n : ℕ) - 1)) =
      ∑' n : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1) := by
    rw [← e.tsum_eq]
    apply tsum_congr
    intro n
    change (1 : ℝ) / (((2 : ℤ) : ℝ) ^ (n + 1) - 1) = (1 : ℝ) / ((2 : ℝ) ^ (n + 1) - 1)
    norm_num
  rw [heq] at h
  exact h

end OpenProofs.Erdos1050
