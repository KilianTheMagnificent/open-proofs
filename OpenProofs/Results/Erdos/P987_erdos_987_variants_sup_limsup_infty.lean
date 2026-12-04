import FormalConjectures.ErdosProblems.«987»
import OpenProofs.Results.Erdos.P987_erdos_987_parts_i

/-!
# `Erdos987.erdos_987.variants.sup_limsup_infty`

Upstream: `Erdos987.erdos_987.variants.sup_limsup_infty` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 83.
Proof idea: Immediate corollary of `OpenProofs.Erdos987.erdos_987.parts.i`. For every `k`,
`A x k = limsup_{n → ∞} ‖∑_{j < n} e(k x_j)‖ ≤ ⨆ n, ‖∑_{j < n} e(k x_j)‖`, so taking `limsup`
over `k` gives `⊤ = limsup_k A x k ≤ limsup_k ⨆ n, ‖∑_{j < n} e(k x_j)‖`, forcing equality with `⊤`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

theorem erdos_987.variants.sup_limsup_infty
    (x : ℕ → ℝ) (hx : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1) :
    atTop.limsup (fun k : ℕ =>
      ⨆ n : ℕ, ((‖∑ j ∈ range n, e ((k : ℝ) * x j)‖ : ℝ) : EReal)) = ⊤ := by
  have hle : ∀ k : ℕ, A x k ≤
      ⨆ n : ℕ, ((‖∑ j ∈ range n, e ((k : ℝ) * x j)‖ : ℝ) : EReal) := by
    intro k
    refine Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n => ?_)
    exact le_iSup (fun m : ℕ => ((‖∑ j ∈ range m, e ((k : ℝ) * x j)‖ : ℝ) : EReal)) n
  have htop : (⊤ : EReal) ≤ atTop.limsup (fun k : ℕ =>
      ⨆ n : ℕ, ((‖∑ j ∈ range n, e ((k : ℝ) * x j)‖ : ℝ) : EReal)) := by
    rw [← OpenProofs.Erdos987.erdos_987.parts.i x hx]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hle)
  exact top_le_iff.mp htop

end OpenProofs.Erdos987
