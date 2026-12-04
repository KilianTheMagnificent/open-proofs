import FormalConjectures.ErdosProblems.«712»
import OpenProofs.Results.Erdos.P712_erdos_712_variants_graph_case

/-!
# `Erdos712.erdos_712.variants.graph_case_div_sq`

Upstream: `Erdos712.erdos_712.variants.graph_case_div_sq` (category research solved), `FormalConjectures/ErdosProblems/712.lean` line 73.
Proof idea: For `n ≥ 2`, `(Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n ^ 2` factors as
`((n.choose 2 : ℝ) / n ^ 2) * ((Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2)`.
Since `(n.choose 2 : ℝ) / n ^ 2 = (1 / 2) * (1 - 1 / n) → 1 / 2` and the second factor tends to
`1 - 1 / (k - 1)` by `OpenProofs.Erdos712.erdos_712.variants.graph_case`, their product tends to
`(1 / 2) * (1 - 1 / (k - 1))`.
-/

open Filter Asymptotics
open scoped Topology
open Erdos712

namespace OpenProofs.Erdos712

theorem erdos_712.variants.graph_case_div_sq (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1)))) := by
  have hgraph :
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ))
        atTop (𝓝 (1 - 1 / ((k : ℝ) - 1))) :=
    OpenProofs.Erdos712.erdos_712.variants.graph_case k hk
  have hratio :
      Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 - 1 / (n : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsub
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hchoose2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
    have hchoose2R : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hR : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hchoose2
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hR
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hchoose2R]
    field_simp <;> ring
  have hprod := hratio.mul hgraph
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hc_pos : 0 < n.choose 2 := Nat.choose_pos hn
  have hc_ne : (n.choose 2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc_pos).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp <;> ring

end OpenProofs.Erdos712
