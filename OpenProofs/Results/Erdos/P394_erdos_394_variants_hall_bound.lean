import FormalConjectures.ErdosProblems.«394»
import OpenProofs.Lib.LogSavingComparison
import OpenProofs.Lib.P394Imported.FirstQuestionBundle

/-!
# `Erdos394.erdos_394.variants.hall_bound`

Upstream: `Erdos394.erdos_394.variants.hall_bound` (category research solved), `FormalConjectures/ErdosProblems/394.lean` line 91.
Proof idea: The verified finite-sieve bound saves a positive power of log x.
The logarithm grows more slowly than every positive power, so this implies the
weaker iterated-log bound. Restrict the real-cutoff estimate along natural cast
and unfold the source witness-sum definitions.
-/

open Nat Filter Finset
open scoped Asymptotics Topology Nat
open Erdos394

namespace OpenProofs.Erdos394

theorem erdos_394.variants.hall_bound :
    (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) ≪
    (fun x ↦ x ^ 2 * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) := by
  obtain ⟨c, hc, h⟩ := OpenProofs.Lib.P394Imported.erdos394_first_question_proved
  have hb := h.trans (OpenProofs.Lib.LogSavingComparison.ls_power_to_iteratedLog hc)
  have hnat := hb.comp_tendsto (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop)
  simpa only [OpenProofs.Lib.P394Imported.Tsum, OpenProofs.Lib.P394Imported.t,
    OpenProofs.Lib.P394Imported.consecutiveProduct, _root_.Erdos394.t,
    Function.comp_def, Nat.floor_natCast, Nat.floor_nat, id_eq] using hnat

end OpenProofs.Erdos394
