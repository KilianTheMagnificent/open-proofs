import FormalConjectures.ErdosProblems.«394»
import OpenProofs.Lib.P394Imported.FirstQuestionBundle

/-!
# `Erdos394.erdos_394.parts.i`

Upstream: `Erdos394.erdos_394.parts.i` (category research solved), `FormalConjectures/ErdosProblems/394.lean` line 69.
Proof idea: Use the licensed finite-sieve proof with logarithmic saving exponent
1/2048. Restrict its real-cutoff bound along natural cast tending to infinity,
then unfold its least-positive-witness and summatory definitions to the current
upstream definitions.
-/

open Nat Filter Finset
open scoped Asymptotics Topology Nat
open Erdos394

namespace OpenProofs.Erdos394

theorem erdos_394.parts.i :
    ∃ c > (0 : ℝ), (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
    (t 2 n : ℝ)) ≪ (fun x ↦ x ^ 2 / (Real.log x) ^ c) := by
  obtain ⟨c, hc, h⟩ := OpenProofs.Lib.P394Imported.erdos394_first_question_proved
  refine ⟨c, hc, ?_⟩
  have hnat := h.comp_tendsto (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop)
  simpa only [OpenProofs.Lib.P394Imported.Tsum, OpenProofs.Lib.P394Imported.t,
    OpenProofs.Lib.P394Imported.consecutiveProduct, _root_.Erdos394.t,
    Function.comp_def, Nat.floor_natCast, Nat.floor_nat, id_eq] using hnat

end OpenProofs.Erdos394
