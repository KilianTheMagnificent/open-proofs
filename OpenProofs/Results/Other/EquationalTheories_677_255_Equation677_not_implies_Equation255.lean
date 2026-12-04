import FormalConjectures.Other.EquationalTheories_677_255
import OpenProofs.Lib.Equational677Countermodel

/-!
# `EquationalTheories_677_255.Equation677_not_implies_Equation255`

Upstream: `EquationalTheories_677_255.Equation677_not_implies_Equation255` (category research solved), `FormalConjectures/Other/EquationalTheories_677_255.lean` line 48.
Proof idea: extend a finite partial operation on the natural numbers by fresh elements, preserving the five closure rules. Complete all input pairs in order. The resulting magma satisfies Equation677 while the seed equations 1 ◇ 1 = 2 and 2 ◇ 1 = 2 violate Equation255. This adapts the Equational Theories project construction; see docs/equational-677-port.md.
-/

open EquationalTheories_677_255

namespace OpenProofs.EquationalTheories_677_255

theorem Equation677_not_implies_Equation255 :
    ∃ (G : Type) (_ : Magma G), Equation677 G ∧ ¬ Equation255 G := by
  exact OpenProofs.Lib.Eq677.op_counterexample

end OpenProofs.EquationalTheories_677_255
