import OpenProofs.Lib.BBFourImported.BB4.Leaf
import OpenProofs.Lib.BBFourImported.BB4.TNFRoot

/-! Adapted from VladimirReshetnikov/ProveIt, commit
1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0.
Source: BusyBeaver/BB4/Certificates/Common.lean. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-
  BusyBeaver/BB4/Certificates/Common.lean

  Shared action names and the first two explicit TNF search levels for the
  kernel-sharded four-state coverage certificate.
-/



namespace OpenProofs.Lib
namespace BBFourImported
namespace BB4
namespace Certificates

private noncomputable abbrev A : Fin 4 := 0
private noncomputable abbrev B : Fin 4 := 1
private noncomputable abbrev C : Fin 4 := 2
private noncomputable abbrev D : Fin 4 := 3

noncomputable def a00 : GoAction := { write := false, move := .left, next := A }
noncomputable def a01 : GoAction := { write := false, move := .left, next := B }
noncomputable def a02 : GoAction := { write := false, move := .left, next := C }
noncomputable def a03 : GoAction := { write := false, move := .left, next := D }
noncomputable def a04 : GoAction := { write := false, move := .right, next := A }
noncomputable def a05 : GoAction := { write := false, move := .right, next := B }
noncomputable def a06 : GoAction := { write := false, move := .right, next := C }
noncomputable def a07 : GoAction := { write := false, move := .right, next := D }
noncomputable def a08 : GoAction := { write := true, move := .left, next := A }
noncomputable def a09 : GoAction := { write := true, move := .left, next := B }
noncomputable def a10 : GoAction := { write := true, move := .left, next := C }
noncomputable def a11 : GoAction := { write := true, move := .left, next := D }
noncomputable def a12 : GoAction := { write := true, move := .right, next := A }
noncomputable def a13 : GoAction := { write := true, move := .right, next := B }
noncomputable def a14 : GoAction := { write := true, move := .right, next := C }
noncomputable def a15 : GoAction := { write := true, move := .right, next := D }

theorem actionList_eq :
    actionList =
      [a00, a01, a02, a03, a04, a05, a06, a07,
       a08, a09, a10, a11, a12, a13, a14, a15] :=
  rfl

theorem canonicalActions_one_eq :
    TNF.canonicalActions 1 = [a00, a01, a04, a05, a08, a09, a12, a13] := by
  decide

theorem canonicalActions_two_eq :
    TNF.canonicalActions 2 =
      [a00, a01, a02, a04, a05, a06, a08, a09, a10, a12, a13, a14] := by
  decide

theorem canonicalActions_three_eq :
    TNF.canonicalActions 3 =
      [a00, a01, a02, a03, a04, a05, a06, a07,
       a08, a09, a10, a11, a12, a13, a14, a15] := by
  decide

theorem canonicalActions_four_eq :
    TNF.canonicalActions 4 =
      [a00, a01, a02, a03, a04, a05, a06, a07,
       a08, a09, a10, a11, a12, a13, a14, a15] := by
  decide

theorem rootActions_eq : TNF.rootActions = [a04, a05, a12, a13] := by
  decide

/-- The TNF subtree below one continuing root action. -/
noncomputable def rootBranch (action : GoAction) : Bool :=
  TNF.checkFrom leaf 106 (TNF.grow 1 action)
    (PTable.empty.set A false action) (stepGo (initial 4) action)

/-- The subtree below the fresh blank-read slot reached immediately after a
root action targeting `B`. -/
noncomputable def secondBranch (first second : GoAction) : Bool :=
  TNF.checkFrom leaf 105 (TNF.grow (TNF.grow 1 first) second)
    ((PTable.empty.set A false first).set first.next false second)
    (stepGo (stepGo (initial 4) first) second)

end Certificates
end BB4
end BBFourImported
end OpenProofs.Lib
