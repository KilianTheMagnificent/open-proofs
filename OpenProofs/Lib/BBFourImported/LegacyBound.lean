import OpenProofs.Lib.BBFourImported.MathlibBridge
import OpenProofs.Lib.BBFourImported.Certificates.Chunk002Part02Part02Part07

/-! The time bound for one completely checked four-state prefix. -/

namespace OpenProofs.Lib.BBFourImported
open BB4 BB4.Certificates

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem bb4PrefixRadoTime (machine : Machine 4)
    (h0 : machine.transition 0 false = a05.toAction)
    (h1 : machine.transition 1 false = a02.toAction)
    (h2 : machine.transition 2 false = a08.toAction)
    (h3 : machine.transition 1 true = a03.toAction)
    (steps : Nat) (hHalted : (machine.run steps).state = none) :
    (machine.run 107).state = none := by
  let table := thirdTableA02A08.set a05.next true a03
  let cfg := stepGo beforeFourthA02A08 a03
  have hCheck : TNF.checkFrom leaf 102 4 table cfg = true :=
    fourthBranchA02A08_a03
  have hInv : TNF.PrefixInvariant 4 table cfg := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro state bit action _
      exact ⟨state.isLt, action.next.isLt⟩
    · intro state _
      exact state.isLt
  have hTable : table.Agrees machine := by
    exact PTable.set_agrees
      (PTable.set_agrees
        (PTable.set_agrees
          (PTable.set_agrees (PTable.empty_agrees machine) h0.symm)
          h1.symm) h2.symm) h3.symm
  have hRun : machine.run 5 = cfg := by
    simp [Machine.run, Machine.step, initial, startState, cfg,
      beforeFourthA02A08, stepGo, stepAction, GoAction.toAction,
      h0, h1, h2, h3, a05, a02, a08, a03,
      Tape.read, Tape.write, Move.apply]
  have hLater : (machine.runFrom cfg steps).state = none := by
    rw [← hRun, ← Machine.run_add_eq_runFrom, Nat.add_comm 5 steps,
      Machine.run_add_eq_runFrom,
      Machine.runFrom_of_halted machine (machine.run steps) hHalted]
    exact hHalted
  have hEnd := TNF.bb4CheckFromHalted leaf_sound 102 4 table cfg machine
    hCheck hInv hTable ⟨5, hRun.symm⟩ steps hLater
  have hEq := Machine.run_add_eq_runFrom machine 5 102
  rw [hRun] at hEq
  exact (congrArg Config.state hEq).trans hEnd

theorem bb4PrefixMathlibTime (machine : Turing.BusyBeaver.Machine Bool (Fin 4))
    (h0 : machine 0 false = some (some 1, ⟨false, .right⟩))
    (h1 : machine 1 false = some (some 2, ⟨false, .left⟩))
    (h2 : machine 2 false = some (some 0, ⟨true, .left⟩))
    (h3 : machine 1 true = some (some 3, ⟨false, .left⟩))
    (hHalts : machine.IsHalting) : machine.haltingNumber ≤ 107 := by
  obtain ⟨steps, hSteps⟩ := bb4RadoEventuallyHalts machine hHalts
  have hEnd := bb4PrefixRadoTime (bb4RadoOfMachine machine)
    (by simp [bb4RadoOfMachine, h0, a05, GoAction.toAction])
    (by simp [bb4RadoOfMachine, h1, a02, GoAction.toAction])
    (by simp [bb4RadoOfMachine, h2, a08, GoAction.toAction])
    (by simp [bb4RadoOfMachine, h3, a03, GoAction.toAction])
    steps hSteps
  exact sInf_le ⟨107, bb4HaltsAfterOfRado machine 107 hEnd, rfl⟩

end OpenProofs.Lib.BBFourImported
