import OpenProofs.Lib.BBFourImported.BB4.Guided

/-! Time soundness of the four-state certificate checker.
The induction follows the score-soundness proofs in ProveIt commit
1e262d7dfd52b7303b313c10d9504d46c1a60768, MIT-0,
Copyright 2026 ProveIt Contributors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace OpenProofs.Lib.BBFourImported.BB4
namespace TNF

theorem bb4CheckFromHalted {leaf : PTable -> Config 4 -> Bool}
    (hLeaf : LeafSound leaf) :
    forall fuel used table cfg machine,
      checkFrom leaf fuel used table cfg = true ->
      PrefixInvariant used table cfg ->
      table.Agrees machine ->
      Reachable machine cfg ->
      forall steps,
        (machine.runFrom cfg steps).state = none ->
        (machine.runFrom cfg fuel).state = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro used table cfg machine hCheck hInv hAgree hReach steps hHalted
      cases hState : cfg.state with
      | none =>
          simpa [Machine.runFrom] using hState
      | some state =>
          have hLeafCheck : leaf table cfg = true := by
            simpa [checkFrom, hState] using hCheck
          rcases hReach with ⟨start, hCfg⟩
          have hRun : machine.run (start + steps) =
              machine.runFrom cfg steps := by
            rw [hCfg, Machine.run_add_eq_runFrom]
          have hGlobalHalted :
              (machine.run (start + steps)).state = none :=
            (congrArg Config.state hRun).trans hHalted
          exact False.elim
            (hLeaf table cfg machine hAgree hLeafCheck (start + steps)
              hGlobalHalted)
  | succ fuel ih =>
      intro used table cfg machine hCheck hInv hAgree hReach steps hHalted
      cases hState : cfg.state with
      | none =>
          rw [Machine.runFrom_of_halted machine cfg hState (fuel + 1)]
          exact hState
      | some state =>
          cases steps with
          | zero => simp [Machine.runFrom, hState] at hHalted
          | succ steps =>
              let bit := Tape.read cfg.tape cfg.head
              cases hLookup : table state bit with
              | some assigned =>
                  have hAction := hAgree state bit assigned hLookup
                  have hStep :=
                    stepGo_eq_step machine cfg state assigned hState hAction
                  have hReach' : Reachable machine (stepGo cfg assigned) := by
                    rw [hStep]
                    exact hReach.step
                  have hInv' :
                      PrefixInvariant used table (stepGo cfg assigned) :=
                    hInv.step_known hLookup
                  have hBranch :
                      checkFrom leaf fuel used table
                        (stepGo cfg assigned) = true := by
                    simpa [checkFrom, hState, bit, hLookup] using hCheck
                  rw [runFrom_succ_start, ← hStep] at hHalted
                  rw [runFrom_succ_start, ← hStep]
                  exact ih used table (stepGo cfg assigned) machine hBranch
                    hInv' hAgree hReach' steps hHalted
              | none =>
                  have hNode :
                      (haltWritesSafe cfg &&
                        (canonicalActions used).all fun action =>
                          checkFrom leaf fuel (grow used action)
                            (table.set state bit action)
                            (stepGo cfg action)) = true := by
                    simpa [checkFrom, hState, bit, hLookup] using hCheck
                  have hParts := Bool.and_eq_true_iff.mp hNode
                  cases hTransition : machine.transition state bit with
                  | mk write move next =>
                      cases next with
                      | none =>
                          have hStepState : (machine.step cfg).state = none := by
                            simp [Machine.step, hState, bit, hTransition]
                          rw [runFrom_succ_start]
                          rw [Machine.runFrom_of_halted machine (machine.step cfg)
                            hStepState fuel]
                          exact hStepState
                      | some next =>
                          by_cases hCanonical : next.val <= used
                          · let action : GoAction := { write, move, next }
                            have hAction :
                                action.toAction =
                                  machine.transition state bit := by
                              simp [action, GoAction.toAction, hTransition]
                            have hMember : action ∈ canonicalActions used :=
                              mem_canonicalActions action hCanonical
                            have hBranch :
                                checkFrom leaf fuel (grow used action)
                                  (table.set state bit action)
                                  (stepGo cfg action) = true :=
                              (List.all_eq_true.mp hParts.2) action hMember
                            have hInv' :
                                PrefixInvariant (grow used action)
                                  (table.set state bit action)
                                  (stepGo cfg action) :=
                              hInv.step_fresh hState
                            have hAgree' :
                                (table.set state bit action).Agrees machine :=
                              PTable.set_agrees hAgree hAction
                            have hStep := stepGo_eq_step machine cfg state
                              action hState hAction
                            have hReach' :
                                Reachable machine (stepGo cfg action) := by
                              rw [hStep]
                              exact hReach.step
                            rw [runFrom_succ_start, ← hStep] at hHalted
                            rw [runFrom_succ_start, ← hStep]
                            exact ih (grow used action)
                              (table.set state bit action) (stepGo cfg action)
                              machine hBranch hInv' hAgree' hReach' steps
                              hHalted
                          · have hUsedNext : used < next.val :=
                              Nat.lt_of_not_ge hCanonical
                            have hUsedFour : used < 4 := by omega
                            let fresh : Fin 4 := ⟨used, hUsedFour⟩
                            let equiv : Perm := Perm.swap next fresh
                            let renamed : Machine 4 :=
                              Rename.machine equiv machine
                            let action : GoAction := { write, move, next := fresh }
                            have hFix : Rename.FixesPrefix used equiv := by
                              apply Rename.swap_fixesPrefix
                              · exact Nat.le_of_lt hUsedNext
                              · simp [fresh]
                            have hStateFix : equiv state = state :=
                              hFix state (hInv.state_prefix state hState)
                            have hStateSymm : equiv.bb4Inverse state = state := by
                              have hRoundTrip :=
                                Perm.symm_apply_apply equiv state
                              simpa [hStateFix] using hRoundTrip
                            have hAction : action.toAction =
                                renamed.transition state bit := by
                              change action.toAction =
                                Rename.action equiv
                                  (machine.transition (equiv.bb4Inverse state) bit)
                              rw [hStateSymm, hTransition]
                              simp [action, fresh, equiv, Rename.action,
                                GoAction.toAction, Perm.swap_apply_left]
                            have hMember : action ∈ canonicalActions used := by
                              apply mem_canonicalActions
                              simp [action, fresh]
                            have hBranch :
                                checkFrom leaf fuel (grow used action)
                                  (table.set state bit action)
                                  (stepGo cfg action) = true :=
                              (List.all_eq_true.mp hParts.2) action hMember
                            have hInv' :
                                PrefixInvariant (grow used action)
                                  (table.set state bit action)
                                  (stepGo cfg action) :=
                              hInv.step_fresh hState
                            have hAgreeRenamed : table.Agrees renamed :=
                              agrees_rename_of_prefix hInv hAgree hFix
                            have hAgree' :
                                (table.set state bit action).Agrees renamed :=
                              PTable.set_agrees hAgreeRenamed hAction
                            have hReachRenamed : Reachable renamed cfg :=
                              reachable_rename_of_prefix hInv hReach hFix
                            have hStep := stepGo_eq_step renamed cfg state
                              action hState hAction
                            have hReach' :
                                Reachable renamed (stepGo cfg action) := by
                              rw [hStep]
                              exact hReachRenamed.step
                            have hRunRename :
                                renamed.runFrom cfg (steps + 1) =
                                  Rename.config equiv
                                    (machine.runFrom cfg (steps + 1)) :=
                              runFrom_rename_of_prefix hInv hFix (steps + 1)
                            have hHaltedRenamed :
                                (renamed.runFrom cfg (steps + 1)).state = none := by
                              rw [hRunRename]
                              simp [Rename.config, hHalted]
                            rw [runFrom_succ_start, ← hStep] at hHaltedRenamed
                            have hBound :
                                (renamed.runFrom (stepGo cfg action) fuel).state = none :=
                              ih (grow used action)
                                (table.set state bit action) (stepGo cfg action)
                                renamed hBranch hInv' hAgree' hReach' steps
                                hHaltedRenamed
                            have hBoundFull :
                                (renamed.runFrom cfg (fuel + 1)).state = none := by
                              rw [runFrom_succ_start, ← hStep]
                              exact hBound
                            have hRunRenameFuel :=
                              runFrom_rename_of_prefix hInv hFix (machine := machine) (fuel + 1)
                            rw [hRunRenameFuel] at hBoundFull
                            simpa [Rename.config] using hBoundFull

end TNF

namespace Guided

theorem bb4FalseOfClose {hint : Hint} {table : PTable}
    {cfg : Config 4} {machine : Machine 4}
    (hCheck : hint.check table cfg = true)
    (hAgree : table.Agrees machine) (hReach : Reachable machine cfg)
    {steps : Nat} (hHalted : (machine.runFrom cfg steps).state = none) :
    False := by
  rcases hReach with ⟨start, hCfg⟩
  have hRun : machine.run (start + steps) = machine.runFrom cfg steps := by
    rw [hCfg, Machine.run_add_eq_runFrom]
  have hGlobalHalted : (machine.run (start + steps)).state = none :=
    (congrArg Config.state hRun).trans hHalted
  exact Hint.check_sound hint table cfg machine hAgree hCheck
    (start + steps) hGlobalHalted

theorem bb4VerifyHalted :
    forall fuel used table cfg certificate machine,
      verify fuel used table cfg certificate = true ->
      TNF.PrefixInvariant used table cfg ->
      table.Agrees machine ->
      Reachable machine cfg ->
      forall steps,
        (machine.runFrom cfg steps).state = none ->
        (machine.runFrom cfg fuel).state = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro used table cfg certificate machine hVerify hInv hAgree hReach
        steps hHalted
      cases certificate with
      | legacy =>
          exact TNF.bb4CheckFromHalted leaf_sound 0 used table cfg machine
            hVerify hInv hAgree hReach steps hHalted
      | close hint =>
          exact False.elim
            (bb4FalseOfClose hVerify hAgree hReach hHalted)
      | branch children =>
          cases hState : cfg.state with
          | none =>
              simpa [Machine.runFrom] using hState
          | some state => simp [verify, hState] at hVerify
  | succ fuel ih =>
      intro used table cfg certificate machine hVerify hInv hAgree hReach
        steps hHalted
      cases certificate with
      | legacy =>
          exact TNF.bb4CheckFromHalted leaf_sound (fuel + 1) used table cfg
            machine hVerify hInv hAgree hReach steps hHalted
      | close hint =>
          exact False.elim
            (bb4FalseOfClose hVerify hAgree hReach hHalted)
      | branch children =>
          cases hState : cfg.state with
          | none =>
              rw [Machine.runFrom_of_halted machine cfg hState (fuel + 1)]
              exact hState
          | some state =>
              cases steps with
              | zero => simp [Machine.runFrom, hState] at hHalted
              | succ steps =>
                  let bit := Tape.read cfg.tape cfg.head
                  cases hLookup : table state bit with
                  | some assigned =>
                      have hAction := hAgree state bit assigned hLookup
                      have hStep := stepGo_eq_step machine cfg state assigned
                        hState hAction
                      have hReach' : Reachable machine
                          (stepGo cfg assigned) := by
                        rw [hStep]
                        exact hReach.step
                      have hInv' : TNF.PrefixInvariant used table
                          (stepGo cfg assigned) :=
                        hInv.step_known hLookup
                      have hBranch : verify fuel used table
                          (stepGo cfg assigned) (.branch children) = true := by
                        simpa [verify, hState, bit, hLookup] using hVerify
                      rw [runFrom_succ_start, ← hStep] at hHalted
                      rw [runFrom_succ_start, ← hStep]
                      exact ih used table (stepGo cfg assigned)
                        (.branch children) machine hBranch hInv' hAgree hReach'
                        steps hHalted
                  | none =>
                      have hNode :
                          (haltWritesSafe cfg &&
                            (TNF.canonicalActions used).all fun action =>
                              verify fuel (TNF.grow used action)
                                (table.set state bit action)
                                (stepGo cfg action) (children action)) = true := by
                        simpa [verify, hState, bit, hLookup] using hVerify
                      have hParts := Bool.and_eq_true_iff.mp hNode
                      cases hTransition : machine.transition state bit with
                      | mk write move next =>
                          cases next with
                          | none =>
                              have hStepState :
                                  (machine.step cfg).state = none := by
                                simp [Machine.step, hState, bit, hTransition]
                              rw [runFrom_succ_start]
                              rw [Machine.runFrom_of_halted machine (machine.step cfg)
                                hStepState fuel]
                              exact hStepState
                          | some next =>
                              by_cases hCanonical : next.val <= used
                              · let action : GoAction := { write, move, next }
                                have hAction : action.toAction =
                                    machine.transition state bit := by
                                  simp [action, GoAction.toAction, hTransition]
                                have hMember :
                                    action ∈ TNF.canonicalActions used :=
                                  TNF.mem_canonicalActions action hCanonical
                                have hBranch : verify fuel
                                    (TNF.grow used action)
                                    (table.set state bit action)
                                    (stepGo cfg action) (children action) = true :=
                                  (List.all_eq_true.mp hParts.2) action hMember
                                have hInv' : TNF.PrefixInvariant
                                    (TNF.grow used action)
                                    (table.set state bit action)
                                    (stepGo cfg action) :=
                                  hInv.step_fresh hState
                                have hAgree' :
                                    (table.set state bit action).Agrees machine :=
                                  PTable.set_agrees hAgree hAction
                                have hStep := stepGo_eq_step machine cfg state
                                  action hState hAction
                                have hReach' : Reachable machine
                                    (stepGo cfg action) := by
                                  rw [hStep]
                                  exact hReach.step
                                rw [runFrom_succ_start, ← hStep] at hHalted
                                rw [runFrom_succ_start, ← hStep]
                                exact ih (TNF.grow used action)
                                  (table.set state bit action)
                                  (stepGo cfg action) (children action) machine
                                  hBranch hInv' hAgree' hReach' steps hHalted
                              · have hUsedNext : used < next.val :=
                                  Nat.lt_of_not_ge hCanonical
                                have hUsedFour : used < 4 := by omega
                                let fresh : Fin 4 := ⟨used, hUsedFour⟩
                                let equiv : TNF.Perm :=
                                  TNF.Perm.swap next fresh
                                let renamed : Machine 4 :=
                                  TNF.Rename.machine equiv machine
                                let action : GoAction :=
                                  { write, move, next := fresh }
                                have hFix : TNF.Rename.FixesPrefix used equiv := by
                                  apply TNF.Rename.swap_fixesPrefix
                                  · exact Nat.le_of_lt hUsedNext
                                  · simp [fresh]
                                have hStateFix : equiv state = state :=
                                  hFix state (hInv.state_prefix state hState)
                                have hStateSymm : equiv.bb4Inverse state = state := by
                                  have hRoundTrip :=
                                    TNF.Perm.symm_apply_apply equiv state
                                  simpa [hStateFix] using hRoundTrip
                                have hAction : action.toAction =
                                    renamed.transition state bit := by
                                  change action.toAction =
                                    TNF.Rename.action equiv
                                      (machine.transition (equiv.bb4Inverse state) bit)
                                  rw [hStateSymm, hTransition]
                                  simp [action, fresh, equiv, TNF.Rename.action,
                                    GoAction.toAction, TNF.Perm.swap_apply_left]
                                have hMember :
                                    action ∈ TNF.canonicalActions used := by
                                  apply TNF.mem_canonicalActions
                                  simp [action, fresh]
                                have hBranch : verify fuel
                                    (TNF.grow used action)
                                    (table.set state bit action)
                                    (stepGo cfg action) (children action) = true :=
                                  (List.all_eq_true.mp hParts.2) action hMember
                                have hInv' : TNF.PrefixInvariant
                                    (TNF.grow used action)
                                    (table.set state bit action)
                                    (stepGo cfg action) :=
                                  hInv.step_fresh hState
                                have hAgreeRenamed : table.Agrees renamed :=
                                  TNF.agrees_rename_of_prefix hInv hAgree hFix
                                have hAgree' :
                                    (table.set state bit action).Agrees renamed :=
                                  PTable.set_agrees hAgreeRenamed hAction
                                have hReachRenamed : Reachable renamed cfg :=
                                  TNF.reachable_rename_of_prefix hInv hReach hFix
                                have hStep := stepGo_eq_step renamed cfg state
                                  action hState hAction
                                have hReach' : Reachable renamed
                                    (stepGo cfg action) := by
                                  rw [hStep]
                                  exact hReachRenamed.step
                                have hRunRename :
                                    renamed.runFrom cfg (steps + 1) =
                                      TNF.Rename.config equiv
                                        (machine.runFrom cfg (steps + 1)) :=
                                  TNF.runFrom_rename_of_prefix hInv hFix
                                    (steps + 1)
                                have hHaltedRenamed :
                                    (renamed.runFrom cfg (steps + 1)).state =
                                      none := by
                                  rw [hRunRename]
                                  simp [TNF.Rename.config, hHalted]
                                rw [runFrom_succ_start, ← hStep] at hHaltedRenamed
                                have hBound :
                                    (renamed.runFrom (stepGo cfg action)
                                      fuel).state = none :=
                                  ih (TNF.grow used action)
                                    (table.set state bit action)
                                    (stepGo cfg action) (children action)
                                    renamed hBranch hInv' hAgree' hReach' steps
                                    hHaltedRenamed
                                have hBoundFull :
                                    (renamed.runFrom cfg
                                      (fuel + 1)).state = none := by
                                  rw [runFrom_succ_start, ← hStep]
                                  exact hBound
                                have hRunRenameFuel :=
                                  TNF.runFrom_rename_of_prefix hInv hFix
                                    (machine := machine) (fuel + 1)
                                rw [hRunRenameFuel] at hBoundFull
                                simpa [TNF.Rename.config] using hBoundFull



theorem bb4HaltedOfRootAction {certificate : Certificate}
    {machine : Machine 4} {action : GoAction} {steps : Nat}
    (hBranch : verify 106 (TNF.grow 1 action)
      (PTable.empty.set (0 : Fin 4) false action)
      (stepGo (initial 4) action) certificate = true)
    (hAction : action.toAction = machine.transition (0 : Fin 4) false)
    (hHalts : (machine.run steps).state = none) :
    (machine.run 107).state = none := by
  cases steps with
  | zero => simp [Machine.run, initial, startState] at hHalts
  | succ steps =>
      have hInv : TNF.PrefixInvariant (TNF.grow 1 action)
          (PTable.empty.set (0 : Fin 4) false action)
          (stepGo (initial 4) action) :=
        TNF.rootInvariant.step_fresh TNF.initial_state_A
      have hAgree :
          (PTable.empty.set (0 : Fin 4) false action).Agrees machine :=
        PTable.set_agrees (PTable.empty_agrees machine) hAction
      have hStep := stepGo_eq_step machine (initial 4) (0 : Fin 4)
        action TNF.initial_state_A hAction
      have hReach : Reachable machine (stepGo (initial 4) action) := by
        refine ⟨1, ?_⟩
        simpa [Machine.run] using hStep
      have hRun (n : Nat) : machine.run (n + 1) =
          machine.runFrom (stepGo (initial 4) action) n := by
        rw [show n + 1 = 1 + n by omega, Machine.run_add_eq_runFrom]
        simp only [Machine.run]
        rw [← hStep]
      rw [hRun] at hHalts
      have hBound := bb4VerifyHalted 106 (TNF.grow 1 action)
        (PTable.empty.set (0 : Fin 4) false action)
        (stepGo (initial 4) action) certificate machine hBranch hInv hAgree
        hReach steps hHalts
      exact (congrArg Config.state (hRun 106)).trans hBound

end Guided

namespace TNF

theorem bb4CanonicalRootTime {machine : Machine 4}
    {write : Bool} {move : Move} {next : Fin 4}
    (hTransition : machine.transition (0 : Fin 4) false =
      { write, move, next := some next }) :
    ∃ canonical : Machine 4, ∃ action : GoAction,
      action.toAction = canonical.transition (0 : Fin 4) false ∧
      action.next.val <= 1 ∧
      (∀ steps, (canonical.run steps).state = none ↔
        (machine.run steps).state = none) := by
  by_cases hNext : next.val <= 1
  · let action : GoAction := { write, move, next }
    refine ⟨machine, action, ?_, hNext, fun _ => Iff.rfl⟩
    simp [action, GoAction.toAction, hTransition]
  · have hNextLarge : 1 < next.val := Nat.lt_of_not_ge hNext
    let equiv : Perm := Perm.swap next (1 : Fin 4)
    let canonical : Machine 4 := Rename.machine equiv machine
    let action : GoAction := { write, move, next := (1 : Fin 4) }
    have hFix : Rename.FixesPrefix 1 equiv := by
      apply Rename.swap_fixesPrefix
      · exact Nat.le_of_lt hNextLarge
      · decide
    have hStart : equiv (0 : Fin 4) = 0 := hFix 0 (by decide)
    have hStartSymm : equiv.bb4Inverse (0 : Fin 4) = 0 := by
      have hRoundTrip := Perm.symm_apply_apply equiv (0 : Fin 4)
      simpa [hStart] using hRoundTrip
    refine ⟨canonical, action, ?_, by simp [action], ?_⟩
    · change action.toAction =
        Rename.action equiv (machine.transition (equiv.bb4Inverse 0) false)
      rw [hStartSymm, hTransition]
      simp [action, equiv, Rename.action, GoAction.toAction, Perm.swap_apply_left]
    · intro steps
      change ((Rename.machine equiv machine).run steps).state = none ↔ _
      rw [Rename.run equiv machine hStart steps]
      simp [Rename.config]

theorem bb4OrientRootTime {machine : Machine 4} {action : GoAction}
    (hAction : action.toAction = machine.transition (0 : Fin 4) false)
    (hNext : action.next.val <= 1) :
    ∃ oriented : Machine 4, ∃ orientedAction : GoAction,
      orientedAction.toAction = oriented.transition (0 : Fin 4) false ∧
      orientedAction.next.val <= 1 ∧
      orientedAction.move = Move.right ∧
      (∀ steps, (oriented.run steps).state = none ↔
        (machine.run steps).state = none) := by
  cases hMove : action.move with
  | right => exact ⟨machine, action, hAction, hNext, hMove, fun _ => Iff.rfl⟩
  | left =>
      let oriented := Reflect.machine machine
      let orientedAction := Reflect.goAction action
      refine ⟨oriented, orientedAction, ?_, hNext, ?_, ?_⟩
      · rw [Reflect.goAction_toAction, hAction]
        rfl
      · simp [orientedAction, Reflect.goAction, Reflect.move, hMove]
      · intro steps
        change ((Reflect.machine machine).run steps).state = none ↔ _
        rw [Reflect.run machine steps]
        rfl

end TNF

namespace Guided

theorem bb4HaltedBy107OfVerifyRoot {roots : GoAction -> Certificate}
    (hCheck : verifyRoot roots = true) {machine : Machine 4} {steps : Nat}
    (hHalted : (machine.run steps).state = none) :
    (machine.run 107).state = none := by
  have hParts := Bool.and_eq_true_iff.mp hCheck
  cases hTransition : machine.transition (0 : Fin 4) false with
  | mk write move next =>
      cases next with
      | none =>
          have hStep : (machine.step (initial 4)).state = none := by
            simp [Machine.step, initial, startState, Tape.read, hTransition]
          have hRun : machine.run 107 = machine.step (initial 4) := by
            rw [show 107 = 1 + 106 from rfl, Machine.run_add_eq_runFrom]
            simp only [Machine.run]
            exact Machine.runFrom_of_halted machine (machine.step (initial 4))
              hStep 106
          exact (congrArg Config.state hRun).trans hStep
      | some next =>
          rcases TNF.bb4CanonicalRootTime hTransition with
            ⟨canonical, action, hAction, hNext, hTimes⟩
          rcases TNF.bb4OrientRootTime hAction hNext with
            ⟨oriented, orientedAction, hOrientedAction, hOrientedNext,
              hOrientedMove, hOrientedTimes⟩
          have hMember : orientedAction ∈ TNF.rootActions :=
            TNF.mem_rootActions orientedAction hOrientedNext hOrientedMove
          have hBranch : verify 106 (TNF.grow 1 orientedAction)
              (PTable.empty.set (0 : Fin 4) false orientedAction)
              (stepGo (initial 4) orientedAction) (roots orientedAction) = true :=
            (List.all_eq_true.mp hParts.2) orientedAction hMember
          have hOrientedHalted := (hOrientedTimes steps).2 ((hTimes steps).2 hHalted)
          have hBound := bb4HaltedOfRootAction hBranch hOrientedAction hOrientedHalted
          exact (hTimes 107).1 ((hOrientedTimes 107).1 hBound)

end Guided
end OpenProofs.Lib.BBFourImported.BB4
