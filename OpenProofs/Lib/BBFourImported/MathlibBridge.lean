import OpenProofs.Lib.BBFourImported.Time
import OpenProofs.Lib.BBFourChampion

/-! Transfer of the four-state time bound to the upstream machine model.
The tape relation follows ProveIt commit
1e262d7dfd52b7303b313c10d9504d46c1a60768, MIT-0,
Copyright 2026 ProveIt Contributors. -/

namespace OpenProofs.Lib.BBFourImported

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

noncomputable def bb4TapeMatches (head : Int) (tape : Tape)
    (target : Turing.Tape Bool) : Prop :=
  ∀ i : Int, Tape.read tape (head + i) = target.nth i

theorem bb4TapeMatchesWrite {head : Int} {tape : Tape} {target : Turing.Tape Bool}
    {bit : Bool} (h : bb4TapeMatches head tape target) :
    bb4TapeMatches head (Tape.write tape head bit) (target.write bit) := by
  intro i
  by_cases hi : i = 0
  · subst i
    change Tape.read (Tape.write tape head bit) (head + 0) = bit
    simp
  · rw [Tape.read_write_of_ne]
    · rw [h i]
      simp [Turing.Tape.write_nth, hi]
    · omega

theorem bb4TapeMatchesRight {head : Int} {tape : Tape} {target : Turing.Tape Bool}
    (h : bb4TapeMatches head tape target) :
    bb4TapeMatches (head + 1) tape (target.move Turing.Dir.right) := by
  intro i
  rw [show head + 1 + i = head + (i + 1) by omega, h (i + 1)]
  simp

theorem bb4TapeMatchesLeft {head : Int} {tape : Tape} {target : Turing.Tape Bool}
    (h : bb4TapeMatches head tape target) :
    bb4TapeMatches (head - 1) tape (target.move Turing.Dir.left) := by
  intro i
  rw [show head - 1 + i = head + (i - 1) by omega, h (i - 1)]
  simp

noncomputable def bb4RadoOfMachine (source : Turing.BusyBeaver.Machine Bool (Fin 4)) :
    Machine 4 where
  transition state bit :=
    match source state bit with
    | none => ⟨bit, .right, none⟩
    | some (next, statement) =>
      ⟨statement.symbol,
        match statement.dir with | .left => .left | .right => .right, next⟩

noncomputable def bb4ConfigMatches
    (source : Option (Turing.BusyBeaver.Cfg Bool (Fin 4))) (target : Config 4) : Prop :=
  match source with
  | none => target.state = none
  | some cfg => target.state = cfg.q ∧ bb4TapeMatches target.head target.tape cfg.tape

theorem bb4MathlibStepNone (source : Turing.BusyBeaver.Machine Bool (Fin 4))
    (tape : Turing.Tape Bool) : source.step ⟨none, tape⟩ = none := rfl

theorem bb4MathlibStepSome (source : Turing.BusyBeaver.Machine Bool (Fin 4))
    (state : Fin 4) (tape : Turing.Tape Bool) :
    source.step ⟨some state, tape⟩ =
      (source state tape.head).map
        (fun action => ⟨action.1, (tape.write action.2.symbol).move action.2.dir⟩) := rfl

theorem bb4MatchesStep (source : Turing.BusyBeaver.Machine Bool (Fin 4))
    (cfg : Option (Turing.BusyBeaver.Cfg Bool (Fin 4))) (target : Config 4)
    (h : bb4ConfigMatches cfg target) :
    bb4ConfigMatches (cfg.bind source.step) ((bb4RadoOfMachine source).step target) := by
  cases cfg with
  | none =>
      change target.state = none at h
      simp [bb4ConfigMatches, Machine.step, h]
  | some cfg =>
      obtain ⟨hState, hTape⟩ := h
      cases cfg with
      | mk state tape =>
          cases state with
          | none =>
              simp [bb4MathlibStepNone, bb4ConfigMatches,
                Machine.step, hState]
          | some state =>
              have hRead : Tape.read target.tape target.head = tape.head := by
                simpa using hTape 0
              cases hTransition : source state tape.head with
              | none =>
                  simp [bb4MathlibStepSome, bb4ConfigMatches,
                    Machine.step, hState, hRead, bb4RadoOfMachine, hTransition]
              | some action =>
                  rcases action with ⟨next, symbol, direction⟩
                  cases direction with
                  | left =>
                      simp only [Option.bind_some, bb4MathlibStepSome,
                        hTransition, Option.map_some, bb4ConfigMatches,
                        Machine.step, hState, hRead, bb4RadoOfMachine]
                      exact ⟨True.intro, bb4TapeMatchesLeft (bb4TapeMatchesWrite hTape)⟩
                  | right =>
                      simp only [Option.bind_some, bb4MathlibStepSome,
                        hTransition, Option.map_some, bb4ConfigMatches,
                        Machine.step, hState, hRead, bb4RadoOfMachine]
                      exact ⟨True.intro, bb4TapeMatchesRight (bb4TapeMatchesWrite hTape)⟩

theorem bb4MatchesInitial :
    bb4ConfigMatches (some (Turing.BusyBeaver.Machine.init [])) (initial 4) := by
  refine ⟨rfl, ?_⟩
  intro i
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem bb4MatchesRun (source : Turing.BusyBeaver.Machine Bool (Fin 4)) (steps : Nat) :
    bb4ConfigMatches (source.multiStep (Turing.BusyBeaver.Machine.init []) steps)
      ((bb4RadoOfMachine source).run steps) := by
  induction steps with
  | zero => exact bb4MatchesInitial
  | succ steps ih =>
      rw [Turing.BusyBeaver.Machine.multiStep_succ, Machine.run]
      exact bb4MatchesStep source _ _ ih

theorem bb4RadoEventuallyHalts (source : Turing.BusyBeaver.Machine Bool (Fin 4))
    (hHalts : source.IsHalting) :
    ∃ steps, ((bb4RadoOfMachine source).run steps).state = none := by
  obtain ⟨steps, hSteps⟩ :=
    (Turing.BusyBeaver.Machine.isHalting_iff_exists_haltsAt source).mp hHalts
  have h := bb4MatchesRun source (steps + 1)
  rw [hSteps] at h
  exact ⟨steps + 1, h⟩

theorem bb4HaltsAfterOfRado (source : Turing.BusyBeaver.Machine Bool (Fin 4))
    (steps : Nat) (hHalted : ((bb4RadoOfMachine source).run steps).state = none) :
    source.HaltsAfter (Turing.BusyBeaver.Machine.init []) steps := by
  have h := bb4MatchesRun source steps
  unfold Turing.BusyBeaver.Machine.HaltsAfter
  rw [Turing.BusyBeaver.Machine.multiStep_succ]
  cases hRun : source.multiStep (Turing.BusyBeaver.Machine.init []) steps with
  | none => rfl
  | some cfg =>
      rw [hRun] at h
      have hState : cfg.q = none := h.1.symm.trans hHalted
      cases cfg with
      | mk state tape =>
          change state = none at hState
          subst state
          exact bb4MathlibStepNone source tape

theorem bb4MathlibTimeUpper {roots : BB4.GoAction → BB4.Guided.Certificate}
    (hCheck : BB4.Guided.verifyRoot roots = true)
    (source : Turing.BusyBeaver.Machine Bool (Fin 4)) (hHalts : source.IsHalting) :
    source.haltingNumber ≤ 107 := by
  obtain ⟨steps, hSteps⟩ := bb4RadoEventuallyHalts source hHalts
  have hRado := BB4.Guided.bb4HaltedBy107OfVerifyRoot hCheck hSteps
  have hMathlib := bb4HaltsAfterOfRado source 107 hRado
  exact sInf_le ⟨107, hMathlib, rfl⟩


theorem bb4ExactOfVerifyRoot {roots : BB4.GoAction → BB4.Guided.Certificate}
    (hCheck : BB4.Guided.verifyRoot roots = true) : _root_.BusyBeaver.BB 4 = 107 := by
  apply le_antisymm _ OpenProofs.Lib.BBFour.bbFourLower
  apply csSup_le
  · exact ⟨107, ⟨Bool, Fin 4, inferInstance, by decide, inferInstance,
      inferInstance, by decide, inferInstance, OpenProofs.Lib.BBFour.bbFourChampion,
      OpenProofs.Lib.BBFour.bbFourChampionHalting⟩,
      OpenProofs.Lib.BBFour.bbFourChampionNumber⟩
  · rintro number ⟨candidate, hCandidate⟩
    obtain ⟨symbols, hSymbols⟩ := OpenProofs.BusyBeaver.bbExists_pointed_equiv
      (α := candidate.Γ) (β := Bool) (candidate.Γ_card.trans (by decide))
    obtain ⟨states, hStates⟩ := OpenProofs.BusyBeaver.bbExists_pointed_equiv
      (α := candidate.Λ) (β := Fin 4) (candidate.Λ_card.trans (by decide))
    have := candidate.M_isHalting
    have hUpper := bb4MathlibTimeUpper hCheck
      (OpenProofs.BusyBeaver.bbTransportMachine symbols states candidate.M)
      (OpenProofs.BusyBeaver.bbTransport_isHalting symbols hSymbols states hStates candidate.M)
    rw [OpenProofs.BusyBeaver.bbTransport_haltingNumber symbols hSymbols states hStates,
      hCandidate] at hUpper
    exact_mod_cast hUpper

end OpenProofs.Lib.BBFourImported
