import Mathlib
import OpenProofs.Results.Wikipedia.BusyBeaver_BB_2

/-! Three-state machine semantics and soundness. -/

section

/-
Generic nonhalting certificates adapted from VladimirReshetnikov/ProveIt,
commit 1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0.
Sources: Computability/BusyBeaver/Lean/BusyBeaver/BB3/Partial.lean and NGramCPS.lean.
Only the generic transition and certificate portions are included. Changes:
project namespace, a local movement type, and removal of unused display instances.
-/

namespace OpenProofs.Lib.BBNGram

set_option maxRecDepth 10000
set_option autoImplicit false

inductive Move where
  | left
  | right

noncomputable instance : DecidableEq Move := by
  intro a b
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (fun h => Move.noConfusion h)
  · exact isFalse (fun h => Move.noConfusion h)
  · exact isTrue rfl

section

universe u v u' v'

/- ## Generic partial machines on zipper tapes -/

/-- A continuing transition of a generic partial Turing machine. -/
structure PAction (State : Type u) (Symbol : Type v) where
  write : Symbol
  move : Move
  next : State

noncomputable instance {State : Type u} {Symbol : Type v} [DecidableEq State] [DecidableEq Symbol] :
    DecidableEq (PAction State Symbol) := by
  rintro ⟨aw, am, an⟩ ⟨bw, bm, bn⟩
  exact decidable_of_iff (aw = bw ∧ am = bm ∧ an = bn) (by simp only [PAction.mk.injEq])

namespace PAction

/-- Map the state and symbol components of a continuing action. -/
noncomputable def map {State : Type u} {Symbol : Type v}
    {State' : Type u'} {Symbol' : Type v'}
    (fState : State -> State') (fSymbol : Symbol -> Symbol')
    (action : PAction State Symbol) : PAction State' Symbol' where
  write := fSymbol action.write
  move := action.move
  next := fState action.next

end PAction

/-- A partial machine.  `none` denotes an undefined (hence stopping)
transition; every `some` action continues in an operational state. -/
abbrev PTM (State : Type u) (Symbol : Type v) :=
  State -> Symbol -> Option (PAction State Symbol)

/-- A relative-head tape configuration.  Both sides are nearest-cell first. -/
structure PConfig (State : Type u) (Symbol : Type v) where
  state : State
  left : Nat -> Symbol
  center : Symbol
  right : Nat -> Symbol

namespace PConfig

@[ext]
theorem ext {State : Type u} {Symbol : Type v}
    {first second : PConfig State Symbol}
    (hState : first.state = second.state)
    (hLeft : forall n, first.left n = second.left n)
    (hCenter : first.center = second.center)
    (hRight : forall n, first.right n = second.right n) :
    first = second := by
  cases first with
  | mk firstState firstLeft firstCenter firstRight =>
      cases second with
      | mk secondState secondLeft secondCenter secondRight =>
          simp only at hState hLeft hCenter hRight
          subst secondState
          subst secondCenter
          have hLeftEq : firstLeft = secondLeft := funext hLeft
          have hRightEq : firstRight = secondRight := funext hRight
          subst secondLeft
          subst secondRight
          rfl

/-- The blank zipper in a chosen start state. -/
noncomputable def blank {State : Type u} {Symbol : Type v}
    (start : State) (blankSymbol : Symbol) : PConfig State Symbol where
  state := start
  left := fun _ => blankSymbol
  center := blankSymbol
  right := fun _ => blankSymbol

/-- Map a zipper configuration pointwise. -/
noncomputable def map {State : Type u} {Symbol : Type v}
    {State' : Type u'} {Symbol' : Type v'}
    (fState : State -> State') (fSymbol : Symbol -> Symbol')
    (cfg : PConfig State Symbol) : PConfig State' Symbol' where
  state := fState cfg.state
  left := fun n => fSymbol (cfg.left n)
  center := fSymbol cfg.center
  right := fun n => fSymbol (cfg.right n)

@[simp]
theorem map_blank {State : Type u} {Symbol : Type v}
    {State' : Type u'} {Symbol' : Type v'}
    (fState : State -> State') (fSymbol : Symbol -> Symbol')
    (start : State) (blankSymbol : Symbol) :
    (blank start blankSymbol).map fState fSymbol =
      blank (fState start) (fSymbol blankSymbol) := by
  rfl

end PConfig

namespace PTM

/-- Execute a known continuing action on a zipper. -/
noncomputable def stepAction {State : Type u} {Symbol : Type v}
    (cfg : PConfig State Symbol) (action : PAction State Symbol) :
    PConfig State Symbol :=
  match action.move with
  | Move.right =>
      { state := action.next
        left := fun
          | 0 => action.write
          | n + 1 => cfg.left n
        center := cfg.right 0
        right := fun n => cfg.right (n + 1) }
  | Move.left =>
      { state := action.next
        left := fun n => cfg.left (n + 1)
        center := cfg.left 0
        right := fun
          | 0 => action.write
          | n + 1 => cfg.right n }

/-- Execute one partial-machine transition, failing at an undefined slot. -/
noncomputable def step? {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) (cfg : PConfig State Symbol) :
    Option (PConfig State Symbol) :=
  (M cfg.state cfg.center).map (stepAction cfg)

/-- Execute exactly `steps` partial-machine transitions. -/
noncomputable def run? {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) (cfg : PConfig State Symbol) :
    Nat -> Option (PConfig State Symbol)
  | 0 => some cfg
  | steps + 1 => (run? M cfg steps).bind (step? M)

@[simp]
theorem run?_zero {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) (cfg : PConfig State Symbol) :
    run? M cfg 0 = some cfg :=
  rfl

@[simp]
theorem run?_succ {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) (cfg : PConfig State Symbol) (steps : Nat) :
    run? M cfg (steps + 1) = (run? M cfg steps).bind (step? M) :=
  rfl

/-- A partial machine runs forever from a specified zipper configuration. -/
noncomputable def NonhaltsFrom {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) (cfg : PConfig State Symbol) : Prop :=
  forall steps, exists result, run? M cfg steps = some result

/-- A partial machine runs forever from a blank zipper. -/
noncomputable def Nonhalts {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) (start : State) (blankSymbol : Symbol) : Prop :=
  M.NonhaltsFrom (PConfig.blank start blankSymbol)

theorem NonhaltsFrom.step_defined {State : Type u} {Symbol : Type v}
    {M : PTM State Symbol} {cfg : PConfig State Symbol}
    (h : M.NonhaltsFrom cfg) : exists next, M.step? cfg = some next := by
  rcases h 1 with ⟨next, hnext⟩
  exact ⟨next, by simpa [run?] using hnext⟩

/- ## Monotonicity under extensions -/

/-- `larger.Extends smaller` means that every transition defined by `smaller`
is defined identically by `larger`. -/
noncomputable def Extends {State : Type u} {Symbol : Type v}
    (larger smaller : PTM State Symbol) : Prop :=
  forall state symbol action,
    smaller state symbol = some action -> larger state symbol = some action

theorem Extends.refl {State : Type u} {Symbol : Type v}
    (M : PTM State Symbol) : M.Extends M := by
  intro state symbol action h
  exact h

theorem Extends.trans {State : Type u} {Symbol : Type v}
    {first second third : PTM State Symbol}
    (hSecond : second.Extends first) (hThird : third.Extends second) :
    third.Extends first := by
  intro state symbol action h
  exact hThird state symbol action (hSecond state symbol action h)

theorem Extends.step?_eq {State : Type u} {Symbol : Type v}
    {smaller larger : PTM State Symbol} (hExt : larger.Extends smaller)
    {cfg result : PConfig State Symbol}
    (hStep : smaller.step? cfg = some result) :
    larger.step? cfg = some result := by
  unfold step? at hStep ⊢
  cases hLookup : smaller cfg.state cfg.center with
  | none => simp [hLookup] at hStep
  | some action =>
      have hLarger := hExt cfg.state cfg.center action hLookup
      simpa [hLookup, hLarger] using hStep

theorem Extends.run?_eq {State : Type u} {Symbol : Type v}
    {smaller larger : PTM State Symbol} (hExt : larger.Extends smaller) :
    forall {cfg : PConfig State Symbol} {steps : Nat} {result : PConfig State Symbol},
      smaller.run? cfg steps = some result ->
      larger.run? cfg steps = some result := by
  intro cfg steps
  induction steps with
  | zero =>
      intro result hRun
      simpa [run?] using hRun
  | succ steps ih =>
      intro result hRun
      simp only [run?_succ] at hRun ⊢
      cases hMiddle : smaller.run? cfg steps with
      | none => simp [hMiddle] at hRun
      | some middle =>
          have hMiddle' := ih hMiddle
          have hStep : smaller.step? middle = some result := by
            simpa [hMiddle] using hRun
          simpa [hMiddle'] using hExt.step?_eq hStep

theorem Extends.nonhaltsFrom {State : Type u} {Symbol : Type v}
    {smaller larger : PTM State Symbol} (hExt : larger.Extends smaller)
    {cfg : PConfig State Symbol} (h : smaller.NonhaltsFrom cfg) :
    larger.NonhaltsFrom cfg := by
  intro steps
  rcases h steps with ⟨result, hRun⟩
  exact ⟨result, hExt.run?_eq hRun⟩

theorem Extends.nonhalts {State : Type u} {Symbol : Type v}
    {smaller larger : PTM State Symbol} (hExt : larger.Extends smaller)
    {start : State} {blankSymbol : Symbol}
    (h : smaller.Nonhalts start blankSymbol) :
    larger.Nonhalts start blankSymbol :=
  hExt.nonhaltsFrom h

/- ## Simulation by state/symbol projection -/

/-- Every defined source transition projects to the corresponding target
transition.  The target may additionally define transitions absent upstream. -/
noncomputable def Projects {SourceState : Type u} {SourceSymbol : Type v}
    {TargetState : Type u'} {TargetSymbol : Type v'}
    (source : PTM SourceState SourceSymbol)
    (target : PTM TargetState TargetSymbol)
    (fState : SourceState -> TargetState)
    (fSymbol : SourceSymbol -> TargetSymbol) : Prop :=
  forall state symbol action,
    source state symbol = some action ->
    target (fState state) (fSymbol symbol) =
      some (action.map fState fSymbol)

theorem stepAction_map {SourceState : Type u} {SourceSymbol : Type v}
    {TargetState : Type u'} {TargetSymbol : Type v'}
    (fState : SourceState -> TargetState)
    (fSymbol : SourceSymbol -> TargetSymbol)
    (cfg : PConfig SourceState SourceSymbol)
    (action : PAction SourceState SourceSymbol) :
    (stepAction cfg action).map fState fSymbol =
      stepAction (cfg.map fState fSymbol) (action.map fState fSymbol) := by
  rcases action with ⟨write, move, next⟩
  cases move
  · apply PConfig.ext
    · rfl
    · intro n
      rfl
    · rfl
    · intro n
      cases n <;> rfl
  · apply PConfig.ext
    · rfl
    · intro n
      cases n <;> rfl
    · rfl
    · intro n
      rfl

theorem Projects.step?_map {SourceState : Type u} {SourceSymbol : Type v}
    {TargetState : Type u'} {TargetSymbol : Type v'}
    {source : PTM SourceState SourceSymbol}
    {target : PTM TargetState TargetSymbol}
    {fState : SourceState -> TargetState}
    {fSymbol : SourceSymbol -> TargetSymbol}
    (hProj : Projects source target fState fSymbol)
    {cfg result : PConfig SourceState SourceSymbol}
    (hStep : source.step? cfg = some result) :
    target.step? (cfg.map fState fSymbol) =
      some (result.map fState fSymbol) := by
  unfold step? at hStep ⊢
  cases hLookup : source cfg.state cfg.center with
  | none => simp [hLookup] at hStep
  | some action =>
      have hTarget := hProj cfg.state cfg.center action hLookup
      have hResult : stepAction cfg action = result := by
        simpa [hLookup] using hStep
      subst result
      change
        (target (fState cfg.state) (fSymbol cfg.center)).map
            (stepAction (cfg.map fState fSymbol)) =
          some ((stepAction cfg action).map fState fSymbol)
      rw [hTarget]
      simp only [Option.map_some]
      exact congrArg some (stepAction_map fState fSymbol cfg action).symm

theorem Projects.run?_map {SourceState : Type u} {SourceSymbol : Type v}
    {TargetState : Type u'} {TargetSymbol : Type v'}
    {source : PTM SourceState SourceSymbol}
    {target : PTM TargetState TargetSymbol}
    {fState : SourceState -> TargetState}
    {fSymbol : SourceSymbol -> TargetSymbol}
    (hProj : Projects source target fState fSymbol) :
    forall {cfg : PConfig SourceState SourceSymbol} {steps : Nat}
      {result : PConfig SourceState SourceSymbol},
      source.run? cfg steps = some result ->
      target.run? (cfg.map fState fSymbol) steps =
        some (result.map fState fSymbol) := by
  intro cfg steps
  induction steps with
  | zero =>
      intro result hRun
      have hResult : cfg = result := by simpa [run?] using hRun
      subst result
      rfl
  | succ steps ih =>
      intro result hRun
      simp only [run?_succ] at hRun ⊢
      cases hMiddle : source.run? cfg steps with
      | none => simp [hMiddle] at hRun
      | some middle =>
          have hMiddle' := ih hMiddle
          have hStep : source.step? middle = some result := by
            simpa [hMiddle] using hRun
          simpa [hMiddle'] using hProj.step?_map hStep

theorem Projects.nonhaltsFrom {SourceState : Type u} {SourceSymbol : Type v}
    {TargetState : Type u'} {TargetSymbol : Type v'}
    {source : PTM SourceState SourceSymbol}
    {target : PTM TargetState TargetSymbol}
    {fState : SourceState -> TargetState}
    {fSymbol : SourceSymbol -> TargetSymbol}
    (hProj : Projects source target fState fSymbol)
    {cfg : PConfig SourceState SourceSymbol}
    (h : source.NonhaltsFrom cfg) :
    target.NonhaltsFrom (cfg.map fState fSymbol) := by
  intro steps
  rcases h steps with ⟨result, hRun⟩
  exact ⟨result.map fState fSymbol, hProj.run?_map hRun⟩

theorem Projects.nonhalts {SourceState : Type u} {SourceSymbol : Type v}
    {TargetState : Type u'} {TargetSymbol : Type v'}
    {source : PTM SourceState SourceSymbol}
    {target : PTM TargetState TargetSymbol}
    {fState : SourceState -> TargetState}
    {fSymbol : SourceSymbol -> TargetSymbol}
    (hProj : Projects source target fState fSymbol)
    {start : SourceState} {blankSymbol : SourceSymbol}
    (h : source.Nonhalts start blankSymbol) :
    target.Nonhalts (fState start) (fSymbol blankSymbol) := by
  simpa [Nonhalts] using hProj.nonhaltsFrom h


end PTM
end

section
namespace NGramCPS

universe u v

variable {State : Type u} {Symbol : Type v} {α : Type*}

namespace PConfig

noncomputable def consSide (x : Symbol) (side : Nat -> Symbol) : Nat -> Symbol
  | 0 => x
  | n + 1 => side n

noncomputable def tailSide (side : Nat -> Symbol) : Nat -> Symbol :=
  fun n => side (n + 1)

end PConfig

/- ## Sliding tape words -/

/-- A finite sliding window in a one-sided tape, nearest symbol first. -/
noncomputable def window (side : Nat -> Symbol) (start : Nat) : Nat -> List Symbol
  | 0 => []
  | len + 1 => side start :: window side (start + 1) len

@[simp]
theorem window_zero (side : Nat -> Symbol) (start : Nat) :
    window side start 0 = [] := rfl

@[simp]
theorem window_succ (side : Nat -> Symbol) (start len : Nat) :
    window side start (len + 1) =
      side start :: window side (start + 1) len := rfl

@[simp]
theorem length_window (side : Nat -> Symbol) (start len : Nat) :
    (window side start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp [window, ih]

@[simp]
theorem window_const (blank : Symbol) (start len : Nat) :
    window (fun _ => blank) start len = List.replicate len blank := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp [window, ih, List.replicate_succ]

@[simp]
theorem window_tailSide (side : Nat -> Symbol) (start len : Nat) :
    window (PConfig.tailSide side) start len = window side (start + 1) len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
      simp [window, PConfig.tailSide, ih, Nat.add_assoc]

@[simp]
theorem window_consSide_succ (x : Symbol) (side : Nat -> Symbol)
    (start len : Nat) :
    window (PConfig.consSide x side) (start + 1) len =
      window side start len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
      simp [window, PConfig.consSide, ih]

theorem take_window (side : Nat -> Symbol) (start len take : Nat) :
    (window side start len).take take = window side start (min take len) := by
  induction len generalizing start take with
  | zero => simp
  | succ len ih =>
      cases take with
      | zero => simp
      | succ take => simp [window, ih]

theorem window_take_pred (side : Nat -> Symbol) (start len : Nat) :
    (window side start len).take (len - 1) = window side start (len - 1) := by
  rw [take_window]
  congr
  omega

theorem window_one_take_pred_eq_tail_window_zero
    (side : Nat -> Symbol) (len : Nat) :
    (window side 1 len).take (len - 1) = (window side 0 len).drop 1 := by
  cases len with
  | zero => rfl
  | succ len =>
      rw [window_take_pred]
      rfl

theorem window_consSide_zero (x : Symbol) (side : Nat -> Symbol)
    {len : Nat} (hLen : 0 < len) :
    window (PConfig.consSide x side) 0 len =
      x :: (window side 0 len).take (len - 1) := by
  cases len with
  | zero => omega
  | succ len =>
      rw [window_take_pred]
      simp only [window_succ, PConfig.consSide]
      rw [window_consSide_succ]
      simp

theorem headD_window_zero (side : Nat -> Symbol) (blank : Symbol)
    {len : Nat} (hLen : 0 < len) :
    (window side 0 len).headD blank = side 0 := by
  cases len with
  | zero => omega
  | succ len => rfl

/- A computationally decidable finite universal quantifier.  Core Lean's
`List` deliberately has no Prop-valued `Forall` predicate. -/

noncomputable def All (P : α -> Prop) : List α -> Prop
  | [] => True
  | x :: xs => P x /\ All P xs

noncomputable def allDecidable (P : α -> Prop) [DecidablePred P] :
    (xs : List α) -> Decidable (All P xs)
  | [] => isTrue trivial
  | x :: xs =>
      match (inferInstance : Decidable (P x)),
          allDecidable P xs with
      | isTrue hx, isTrue hxs => isTrue ⟨hx, hxs⟩
      | isFalse hx, _ => isFalse (fun h => hx h.1)
      | _, isFalse hxs => isFalse (fun h => hxs h.2)

noncomputable instance {P : α → Prop} {xs : List α} [DecidablePred P] : Decidable (All P xs) :=
  allDecidable P xs

theorem All.of_mem {P : α -> Prop} {xs : List α}
    (h : All P xs) {x : α} (hx : x ∈ xs) : P x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases h with ⟨hy, hys⟩
      simp only [List.mem_cons] at hx
      rcases hx with hxy | hx
      · exact hxy ▸ hy
      · exact ih hys hx

/- ## Finite declarative certificates -/

/-- A local configuration: the two immediate words, symbol under the head,
and operational state. -/
structure MidWord (State : Type u) (Symbol : Type v) where
  left : List Symbol
  right : List Symbol
  center : Symbol
  state : State

noncomputable instance [DecidableEq State] [DecidableEq Symbol] : DecidableEq (MidWord State Symbol) := by
  rintro ⟨al, ar, ac, aq⟩ ⟨bl, br, bc, bq⟩
  exact decidable_of_iff (al = bl ∧ ar = br ∧ ac = bc ∧ aq = bq)
    (by simp only [MidWord.mk.injEq])

/-- The finite abstract execution state used as an n-gram certificate. -/
structure Cert (State : Type u) (Symbol : Type v) where
  leftWords : List (List Symbol)
  rightWords : List (List Symbol)
  mids : List (MidWord State Symbol)

noncomputable def rightSuccessor (action : PAction State Symbol)
    (mw : MidWord State Symbol) (edge : List Symbol) (leftLen : Nat)
    (blank : Symbol) : MidWord State Symbol where
  left := action.write :: mw.left.take (leftLen - 1)
  right := edge
  center := mw.right.headD blank
  state := action.next

noncomputable def leftSuccessor (action : PAction State Symbol)
    (mw : MidWord State Symbol) (edge : List Symbol) (rightLen : Nat)
    (blank : Symbol) : MidWord State Symbol where
  left := edge
  right := action.write :: mw.right.take (rightLen - 1)
  center := mw.left.headD blank
  state := action.next

/-- Declarative closure of one recorded local context.  The finite `All`
predicate is used deliberately: unlike an unbounded `forall edge`, this
proposition is directly decidable for finite certificates. -/
noncomputable def ClosedAt [DecidableEq Symbol] [DecidableEq State]
    (M : PTM State Symbol) (leftLen rightLen : Nat) (blank : Symbol)
    (cert : Cert State Symbol) (mw : MidWord State Symbol) : Prop :=
  match M mw.state mw.center with
  | none => False
  | some action =>
      match action.move with
      | Move.right =>
          mw.left ∈ cert.leftWords /\
          All (fun edge =>
            edge.take (rightLen - 1) = mw.right.drop 1 ->
              rightSuccessor action mw edge leftLen blank ∈ cert.mids)
            cert.rightWords
      | Move.left =>
          mw.right ∈ cert.rightWords /\
          All (fun edge =>
            edge.take (leftLen - 1) = mw.left.drop 1 ->
              leftSuccessor action mw edge rightLen blank ∈ cert.mids)
            cert.leftWords

noncomputable instance [DecidableEq Symbol] [DecidableEq State]
    {M : PTM State Symbol} {leftLen rightLen : Nat} {blank : Symbol}
    {cert : Cert State Symbol} {mw : MidWord State Symbol} :
    Decidable (ClosedAt M leftLen rightLen blank cert mw) := by
  unfold ClosedAt
  cases hAction : M mw.state mw.center with
  | none =>
      simp only
      exact inferInstance
  | some action =>
      simp only
      cases action.move <;> simp only <;> infer_instance

/-- A completely declarative, finite n-gram CPS certificate. -/
noncomputable def Valid [DecidableEq Symbol] [DecidableEq State]
    (M : PTM State Symbol) (start : State) (blank : Symbol)
    (leftLen rightLen : Nat) (cert : Cert State Symbol) : Prop :=
  0 < leftLen /\
  0 < rightLen /\
  All (fun word => word.length = leftLen) cert.leftWords /\
  All (fun word => word.length = rightLen) cert.rightWords /\
  All (fun mw =>
    mw.left.length = leftLen /\ mw.right.length = rightLen) cert.mids /\
  List.replicate leftLen blank ∈ cert.leftWords /\
  List.replicate rightLen blank ∈ cert.rightWords /\
  ({ left := List.replicate leftLen blank
     right := List.replicate rightLen blank
     center := blank
     state := start } : MidWord State Symbol) ∈ cert.mids /\
  All (ClosedAt M leftLen rightLen blank cert) cert.mids

/- ## Semantic invariant -/

noncomputable def MidWord.Matches (leftLen rightLen : Nat)
    (cfg : PConfig State Symbol) (mw : MidWord State Symbol) : Prop :=
  mw.state = cfg.state /\
  mw.center = cfg.center /\
  mw.left = window cfg.left 0 leftLen /\
  mw.right = window cfg.right 0 rightLen

/-- Every word starting at least one cell beyond the immediate word's start
(i.e. at tape distance at least two) occurs in the recorded set. -/
noncomputable def FarMatches (words : List (List Symbol)) (side : Nat -> Symbol)
    (len : Nat) : Prop :=
  forall start, 1 <= start -> window side start len ∈ words

noncomputable def InCert (leftLen rightLen : Nat) (cert : Cert State Symbol)
    (cfg : PConfig State Symbol) : Prop :=
  (exists mw, mw ∈ cert.mids /\ mw.Matches leftLen rightLen cfg) /\
  FarMatches cert.leftWords cfg.left leftLen /\
  FarMatches cert.rightWords cfg.right rightLen

theorem FarMatches.consSide
    {words : List (List Symbol)} {side : Nat -> Symbol} {len : Nat}
    (x : Symbol) (hImmediate : window side 0 len ∈ words)
    (hFar : FarMatches words side len) :
    FarMatches words (PConfig.consSide x side) len := by
  intro start hStart
  cases start with
  | zero => omega
  | succ start =>
      rw [window_consSide_succ]
      cases start with
      | zero => exact hImmediate
      | succ start =>
          exact hFar (start + 1) (by omega)

theorem FarMatches.tailSide
    {words : List (List Symbol)} {side : Nat -> Symbol} {len : Nat}
    (hFar : FarMatches words side len) :
    FarMatches words (PConfig.tailSide side) len := by
  intro start hStart
  rw [window_tailSide]
  exact hFar (start + 1) (by omega)

/- ## Soundness -/

namespace Valid

theorem initial_inCert [DecidableEq Symbol] [DecidableEq State]
    {M : PTM State Symbol} {start : State} {blank : Symbol}
    {leftLen rightLen : Nat} {cert : Cert State Symbol}
    (hValid : Valid M start blank leftLen rightLen cert) :
    InCert leftLen rightLen cert (PConfig.blank start blank) := by
  rcases hValid with
    ⟨_hLeftPos, _hRightPos, _hLeftLengths, _hRightLengths, _hMidLengths,
      hBlankLeft, hBlankRight, hInitial, _hClosed⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨
      { left := List.replicate leftLen blank
        right := List.replicate rightLen blank
        center := blank
        state := start }, hInitial, ?_⟩
    simp [MidWord.Matches, PConfig.blank, window_const]
  · intro wordStart _hStart
    simpa [PConfig.blank, window_const] using hBlankLeft
  · intro wordStart _hStart
    simpa [PConfig.blank, window_const] using hBlankRight

theorem step [DecidableEq Symbol] [DecidableEq State]
    {M : PTM State Symbol} {start : State} {blank : Symbol}
    {leftLen rightLen : Nat} {cert : Cert State Symbol}
    (hValid : Valid M start blank leftLen rightLen cert)
    {cfg : PConfig State Symbol}
    (hIn : InCert leftLen rightLen cert cfg) :
    exists next,
      M.step? cfg = some next /\ InCert leftLen rightLen cert next := by
  rcases hValid with
    ⟨hLeftPos, hRightPos, _hLeftLengths, _hRightLengths, _hMidLengths,
      _hBlankLeft, _hBlankRight, _hInitial, hClosed⟩
  rcases hIn with ⟨⟨mw, hMw, hMatches⟩, hFarLeft, hFarRight⟩
  rcases hMatches with ⟨hState, hCenter, hLeft, hRight⟩
  have hClose := hClosed.of_mem hMw
  cases hAction : M mw.state mw.center with
  | none =>
      simp [ClosedAt, hAction] at hClose
  | some action =>
      have hLookup : M cfg.state cfg.center = some action := by
        simpa [hState, hCenter] using hAction
      have hStep :
          M.step? cfg = some (PTM.stepAction cfg action) := by
        simp [PTM.step?, hLookup]
      cases hMove : action.move with
      | right =>
          have hCloseRight :
              mw.left ∈ cert.leftWords /\
              All (fun edge =>
                edge.take (rightLen - 1) = mw.right.drop 1 ->
                  rightSuccessor action mw edge leftLen blank ∈ cert.mids)
                cert.rightWords := by
            simpa [ClosedAt, hAction, hMove] using hClose
          let edge := window cfg.right 1 rightLen
          have hEdge : edge ∈ cert.rightWords :=
            hFarRight 1 (by omega)
          have hEdgePrefix :
              edge.take (rightLen - 1) = mw.right.drop 1 := by
            dsimp [edge]
            rw [window_one_take_pred_eq_tail_window_zero, <- hRight]
          have hNextMid :
              rightSuccessor action mw edge leftLen blank ∈ cert.mids :=
            (hCloseRight.2.of_mem hEdge) hEdgePrefix
          have hNextCenter : mw.right.headD blank = cfg.right 0 := by
            rw [hRight]
            exact headD_window_zero cfg.right blank hRightPos
          have hNextLeft :
              (rightSuccessor action mw edge leftLen blank).left =
                window (PTM.stepAction cfg action).left 0 leftLen := by
            rw [show (rightSuccessor action mw edge leftLen blank).left =
                action.write :: mw.left.take (leftLen - 1) by rfl]
            rw [hLeft]
            simp only [PTM.stepAction, hMove]
            change action.write :: (window cfg.left 0 leftLen).take (leftLen - 1) =
              window (PConfig.consSide action.write cfg.left) 0 leftLen
            rw [window_consSide_zero action.write cfg.left hLeftPos]
          have hNextRight :
              (rightSuccessor action mw edge leftLen blank).right =
                window (PTM.stepAction cfg action).right 0 rightLen := by
            dsimp [rightSuccessor, edge, PTM.stepAction]
            rw [hMove]
            exact (window_tailSide cfg.right 0 rightLen).symm
          refine ⟨PTM.stepAction cfg action, hStep, ?_⟩
          refine ⟨⟨rightSuccessor action mw edge leftLen blank, hNextMid, ?_⟩,
            ?_, ?_⟩
          · refine ⟨?_, ?_, hNextLeft, hNextRight⟩
            · simp [rightSuccessor, PTM.stepAction, hMove]
            · simpa [rightSuccessor, PTM.stepAction, hMove] using hNextCenter
          · have hImmediate : window cfg.left 0 leftLen ∈ cert.leftWords := by
              rw [<- hLeft]
              exact hCloseRight.1
            simp only [PTM.stepAction, hMove]
            change FarMatches cert.leftWords
              (PConfig.consSide action.write cfg.left) leftLen
            exact hFarLeft.consSide action.write hImmediate
          · simp only [PTM.stepAction, hMove]
            change FarMatches cert.rightWords
              (PConfig.tailSide cfg.right) rightLen
            exact hFarRight.tailSide
      | left =>
          have hCloseLeft :
              mw.right ∈ cert.rightWords /\
              All (fun edge =>
                edge.take (leftLen - 1) = mw.left.drop 1 ->
                  leftSuccessor action mw edge rightLen blank ∈ cert.mids)
                cert.leftWords := by
            simpa [ClosedAt, hAction, hMove] using hClose
          let edge := window cfg.left 1 leftLen
          have hEdge : edge ∈ cert.leftWords :=
            hFarLeft 1 (by omega)
          have hEdgePrefix :
              edge.take (leftLen - 1) = mw.left.drop 1 := by
            dsimp [edge]
            rw [window_one_take_pred_eq_tail_window_zero, <- hLeft]
          have hNextMid :
              leftSuccessor action mw edge rightLen blank ∈ cert.mids :=
            (hCloseLeft.2.of_mem hEdge) hEdgePrefix
          have hNextCenter : mw.left.headD blank = cfg.left 0 := by
            rw [hLeft]
            exact headD_window_zero cfg.left blank hLeftPos
          have hNextLeft :
              (leftSuccessor action mw edge rightLen blank).left =
                window (PTM.stepAction cfg action).left 0 leftLen := by
            dsimp [leftSuccessor, edge, PTM.stepAction]
            rw [hMove]
            exact (window_tailSide cfg.left 0 leftLen).symm
          have hNextRight :
              (leftSuccessor action mw edge rightLen blank).right =
                window (PTM.stepAction cfg action).right 0 rightLen := by
            rw [show (leftSuccessor action mw edge rightLen blank).right =
                action.write :: mw.right.take (rightLen - 1) by rfl]
            rw [hRight]
            simp only [PTM.stepAction, hMove]
            change action.write :: (window cfg.right 0 rightLen).take (rightLen - 1) =
              window (PConfig.consSide action.write cfg.right) 0 rightLen
            rw [window_consSide_zero action.write cfg.right hRightPos]
          refine ⟨PTM.stepAction cfg action, hStep, ?_⟩
          refine ⟨⟨leftSuccessor action mw edge rightLen blank, hNextMid, ?_⟩,
            ?_, ?_⟩
          · refine ⟨?_, ?_, hNextLeft, hNextRight⟩
            · simp [leftSuccessor, PTM.stepAction, hMove]
            · simpa [leftSuccessor, PTM.stepAction, hMove] using hNextCenter
          · simp only [PTM.stepAction, hMove]
            change FarMatches cert.leftWords
              (PConfig.tailSide cfg.left) leftLen
            exact hFarLeft.tailSide
          · have hImmediate : window cfg.right 0 rightLen ∈ cert.rightWords := by
              rw [<- hRight]
              exact hCloseLeft.1
            simp only [PTM.stepAction, hMove]
            change FarMatches cert.rightWords
              (PConfig.consSide action.write cfg.right) rightLen
            exact hFarRight.consSide action.write hImmediate

theorem run?_exists [DecidableEq Symbol] [DecidableEq State]
    {M : PTM State Symbol} {start : State} {blank : Symbol}
    {leftLen rightLen : Nat} {cert : Cert State Symbol}
    (hValid : Valid M start blank leftLen rightLen cert)
    {cfg : PConfig State Symbol}
    (hIn : InCert leftLen rightLen cert cfg) :
    forall steps, exists result,
      M.run? cfg steps = some result /\
      InCert leftLen rightLen cert result := by
  intro steps
  induction steps with
  | zero => exact ⟨cfg, rfl, hIn⟩
  | succ steps ih =>
      rcases ih with ⟨middle, hRun, hMiddle⟩
      rcases hValid.step hMiddle with ⟨result, hStep, hResult⟩
      refine ⟨result, ?_, hResult⟩
      simp [PTM.run?, hRun, hStep]

/-- A valid finite n-gram CPS certificate proves a genuinely infinite run of
the partial machine from the blank tape. -/
theorem nonhalts [DecidableEq Symbol] [DecidableEq State]
    {M : PTM State Symbol} {start : State} {blank : Symbol}
    {leftLen rightLen : Nat} {cert : Cert State Symbol}
    (hValid : Valid M start blank leftLen rightLen cert) :
    M.Nonhalts start blank := by
  intro steps
  rcases hValid.run?_exists hValid.initial_inCert steps with
    ⟨result, hRun, _hIn⟩
  exact ⟨result, hRun⟩

end Valid

end NGramCPS

end

end OpenProofs.Lib.BBNGram

end

section

/- Three-state machine semantics and finite proof-checking constructions. -/

section

/- Three-state shift bounds using finite certificates for nonhalting runs. -/

namespace OpenProofs.Lib.BBThree

open Turing Turing.BusyBeaver
open OpenProofs.BusyBeaver
open OpenProofs.Lib.BBNGram

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbDir : Move → Dir
  | .left => .left
  | .right => .right

noncomputable def bbMove : Dir → Move
  | .left => .left
  | .right => .right

noncomputable def bbPCfg (q : Fin 3) (T : Tape Bool) : PConfig (Fin 3) Bool :=
  ⟨q, T.left.nth, T.head, T.right.nth⟩

noncomputable def bbProject (c : Cfg Bool (Fin 3)) : Option (PConfig (Fin 3) Bool) :=
  c.q.map (fun q => bbPCfg q c.tape)

noncomputable def bbPTM (M : Machine Bool (Fin 3)) : PTM (Fin 3) Bool :=
  fun q a => (M q a).bind fun p =>
    p.1.map (fun r => ⟨p.2.symbol, bbMove p.2.dir, r⟩)

lemma bbStepSome (M : Machine Bool (Fin 3)) (q : Fin 3) (T : Tape Bool) :
    M.step ⟨some q, T⟩ =
      (M q T.head).map (fun p => ⟨p.1, (T.write p.2.symbol).move p.2.dir⟩) := rfl

lemma bbStepNone (M : Machine Bool (Fin 3)) (T : Tape Bool) :
    M.step ⟨none, T⟩ = none := rfl

lemma bbPCfgAction (q r : Fin 3) (T : Tape Bool) (a : Bool) (d : Dir) :
    PTM.stepAction (bbPCfg q T) ⟨a, bbMove d, r⟩ =
      bbPCfg r ((T.write a).move d) := by
  rcases T with ⟨b, L, R⟩
  cases d <;> apply PConfig.ext
  all_goals try rfl
  all_goals try { simp [bbPCfg, PTM.stepAction, bbMove, bb2MoveLeft, bb2MoveRight] }
  all_goals intro n; cases n <;>
    simp [bbPCfg, PTM.stepAction, bbMove, bb2MoveLeft, bb2MoveRight]

lemma bbProjectStep (M : Machine Bool (Fin 3)) (c : Cfg Bool (Fin 3)) :
    (M.step c).bind bbProject = (bbProject c).bind (bbPTM M).step? := by
  rcases c with ⟨_ | q, T⟩
  · rfl
  rw [bbStepSome]
  change ((M q T.head).map _).bind bbProject =
    (bbPTM M q T.head).map (PTM.stepAction (bbPCfg q T))
  rcases h : M q T.head with _ | ⟨_ | r, ⟨a, d⟩⟩
  · simp [bbPTM, h]
  · simp [bbPTM, h, bbProject]
  · simp only [Option.map_some, Option.bind_some, bbProject, bbPTM, h]
    simp only [bbPCfgAction]

lemma bbProjectRun (M : Machine Bool (Fin 3)) (c : Cfg Bool (Fin 3)) (k : Nat) :
    (M.multiStep c k).bind bbProject =
      (bbProject c).bind (fun p => (bbPTM M).run? p k) := by
  induction k with
  | zero => simp [PTM.run?]
  | succ k ih =>
      rw [Machine.multiStep_succ, Option.bind_assoc]
      simp only [bbProjectStep, ← Option.bind_assoc, ih, PTM.run?]

lemma bbProjectInit : bbProject (Machine.init []) =
    some (PConfig.blank (0 : Fin 3) false) := by
  rfl

lemma bbNonhalts (M : Machine Bool (Fin 3))
    (h : (bbPTM M).Nonhalts (0 : Fin 3) false) : ¬ M.IsHalting := by
  intro hM
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  obtain ⟨p, hp⟩ := h (k + 1)
  have he := bbProjectRun M (Machine.init []) (k + 1)
  rw [bbProjectInit, Option.bind_some, hp, hk] at he
  cases he

end OpenProofs.Lib.BBThree
end

section

/- Write-history augmentation adapted from VladimirReshetnikov/ProveIt,
commit 1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0.
Source: Computability/BusyBeaver/Lean/BusyBeaver/BB3/NGramBuilder.lean.
Forgetting the auxiliary history preserves every continuing transition. -/

namespace OpenProofs.Lib.BBThree
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev BBTable := PTM (Fin 3) Bool

namespace Builder
/-- A tape symbol augmented with a bounded history of writes to its cell. -/
structure HistorySymbol where
  bit : Bool
  history : List (Fin 3 × Bool)

noncomputable instance : DecidableEq HistorySymbol := by
  rintro ⟨ab, ah⟩ ⟨bb, bh⟩
  exact decidable_of_iff (ab = bb ∧ ah = bh) (by simp only [HistorySymbol.mk.injEq])

noncomputable def historyTransition (depth : Nat) (table : BBTable) :
    PTM (Fin 3) HistorySymbol :=
  fun state symbol => do
    let action <- table state symbol.bit
    pure
      { write :=
          { bit := action.write
            history := ((state, symbol.bit) :: symbol.history).take depth }
        move := action.move
        next := action.next }

theorem history_projects (depth : Nat) (table : BBTable) :
    PTM.Projects (historyTransition depth table) table
      (fun state => state) HistorySymbol.bit := by
  intro state symbol action hAction
  unfold historyTransition at hAction
  cases hLookup : table state symbol.bit with
  | none => simp [hLookup] at hAction
  | some goAction =>
      have hEq :
          ({ write :=
              { bit := goAction.write
                history := ((state, symbol.bit) :: symbol.history).take depth }
             move := goAction.move
             next := goAction.next } : PAction (Fin 3) HistorySymbol) =
            action := by
        simpa [hLookup] using hAction
      subst action
      simp [PAction.map]

end Builder
end OpenProofs.Lib.BBThree
end

section

/- A lazy exhaustive search for the three-state shift bound. -/

namespace OpenProofs.Lib.BBThree
open Turing Turing.BusyBeaver
open OpenProofs.BusyBeaver
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbEmpty : BBTable := fun _ _ => none

noncomputable def bbSet (table : BBTable) (q : Fin 3) (bit : Bool)
    (action : PAction (Fin 3) Bool) : BBTable :=
  fun q' bit' => if q' = q ∧ bit' = bit then some action else table q' bit'

lemma bbSetExtends {table larger : BBTable} (h : larger.Extends table)
    {q : Fin 3} {bit : Bool} {action : PAction (Fin 3) Bool}
    (ha : larger q bit = some action) : larger.Extends (bbSet table q bit action) := by
  intro q' bit' action' he
  by_cases hx : q' = q ∧ bit' = bit
  · rcases hx with ⟨rfl, rfl⟩
    simp only [bbSet, and_self, if_true, Option.some.injEq] at he
    subst action'
    exact ha
  · exact h q' bit' action' (by simpa [bbSet, hx] using he)

noncomputable def bbActionList : List (PAction (Fin 3) Bool) :=
  [⟨false,.left,0⟩, ⟨false,.right,0⟩, ⟨true,.left,0⟩, ⟨true,.right,0⟩,
   ⟨false,.left,1⟩, ⟨false,.right,1⟩, ⟨true,.left,1⟩, ⟨true,.right,1⟩,
   ⟨false,.left,2⟩, ⟨false,.right,2⟩, ⟨true,.left,2⟩, ⟨true,.right,2⟩]

lemma bbActionMem (action : PAction (Fin 3) Bool) : action ∈ bbActionList := by
  rcases action with ⟨w, d, q⟩
  fin_cases q <;> cases w <;> cases d <;> simp [bbActionList]

noncomputable def bbSearch (leaf : BBTable → Bool) : Nat → BBTable → PConfig (Fin 3) Bool → Bool
  | 0, table, _cfg => leaf table
  | fuel + 1, table, cfg =>
      match table cfg.state cfg.center with
      | some action => bbSearch leaf fuel table (PTM.stepAction cfg action)
      | none => bbActionList.all (fun action =>
          bbSearch leaf fuel (bbSet table cfg.state cfg.center action)
            (PTM.stepAction cfg action))

noncomputable def bbLeafSound (leaf : BBTable → Bool) : Prop :=
  ∀ table, leaf table = true → table.Nonhalts (0 : Fin 3) false

lemma bbPartialStep {M : Machine Bool (Fin 3)} {c : Cfg Bool (Fin 3)}
    {cfg : PConfig (Fin 3) Bool} {action : PAction (Fin 3) Bool}
    (hc : bbProject c = some cfg)
    (ha : bbPTM M cfg.state cfg.center = some action) :
    ∃ d, M.step c = some d ∧ bbProject d = some (PTM.stepAction cfg action) := by
  have h := bbProjectStep M c
  rw [hc, Option.bind_some, PTM.step?, ha, Option.map_some] at h
  cases he : M.step c with
  | none => simp [he] at h
  | some d => exact ⟨d, rfl, by simpa [he] using h⟩

lemma bbMultiStepFromOne (M : Machine Bool (Fin 3)) (c : Cfg Bool (Fin 3)) (k : Nat) :
    M.multiStep c (k + 1) = (M.step c).bind (fun d => M.multiStep d k) := by
  rw [Nat.add_comm, bbMultiStepAdd, Machine.multiStep_one]

lemma bbSearchSound {leaf : BBTable → Bool} (hLeaf : bbLeafSound leaf) :
    ∀ fuel table cfg (M : Machine Bool (Fin 3)) c,
      bbSearch leaf fuel table cfg = true → (bbPTM M).Extends table →
      bbProject c = some cfg → M.IsHalting →
      M.multiStep c (fuel + 1) = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro table cfg M c hCheck hExt _hc hM
      exact (bbNonhalts M (hExt.nonhalts (hLeaf table hCheck)) hM).elim
  | succ fuel ih =>
      intro table cfg M c hCheck hExt hc hM
      cases ht : table cfg.state cfg.center with
      | some action =>
          have ha := hExt cfg.state cfg.center action ht
          obtain ⟨d, hd, hp⟩ := bbPartialStep hc ha
          rw [bbMultiStepFromOne, hd, Option.bind_some]
          apply ih table (PTM.stepAction cfg action) M d _ hExt hp hM
          simpa [bbSearch, ht] using hCheck
      | none =>
          rcases c with ⟨_ | q, T⟩
          · simp [bbProject] at hc
          have hcfg : cfg = bbPCfg q T := by
            simpa [bbProject] using hc.symm
          subst cfg
          change table q T.head = none at ht
          cases hm : M q T.head with
          | none =>
              apply Machine.multiStep_eq_none_mono (n := 1) _ (by omega)
              simp [bbStepSome, hm]
          | some pair =>
              rcases pair with ⟨_ | r, ⟨w, direction⟩⟩
              · apply Machine.multiStep_eq_none_mono (n := 2) _ (by omega)
                rw [bbMultiStepFromOne]
                simp [bbStepSome, hm, bbStepNone]
              · let action : PAction (Fin 3) Bool := ⟨w, bbMove direction, r⟩
                have ha : bbPTM M q T.head = some action := by
                  simp [bbPTM, hm, action]
                have hs : (bbPTM M).Extends (bbSet table q T.head action) :=
                  bbSetExtends hExt ha
                have hb : bbSearch leaf fuel (bbSet table q T.head action)
                    (PTM.stepAction (bbPCfg q T) action) = true := by
                  have hall : bbActionList.all (fun action =>
                      bbSearch leaf fuel (bbSet table q T.head action)
                        (PTM.stepAction (bbPCfg q T) action)) = true := by
                    simpa [bbSearch, ht, bbPCfg] using hCheck
                  exact (List.all_eq_true.mp hall) action (bbActionMem action)
                obtain ⟨d, hd, hp⟩ := bbPartialStep hc ha
                rw [bbMultiStepFromOne, hd, Option.bind_some]
                exact ih _ _ M d hb hs hp hM

lemma bbUpperOfSearch {leaf : BBTable → Bool} (hLeaf : bbLeafSound leaf)
    (hCheck : bbSearch leaf 21 bbEmpty (PConfig.blank (0 : Fin 3) false) = true)
    (M : Machine Bool (Fin 3)) (hM : M.IsHalting) : M.haltingNumber ≤ 21 := by
  apply sInf_le
  refine ⟨21, ?_, rfl⟩
  apply bbSearchSound hLeaf 21 bbEmpty (PConfig.blank (0 : Fin 3) false) M
    (Machine.init []) hCheck _ bbProjectInit hM
  intro q b action h
  cases h

end OpenProofs.Lib.BBThree
end

section

/- Finite transition-table and certificate data for three-state machines. -/

namespace OpenProofs.Lib.BBThree
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable instance bbValidDecidable {S A : Type*} [DecidableEq S] [DecidableEq A]
    (M : PTM S A) (start : S) (blank : A) (l r : Nat) (c : NGramCPS.Cert S A) :
    Decidable (NGramCPS.Valid M start blank l r c) := by
  unfold NGramCPS.Valid
  infer_instance

noncomputable def bbCodeAction (n : Nat) : Option (PAction (Fin 3) Bool) :=
  match n with
  | 5 => some ⟨false, .left, 0⟩
  | 6 => some ⟨false, .right, 0⟩
  | 7 => some ⟨true, .left, 0⟩
  | 8 => some ⟨true, .right, 0⟩
  | 9 => some ⟨false, .left, 1⟩
  | 10 => some ⟨false, .right, 1⟩
  | 11 => some ⟨true, .left, 1⟩
  | 12 => some ⟨true, .right, 1⟩
  | 13 => some ⟨false, .left, 2⟩
  | 14 => some ⟨false, .right, 2⟩
  | 15 => some ⟨true, .left, 2⟩
  | 16 => some ⟨true, .right, 2⟩
  | _ => none

noncomputable def bbFromCodes (a b c d e f : Nat) : BBTable :=
  fun q bit => bbCodeAction (match q.val with
    | 0 => if bit then b else a
    | 1 => if bit then d else c
    | _ => if bit then f else e)

end OpenProofs.Lib.BBThree
end

section

/- A finite cache carries a separately checked proof for each stored table. -/

namespace OpenProofs.Lib.BBThree
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure BBWitness where
  table : BBTable
  nonhalts : table.Nonhalts (0 : Fin 3) false

inductive BBCache where
  | empty
  | node (key : Nat) (value : BBWitness) (left right : BBCache)

noncomputable def bbFind (key : Nat) : BBCache → Option BBWitness
  | .empty => none
  | .node k value left right =>
      if key < k then bbFind key left
      else if k < key then bbFind key right else some value

noncomputable def bbActionKey : Option (PAction (Fin 3) Bool) → Nat
  | none => 0
  | some action => 1 + 4 * action.next.val + (if action.write then 2 else 0) +
      (match action.move with | .left => 0 | .right => 1)

noncomputable def bbKey (table : BBTable) : Nat :=
  (((((bbActionKey (table 0 false) * 13 + bbActionKey (table 0 true)) * 13 +
    bbActionKey (table 1 false)) * 13 + bbActionKey (table 1 true)) * 13 +
    bbActionKey (table 2 false)) * 13 + bbActionKey (table 2 true))

noncomputable def bbSame (table other : BBTable) : Bool :=
  ([0,1,2] : List (Fin 3)).all (fun q =>
    decide (table q false = other q false) && decide (table q true = other q true))

lemma bbSameSound {table other : BBTable} (h : bbSame table other = true) :
    table = other := by
  funext q bit
  have hq : q ∈ ([0,1,2] : List (Fin 3)) := by fin_cases q <;> simp
  have hp := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) q hq)
  cases bit
  · exact of_decide_eq_true hp.1
  · exact of_decide_eq_true hp.2

noncomputable def bbCached (cache : BBCache) (table : BBTable) : Bool :=
  match bbFind (bbKey table) cache with
  | none => false
  | some witness => bbSame table witness.table

lemma bbCachedSound (cache : BBCache) : bbLeafSound (bbCached cache) := by
  intro table h
  unfold bbCached at h
  cases he : bbFind (bbKey table) cache with
  | none => simp [he] at h
  | some witness =>
      have hs : table = witness.table := bbSameSound (by simpa [he] using h)
      rw [hs]
      exact witness.nonhalts

noncomputable def bbClosed (table : BBTable) (states : List (Fin 3)) : Bool :=
  decide ((0 : Fin 3) ∈ states) && states.all (fun q =>
    ([false,true] : List Bool).all (fun bit =>
      match table q bit with
      | none => false
      | some a => decide (a.next ∈ states)))

lemma bbClosedSound {table : BBTable} {states : List (Fin 3)}
    (h : bbClosed table states = true) : table.Nonhalts (0 : Fin 3) false := by
  have hs := Bool.and_eq_true_iff.mp h
  have ht : ∀ q ∈ states, ∀ bit, ∃ a, table q bit = some a ∧ a.next ∈ states := by
    intro q hq bit
    have hb : bit ∈ ([false,true] : List Bool) := by cases bit <;> simp
    have he := (List.all_eq_true.mp ((List.all_eq_true.mp hs.2) q hq)) bit hb
    cases ha : table q bit with
    | none => simp [ha] at he
    | some a => exact ⟨a, rfl, of_decide_eq_true (by simpa [ha] using he)⟩
  have hr : ∀ steps, ∃ cfg, table.run? (PConfig.blank (0 : Fin 3) false) steps = some cfg ∧
      cfg.state ∈ states := by
    intro steps
    induction steps with
    | zero => exact ⟨_, rfl, of_decide_eq_true hs.1⟩
    | succ steps ih =>
        obtain ⟨cfg, hc, hstate⟩ := ih
        obtain ⟨action, ha, hn⟩ := ht cfg.state hstate cfg.center
        refine ⟨PTM.stepAction cfg action, ?_, ?_⟩
        · simp [PTM.run?, hc, PTM.step?, ha]
        · cases hm : action.move <;> simpa [PTM.stepAction, hm] using hn
  intro steps
  obtain ⟨cfg, hc, _⟩ := hr steps
  exact ⟨cfg, hc⟩

noncomputable def bbCacheLeaf (cache : BBCache) (table : BBTable) : Bool :=
  bbClosed table [0] || bbClosed table [0,1] || bbClosed table [0,2] ||
  bbClosed table [0,1,2] || bbCached cache table

lemma bbCacheLeafSound (cache : BBCache) : bbLeafSound (bbCacheLeaf cache) := by
  intro table h
  simp only [bbCacheLeaf, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact bbClosedSound h
  · exact bbClosedSound h
  · exact bbClosedSound h
  · exact bbClosedSound h
  · exact bbCachedSound cache table h

end OpenProofs.Lib.BBThree
end

section

/- Finite-list execution for the bounded search. -/

namespace OpenProofs.Lib.BBThree
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure BBFiniteCfg where
  state : Fin 3
  center : Bool
  left : List Bool
  right : List Bool

noncomputable def bbExpand (cfg : BBFiniteCfg) : PConfig (Fin 3) Bool :=
  ⟨cfg.state, fun n => cfg.left.getD n false, cfg.center, fun n => cfg.right.getD n false⟩

noncomputable def bbFiniteStep (cfg : BBFiniteCfg) (a : PAction (Fin 3) Bool) : BBFiniteCfg :=
  match a.move with
  | .left => ⟨a.next, cfg.left.headD false, cfg.left.tail, a.write :: cfg.right⟩
  | .right => ⟨a.next, cfg.right.headD false, a.write :: cfg.left, cfg.right.tail⟩

lemma bbExpandStep (cfg : BBFiniteCfg) (a : PAction (Fin 3) Bool) :
    bbExpand (bbFiniteStep cfg a) = PTM.stepAction (bbExpand cfg) a := by
  rcases cfg with ⟨q, b, L, R⟩
  rcases a with ⟨w, d, r⟩
  cases d <;> apply PConfig.ext
  all_goals try rfl
  all_goals try { cases L <;> cases R <;> rfl }
  all_goals intro n; cases n <;> cases L <;> cases R <;> rfl

noncomputable def bbFiniteSearch (leaf : BBTable → Bool) : Nat → BBTable → BBFiniteCfg → Bool
  | 0, table, _cfg => leaf table
  | fuel + 1, table, cfg =>
      match table cfg.state cfg.center with
      | some action => bbFiniteSearch leaf fuel table (bbFiniteStep cfg action)
      | none => bbActionList.all (fun action =>
          bbFiniteSearch leaf fuel (bbSet table cfg.state cfg.center action)
            (bbFiniteStep cfg action))

lemma bbFiniteUnassigned (leaf : BBTable → Bool) (fuel : Nat) (table : BBTable)
    (cfg : BBFiniteCfg) (h : table cfg.state cfg.center = none) :
    bbFiniteSearch leaf (fuel + 1) table cfg =
      bbActionList.all (fun action =>
        bbFiniteSearch leaf fuel (bbSet table cfg.state cfg.center action)
          (bbFiniteStep cfg action)) := by
  rw [bbFiniteSearch, h]

lemma bbFiniteAssigned (leaf : BBTable → Bool) (fuel : Nat) (table : BBTable)
    (cfg : BBFiniteCfg) (a : PAction (Fin 3) Bool)
    (h : table cfg.state cfg.center = some a) :
    bbFiniteSearch leaf (fuel + 1) table cfg =
      bbFiniteSearch leaf fuel table (bbFiniteStep cfg a) := by
  rw [bbFiniteSearch, h]

lemma bbFiniteSearchEq (leaf : BBTable → Bool) (fuel : Nat) (table : BBTable)
    (cfg : BBFiniteCfg) :
    bbFiniteSearch leaf fuel table cfg = bbSearch leaf fuel table (bbExpand cfg) := by
  induction fuel generalizing table cfg with
  | zero => rfl
  | succ fuel ih =>
      simp only [bbFiniteSearch, bbSearch, bbExpand]
      cases ht : table cfg.state cfg.center with
      | none =>
          simp only
          congr 1
          funext action
          rw [ih, bbExpandStep]
          rfl
      | some action =>
          simp only
          rw [ih, bbExpandStep]
          rfl

end OpenProofs.Lib.BBThree
end

end

section

/- A concrete machine attaining twenty-one shifts. -/

namespace OpenProofs.Lib.BBThree
open Turing Turing.BusyBeaver
open OpenProofs.BusyBeaver
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbChampion : Machine Bool (Fin 3) := fun q bit =>
  match q.val, bit with
  | 0, false => some (some 1, ⟨true, .right⟩)
  | 0, true => some (none, ⟨true, .right⟩)
  | 1, false => some (some 1, ⟨true, .left⟩)
  | 1, true => some (some 2, ⟨false, .right⟩)
  | _, false => some (some 2, ⟨true, .left⟩)
  | _, true => some (some 0, ⟨true, .left⟩)

lemma bbChampionNumber : bbChampion.haltingNumber = 21 := by
  apply Machine.haltingNumber_def _ 21
  · exact ⟨_, rfl⟩
  · rfl

lemma bbChampionHalting : bbChampion.IsHalting := by
  apply (Machine.isHalting_iff_exists_haltsAt _).mpr
  exact ⟨21, rfl⟩

lemma bbThreeLower : 21 ≤ _root_.BusyBeaver.BB 3 := by
  have h : (21 : ENat) ≤ (_root_.BusyBeaver.BB 3 : ENat) := by
    rw [sanity_check 3]
    obtain ⟨e, he⟩ := bbExists_pointed_equiv (α := Bool) (β := Fin 2) (by decide)
    have := bbChampionHalting
    exact le_sSup ⟨bbTransportMachine e (Equiv.refl (Fin 3)) bbChampion,
      bbTransport_isHalting e he (Equiv.refl (Fin 3)) rfl _,
      (bbTransport_haltingNumber e he (Equiv.refl (Fin 3)) rfl _).trans bbChampionNumber⟩
  exact_mod_cast h

end OpenProofs.Lib.BBThree

end
