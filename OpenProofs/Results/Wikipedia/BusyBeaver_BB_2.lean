import OpenProofs.Results.Wikipedia.BusyBeaver_sanity_check

/-! The two-state, two-symbol Busy Beaver shift bound is six.

Transport preserves the blank symbol and initial state, reducing arbitrary candidates
to Boolean symbols and states. Each transition has thirteen possible forms, including
both immediate halting and a final write/move to the halting state.

The exhaustive case split follows the transitions actually read from a blank tape.
Every leaf either reduces to halting within six steps or uses a proved non-halting
invariant: a closed live-state set, an exact configuration cycle, or a blank-frontier
cycle with an arbitrary untouched tail. The 68 cycle families are proved by induction
on repeated finite blocks. A concrete six-step machine attains the upper bound.
Python emitted the finite case tree; Lean checks its coverage and every proof leaf. -/

open Turing Turing.BusyBeaver BusyBeaver
namespace OpenProofs.BusyBeaver

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def bb2Transition (i : Fin 13) : Option (Option Bool × Stmt Bool) :=
  match i.val with
  | 0 => none
  | 1 => some (none, ⟨false, .left⟩)
  | 2 => some (none, ⟨false, .right⟩)
  | 3 => some (none, ⟨true, .left⟩)
  | 4 => some (none, ⟨true, .right⟩)
  | 5 => some (some false, ⟨false, .left⟩)
  | 6 => some (some false, ⟨false, .right⟩)
  | 7 => some (some false, ⟨true, .left⟩)
  | 8 => some (some false, ⟨true, .right⟩)
  | 9 => some (some true, ⟨false, .left⟩)
  | 10 => some (some true, ⟨false, .right⟩)
  | 11 => some (some true, ⟨true, .left⟩)
  | _ => some (some true, ⟨true, .right⟩)

def bb2Machine (a b c d : Fin 13) : Machine Bool Bool :=
  fun q s => bb2Transition (if q then if s then d else c else if s then b else a)

lemma bb2TransitionSurjective : Function.Surjective bb2Transition := by
  rintro (_ | ⟨_ | (_ | _), ⟨_ | _, _ | _⟩⟩) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
      exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ |
      exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩

lemma bb2MachineSurjective (M : Machine Bool Bool) :
    ∃ a b c d, bb2Machine a b c d = M := by
  obtain ⟨a, ha⟩ := bb2TransitionSurjective (M false false)
  obtain ⟨b, hb⟩ := bb2TransitionSurjective (M false true)
  obtain ⟨c, hc⟩ := bb2TransitionSurjective (M true false)
  obtain ⟨d, hd⟩ := bb2TransitionSurjective (M true true)
  refine ⟨a, b, c, d, ?_⟩
  funext q s
  cases q <;> cases s <;> simp [bb2Machine, ha, hb, hc, hd]

lemma bb2ChampionSix : (bb2Machine 12 11 7 4).haltingNumber = 6 := by
  apply Machine.haltingNumber_def _ 6
  · exact ⟨_, rfl⟩
  · rfl

lemma bb2ChampionHalting : (bb2Machine 12 11 7 4).IsHalting := by
  apply (Machine.isHalting_iff_exists_haltsAt _).mpr
  exact ⟨6, rfl⟩

lemma bb2Lower : 6 ≤ BB 2 := by
  have h : (6 : ENat) ≤ (BB 2 : ENat) := by
    rw [sanity_check 2]
    obtain ⟨e, he⟩ := bbExists_pointed_equiv (α := Bool) (β := Fin 2) (by decide)
    have := bb2ChampionHalting
    exact le_sSup ⟨bbTransportMachine e e (bb2Machine 12 11 7 4),
      bbTransport_isHalting e he e he _,
      (bbTransport_haltingNumber e he e he _).trans bb2ChampionSix⟩
  exact_mod_cast h

lemma bbMultiStepAdd {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (a b : ℕ) :
    M.multiStep c (a + b) = (M.multiStep c a).bind (fun d => M.multiStep d b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Machine.multiStep_succ, ih]
    simp only [Option.bind_assoc, Machine.multiStep_succ]

lemma bbNonhaltOfClosedSteps {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (P : Cfg Γ Λ → Prop) (k : ℕ) (hk : 0 < k)
    (hinit : P (Machine.init []))
    (hstep : ∀ c, P c → ∃ d, P d ∧ M.multiStep c k = some d) : ¬ M.IsHalting := by
  have hrun : ∀ j, ∃ c, P c ∧ M.multiStep (Machine.init []) (j * k) = some c := by
    intro j
    induction j with
    | zero => exact ⟨_, hinit, by simp⟩
    | succ j ih =>
      obtain ⟨c, hc, hr⟩ := ih
      obtain ⟨d, hd, hs⟩ := hstep c hc
      refine ⟨d, hd, ?_⟩
      rw [Nat.succ_mul, bbMultiStepAdd, hr, Option.bind_some, hs]
  intro hM
  obtain ⟨j, hj⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  obtain ⟨c, _, hc⟩ := hrun (j + 1)
  have hle : j + 1 ≤ (j + 1) * k := by nlinarith
  have hz := Machine.multiStep_eq_none_mono hj hle
  rw [hc] at hz
  exact Option.some_ne_none _ hz

lemma bbNonhaltOfClosedStepsFrom {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (P : Cfg Γ Λ → Prop) (k a : ℕ) (hk : 0 < k)
    (c₀ : Cfg Γ Λ) (hc₀ : P c₀) (hinit : M.multiStep (Machine.init []) a = some c₀)
    (hstep : ∀ c, P c → ∃ d, P d ∧ M.multiStep c k = some d) : ¬ M.IsHalting := by
  have hrun : ∀ j, ∃ c, P c ∧ M.multiStep (Machine.init []) (a + j * k) = some c := by
    intro j
    induction j with
    | zero => exact ⟨_, hc₀, by simpa using hinit⟩
    | succ j ih =>
      obtain ⟨c, hc, hr⟩ := ih
      obtain ⟨d, hd, hs⟩ := hstep c hc
      refine ⟨d, hd, ?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc, bbMultiStepAdd, hr, Option.bind_some, hs]
  intro hM
  obtain ⟨j, hj⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  obtain ⟨c, _, hc⟩ := hrun (j + 1)
  have hle : j + 1 ≤ a + (j + 1) * k := by nlinarith
  have hz := Machine.multiStep_eq_none_mono hj hle
  rw [hc] at hz
  exact Option.some_ne_none _ hz



lemma bb2Init : (Machine.init [] : Cfg Bool Bool) =
    ⟨some false, ⟨false, default, default⟩⟩ := rfl

lemma bb2HeadBlank : (default : ListBlank Bool).head = false := rfl
lemma bb2TailBlank : (default : ListBlank Bool).tail = default := rfl
lemma bb2ConsBlank : (default : ListBlank Bool).cons false = default := by
  simpa only [bb2HeadBlank, bb2TailBlank] using
    (ListBlank.cons_head_tail (default : ListBlank Bool))

lemma bb2StepSome (M : Machine Bool Bool) (q : Bool) (T : Tape Bool) :
    M.step ⟨some q, T⟩ =
      (M q T.head).map (fun p => ⟨p.1, (T.write p.2.symbol).move p.2.dir⟩) := by
  rfl

lemma bb2StepNone (M : Machine Bool Bool) (T : Tape Bool) :
    M.step ⟨none, T⟩ = none := rfl

lemma bb2MoveLeft (a : Bool) (L R : ListBlank Bool) :
    (⟨a, L, R⟩ : Tape Bool).move .left = ⟨L.head, L.tail, R.cons a⟩ := rfl

lemma bb2MoveRight (a : Bool) (L R : ListBlank Bool) :
    (⟨a, L, R⟩ : Tape Bool).move .right = ⟨R.head, L.cons a, R.tail⟩ := rfl

lemma bb2Write (a : Bool) (T : Tape Bool) :
    T.write a = ⟨a, T.left, T.right⟩ := rfl

lemma bb2Family0 (b c d : Fin 13) : ¬ (bb2Machine 5 b c d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 5 b c d) (fun x => x = C)
    1 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family1 (b c d : Fin 13) : ¬ (bb2Machine 6 b c d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 6 b c d) (fun x => x = C)
    1 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family2 (b c d : Fin 13) : ¬ (bb2Machine 7 b c d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 7 b c d) (fun x => ∃ R, x = C R)
    1 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family3 (b c d : Fin 13) : ¬ (bb2Machine 8 b c d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 8 b c d) (fun x => ∃ R, x = C R)
    1 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family4 (b d : Fin 13) : ¬ (bb2Machine 9 b 5 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 5 d) (fun x => x = C)
    2 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family5 (b d : Fin 13) : ¬ (bb2Machine 9 b 6 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 6 d) (fun x => x = C)
    2 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family6 (b d : Fin 13) : ¬ (bb2Machine 9 b 7 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 7 d) (fun x => ∃ R, x = C R)
    2 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons false).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family7 (b : Fin 13) : ¬ (bb2Machine 9 b 8 5).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 5) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family8 (b : Fin 13) : ¬ (bb2Machine 9 b 8 6).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 6) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family9 (b : Fin 13) : ¬ (bb2Machine 9 b 8 7).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 7) (fun x => ∃ R, x = C R)
    4 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons false).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family10 (b : Fin 13) : ¬ (bb2Machine 9 b 8 8).IsHalting := by
  let C := (⟨some false, ⟨false, ((default : ListBlank Bool)).cons true, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 8) (fun x => x = C)
    2 2 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family11 (b : Fin 13) : ¬ (bb2Machine 9 b 8 9).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 9) (fun x => x = C)
    3 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family12 (b : Fin 13) : ¬ (bb2Machine 9 b 8 10).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 10) (fun x => x = C)
    3 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family13 (b : Fin 13) : ¬ (bb2Machine 9 b 8 12).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (R).cons true, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 8 12) (fun x => ∃ R, x = C R)
    3 2 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family14 (b d : Fin 13) : ¬ (bb2Machine 9 b 9 d).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 9 d) (fun x => x = C)
    1 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family15 (b d : Fin 13) : ¬ (bb2Machine 9 b 10 d).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 10 d) (fun x => x = C)
    1 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family16 (b d : Fin 13) : ¬ (bb2Machine 9 b 11 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 11 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family17 (b d : Fin 13) : ¬ (bb2Machine 9 b 12 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 9 b 12 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family18 (b d : Fin 13) : ¬ (bb2Machine 10 b 5 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 5 d) (fun x => x = C)
    2 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family19 (b d : Fin 13) : ¬ (bb2Machine 10 b 6 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 6 d) (fun x => x = C)
    2 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family20 (b : Fin 13) : ¬ (bb2Machine 10 b 7 5).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 5) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family21 (b : Fin 13) : ¬ (bb2Machine 10 b 7 6).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 6) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family22 (b : Fin 13) : ¬ (bb2Machine 10 b 7 7).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), ((default : ListBlank Bool)).cons true⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 7) (fun x => x = C)
    2 2 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family23 (b : Fin 13) : ¬ (bb2Machine 10 b 7 8).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 8) (fun x => ∃ R, x = C R)
    4 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons false).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family24 (b : Fin 13) : ¬ (bb2Machine 10 b 7 9).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 9) (fun x => x = C)
    3 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family25 (b : Fin 13) : ¬ (bb2Machine 10 b 7 10).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 10) (fun x => x = C)
    3 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family26 (b : Fin 13) : ¬ (bb2Machine 10 b 7 11).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), (R).cons true⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 7 11) (fun x => ∃ R, x = C R)
    3 2 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family27 (b d : Fin 13) : ¬ (bb2Machine 10 b 8 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 8 d) (fun x => ∃ R, x = C R)
    2 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons false).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family28 (b d : Fin 13) : ¬ (bb2Machine 10 b 9 d).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 9 d) (fun x => x = C)
    1 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family29 (b d : Fin 13) : ¬ (bb2Machine 10 b 10 d).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 10 d) (fun x => x = C)
    1 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family30 (b d : Fin 13) : ¬ (bb2Machine 10 b 11 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 11 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family31 (b d : Fin 13) : ¬ (bb2Machine 10 b 12 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 10 b 12 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family32 (b d : Fin 13) : ¬ (bb2Machine 11 b 5 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 5 d) (fun x => ∃ R, x = C R)
    2 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons true).cons false), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family33 (b d : Fin 13) : ¬ (bb2Machine 11 b 7 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 7 d) (fun x => ∃ R, x = C R)
    2 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons true).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family34 (b d : Fin 13) : ¬ (bb2Machine 11 b 9 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 9 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C (((default : ListBlank Bool)).cons true)) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons false), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family35 (b : Fin 13) : ¬ (bb2Machine 11 b 10 5).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 10 5) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family36 (b : Fin 13) : ¬ (bb2Machine 11 b 10 6).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 10 6) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family37 (b : Fin 13) : ¬ (bb2Machine 11 b 10 7).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 10 7) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family38 (b d : Fin 13) : ¬ (bb2Machine 11 b 11 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 11 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C (((default : ListBlank Bool)).cons true)) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family39 (b : Fin 13) : ¬ (bb2Machine 11 b 12 6).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (R).cons false, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 b 12 6) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family40 (d : Fin 13) : ¬ (bb2Machine 11 5 6 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 5 6 d) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family41 (d : Fin 13) : ¬ (bb2Machine 11 5 8 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 5 8 d) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family42 (d : Fin 13) : ¬ (bb2Machine 11 6 6 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 6 6 d) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family43 (d : Fin 13) : ¬ (bb2Machine 11 6 8 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (R).cons false, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 6 8 d) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family44 (d : Fin 13) : ¬ (bb2Machine 11 7 6 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 7 6 d) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family45 (d : Fin 13) : ¬ (bb2Machine 11 7 8 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), R⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 7 8 d) (fun x => ∃ R, x = C R)
    4 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons true).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family46 (d : Fin 13) : ¬ (bb2Machine 11 9 6 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 9 6 d) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family47 (d : Fin 13) : ¬ (bb2Machine 11 10 6 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 10 6 d) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family48 (d : Fin 13) : ¬ (bb2Machine 11 11 6 d).IsHalting := by
  let C := (⟨some true, ⟨false, (default : ListBlank Bool), ((default : ListBlank Bool)).cons true⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 11 6 d) (fun x => x = C)
    2 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family49 (d : Fin 13) : ¬ (bb2Machine 11 12 6 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (R).cons false, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 11 12 6 d) (fun x => ∃ R, x = C R)
    4 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons false).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family50 (b d : Fin 13) : ¬ (bb2Machine 12 b 6 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 6 d) (fun x => ∃ R, x = C R)
    2 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons true).cons false), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family51 (b d : Fin 13) : ¬ (bb2Machine 12 b 8 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 8 d) (fun x => ∃ R, x = C R)
    2 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons true).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family52 (b : Fin 13) : ¬ (bb2Machine 12 b 9 5).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 9 5) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family53 (b : Fin 13) : ¬ (bb2Machine 12 b 9 6).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 9 6) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family54 (b : Fin 13) : ¬ (bb2Machine 12 b 9 8).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 9 8) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family55 (b d : Fin 13) : ¬ (bb2Machine 12 b 10 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 10 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C (((default : ListBlank Bool)).cons true)) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons false), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family56 (b : Fin 13) : ¬ (bb2Machine 12 b 11 5).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), (R).cons false⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 11 5) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family57 (b d : Fin 13) : ¬ (bb2Machine 12 b 12 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some true, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 b 12 d) (fun x => ∃ R, x = C R)
    1 1 (by decide) (C (((default : ListBlank Bool)).cons true)) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family58 (d : Fin 13) : ¬ (bb2Machine 12 5 5 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 5 5 d) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family59 (d : Fin 13) : ¬ (bb2Machine 12 5 7 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), (R).cons false⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 5 7 d) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family60 (d : Fin 13) : ¬ (bb2Machine 12 6 5 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 6 5 d) (fun x => x = C)
    3 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family61 (d : Fin 13) : ¬ (bb2Machine 12 6 7 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 6 7 d) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family62 (d : Fin 13) : ¬ (bb2Machine 12 8 5 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 8 5 d) (fun x => ∃ R, x = C R)
    3 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C ((R).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family63 (d : Fin 13) : ¬ (bb2Machine 12 8 7 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, R, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 8 7 d) (fun x => ∃ R, x = C R)
    4 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons true).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family64 (d : Fin 13) : ¬ (bb2Machine 12 9 5 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 9 5 d) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family65 (d : Fin 13) : ¬ (bb2Machine 12 10 5 d).IsHalting := by
  let C := (⟨some false, ⟨false, (default : ListBlank Bool), (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 10 5 d) (fun x => x = C)
    4 0 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family66 (d : Fin 13) : ¬ (bb2Machine 12 11 5 d).IsHalting := by
  let C := fun R : ListBlank Bool => (⟨some false, ⟨false, (default : ListBlank Bool), (R).cons false⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 11 5 d) (fun x => ∃ R, x = C R)
    4 0 (by decide) (C ((default : ListBlank Bool))) ⟨_, rfl⟩ ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x ⟨R, rfl⟩
    refine ⟨C (((R).cons false).cons true), ⟨_, rfl⟩, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2Family67 (d : Fin 13) : ¬ (bb2Machine 12 12 5 d).IsHalting := by
  let C := (⟨some true, ⟨false, ((default : ListBlank Bool)).cons true, (default : ListBlank Bool)⟩⟩ : Cfg Bool Bool)
  refine bbNonhaltOfClosedStepsFrom (bb2Machine 12 12 5 d) (fun x => x = C)
    2 1 (by decide) C rfl ?_ ?_
  · norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]
  · rintro x rfl
    refine ⟨C, rfl, ?_⟩
    norm_num [C, bb2Init, Machine.multiStep_succ, Machine.multiStep_zero, bb2StepSome, bb2StepNone, bb2Machine, bb2Transition, bb2MoveLeft, bb2MoveRight, bb2Write, bb2HeadBlank, bb2TailBlank, bb2ConsBlank]

lemma bb2LiveOfFive (i : Fin 13) (hi : 5 ≤ i.val) :
    ∃ q s, bb2Transition i = some (some q, s) := by
  fin_cases i <;> simp [bb2Transition] at hi ⊢

lemma bb2TrueOfNine (i : Fin 13) (hi : 9 ≤ i.val) :
    ∃ s, bb2Transition i = some (some true, s) := by
  fin_cases i <;> simp [bb2Transition] at hi ⊢

lemma bb2Total (a b c d : Fin 13) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val)
    (hc : 5 ≤ c.val) (hd : 5 ≤ d.val) : ¬ (bb2Machine a b c d).IsHalting := by
  apply Machine.not_isHalting_of_forall_isSome
  intro q s
  cases q <;> cases s
  · exact bb2LiveOfFive a ha
  · exact bb2LiveOfFive b hb
  · exact bb2LiveOfFive c hc
  · exact bb2LiveOfFive d hd

lemma bb2TrueSink (a b c d : Fin 13) (ha : 9 ≤ a.val)
    (hc : 9 ≤ c.val) (hd : 9 ≤ d.val) : ¬ (bb2Machine a b c d).IsHalting := by
  obtain ⟨s, hs⟩ := bb2TrueOfNine a ha
  let C : Cfg Bool Bool := ⟨some true, ((default : Tape Bool).write s.symbol).move s.dir⟩
  refine bbNonhaltOfClosedStepsFrom (bb2Machine a b c d)
    (fun x => ∃ T, x = ⟨some true, T⟩) 1 1 (by decide) C ⟨_, rfl⟩ ?_ ?_
  · change (bb2Transition a).map _ = some C
    rw [hs]
    rfl
  · rintro x ⟨T, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, bb2Machine a b c d true T.head = some (some true, u) := by
      cases T.head
      · exact bb2TrueOfNine c hc
      · exact bb2TrueOfNine d hd
    refine ⟨⟨some true, (T.write u.symbol).move u.dir⟩, ⟨_, rfl⟩, ?_⟩
    change ((bb2Machine a b c d) true T.head).map _ = _
    rw [hu]
    rfl

lemma bb2HaltsOrLoops (a b c d : Fin 13) :
    (bb2Machine a b c d).HaltsAfter (Machine.init []) 6 ∨
      ¬ (bb2Machine a b c d).IsHalting := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (bb2Family0 b c d)
  · exact Or.inr (bb2Family1 b c d)
  · exact Or.inr (bb2Family2 b c d)
  · exact Or.inr (bb2Family3 b c d)
  · fin_cases c
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (bb2Family4 b d)
    · exact Or.inr (bb2Family5 b d)
    · exact Or.inr (bb2Family6 b d)
    · fin_cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family7 b)
      · exact Or.inr (bb2Family8 b)
      · exact Or.inr (bb2Family9 b)
      · exact Or.inr (bb2Family10 b)
      · exact Or.inr (bb2Family11 b)
      · exact Or.inr (bb2Family12 b)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 9 5 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 6 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 7 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 8 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 9 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 10 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 11 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 9 12 8 11 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2Family13 b)
    · exact Or.inr (bb2Family14 b d)
    · exact Or.inr (bb2Family15 b d)
    · exact Or.inr (bb2Family16 b d)
    · exact Or.inr (bb2Family17 b d)
  · fin_cases c
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (bb2Family18 b d)
    · exact Or.inr (bb2Family19 b d)
    · fin_cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family20 b)
      · exact Or.inr (bb2Family21 b)
      · exact Or.inr (bb2Family22 b)
      · exact Or.inr (bb2Family23 b)
      · exact Or.inr (bb2Family24 b)
      · exact Or.inr (bb2Family25 b)
      · exact Or.inr (bb2Family26 b)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 10 5 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 6 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 7 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 8 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 9 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 10 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 11 7 12 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 10 12 7 12 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (bb2Family27 b d)
    · exact Or.inr (bb2Family28 b d)
    · exact Or.inr (bb2Family29 b d)
    · exact Or.inr (bb2Family30 b d)
    · exact Or.inr (bb2Family31 b d)
  · fin_cases c
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (bb2Family32 b d)
    · fin_cases b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family40 d)
      · exact Or.inr (bb2Family42 d)
      · exact Or.inr (bb2Family44 d)
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 8 6 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 6 12 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2Family46 d)
      · exact Or.inr (bb2Family47 d)
      · exact Or.inr (bb2Family48 d)
      · exact Or.inr (bb2Family49 d)
    · exact Or.inr (bb2Family33 b d)
    · fin_cases b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family41 d)
      · exact Or.inr (bb2Family43 d)
      · exact Or.inr (bb2Family45 d)
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 8 8 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 8 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 9 8 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 8 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 10 8 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 8 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 11 8 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 8 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 12 8 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 8 12 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (bb2Family34 b d)
    · fin_cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family35 b)
      · exact Or.inr (bb2Family36 b)
      · exact Or.inr (bb2Family37 b)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 5 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 6 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 7 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 10 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 10 8 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 10 9 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 10 10 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 10 11 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 10 12 (by decide) (by decide) (by decide))
    · exact Or.inr (bb2Family38 b d)
    · fin_cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 5 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 6 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 7 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 12 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 12 5 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2Family39 b)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 5 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 6 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 7 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 12 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 12 7 (by decide) (by decide) (by decide) (by decide))
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 11 5 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 6 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 7 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 8 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 9 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 10 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 11 12 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 11 12 12 8 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 12 9 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 12 10 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 12 11 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 11 b 12 12 (by decide) (by decide) (by decide))
  · fin_cases c
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · fin_cases b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family58 d)
      · exact Or.inr (bb2Family60 d)
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 7 5 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 5 12 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2Family62 d)
      · exact Or.inr (bb2Family64 d)
      · exact Or.inr (bb2Family65 d)
      · exact Or.inr (bb2Family66 d)
      · exact Or.inr (bb2Family67 d)
    · exact Or.inr (bb2Family50 b d)
    · fin_cases b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family59 d)
      · exact Or.inr (bb2Family61 d)
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 7 7 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 7 12 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2Family63 d)
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 9 7 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 7 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 10 7 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 7 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 11 7 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 7 12 (by decide) (by decide) (by decide) (by decide))
      · fin_cases d
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 12 7 5 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 9 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 10 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 11 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 7 12 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (bb2Family51 b d)
    · fin_cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family52 b)
      · exact Or.inr (bb2Family53 b)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 5 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 6 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 8 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 9 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 9 7 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2Family54 b)
      · exact Or.inr (bb2TrueSink 12 b 9 9 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 9 10 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 9 11 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 9 12 (by decide) (by decide) (by decide))
    · exact Or.inr (bb2Family55 b d)
    · fin_cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (bb2Family56 b)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 5 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 6 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 8 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 11 6 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 11 6 (by decide) (by decide) (by decide) (by decide))
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 5 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 6 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 8 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 11 7 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 11 7 (by decide) (by decide) (by decide) (by decide))
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (bb2Total 12 5 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 6 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 7 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 8 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 9 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 10 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 11 11 8 (by decide) (by decide) (by decide) (by decide))
        · exact Or.inr (bb2Total 12 12 11 8 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 11 9 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 11 10 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 11 11 (by decide) (by decide) (by decide))
      · exact Or.inr (bb2TrueSink 12 b 11 12 (by decide) (by decide) (by decide))
    · exact Or.inr (bb2Family57 b d)

lemma bb2CodeUpper (a b c d : Fin 13) (hM : (bb2Machine a b c d).IsHalting) :
    (bb2Machine a b c d).haltingNumber ≤ (6 : ENat) := by
  rcases bb2HaltsOrLoops a b c d with h | h
  · exact sInf_le ⟨6, h, rfl⟩
  · exact False.elim (h hM)

lemma bb2BoolUpper (M : Machine Bool Bool) (hM : M.IsHalting) :
    M.haltingNumber ≤ (6 : ENat) := by
  obtain ⟨a, b, c, d, rfl⟩ := bb2MachineSurjective M
  exact bb2CodeUpper a b c d hM

lemma bb2Upper : BB 2 ≤ 6 := by
  apply csSup_le
  · exact ⟨6, ⟨Bool, Bool, inferInstance, rfl, inferInstance,
      inferInstance, rfl, inferInstance, bb2Machine 12 11 7 4, bb2ChampionHalting⟩,
      bb2ChampionSix⟩
  · rintro N ⟨C, hC⟩
    obtain ⟨e, he⟩ := bbExists_pointed_equiv (α := C.Γ) (β := Bool)
      (C.Γ_card.trans (by decide))
    obtain ⟨f, hf⟩ := bbExists_pointed_equiv (α := C.Λ) (β := Bool)
      (C.Λ_card.trans (by decide))
    have := C.M_isHalting
    have hu := bb2BoolUpper (bbTransportMachine e f C.M)
      (bbTransport_isHalting e he f hf C.M)
    rw [bbTransport_haltingNumber e he f hf, hC] at hu
    exact_mod_cast hu

theorem BB_2 : BB 2 = 6 := by
  exact le_antisymm bb2Upper bb2Lower

end OpenProofs.BusyBeaver
