import OpenProofs.Lib.BBThreeCore
import OpenProofs.Lib.BBThreeCertificates.Bundle00
import OpenProofs.Lib.BBThreeCertificates.Bundle01
import OpenProofs.Lib.BBThreeCertificates.Bundle02
import OpenProofs.Lib.BBThreeCertificates.Bundle03

/-! Exact three-state Busy Beaver shift bound, with checked search coverage. -/

/- Complete three-state search coverage. -/

section

/- A finite cache whose entries carry verified nonhalting proofs. -/

namespace OpenProofs.Lib.BBThree
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbAllCache (key : Nat) : BBCache :=
  if key ≤ 1884453 then bbCachePart0 else
  if key ≤ 2236348 then bbCachePart1 else
  if key ≤ 2280538 then bbCachePart2 else
  if key ≤ 2614411 then bbCachePart3 else
  if key ≤ 2622403 then bbCachePart4 else
  if key ≤ 2627021 then bbCachePart5 else
  if key ≤ 2792898 then bbCachePart6 else
  if key ≤ 2908988 then bbCachePart7 else
  if key ≤ 2983350 then bbCachePart8 else
  if key ≤ 2992340 then bbCachePart9 else
  if key ≤ 2996786 then bbCachePart10 else
  if key ≤ 3149926 then bbCachePart11 else
  if key ≤ 3272113 then bbCachePart12 else
  if key ≤ 3350515 then bbCachePart13 else
  if key ≤ 3370132 then bbCachePart14 else
  if key ≤ 3724534 then bbCachePart15 else
  if key ≤ 3803100 then bbCachePart16 else
  if key ≤ 4092588 then bbCachePart17 else
  if key ≤ 4103145 then bbCachePart18 else
  if key ≤ 4111931 then bbCachePart19 else
  if key ≤ 4256255 then bbCachePart20 else
  if key ≤ 4332537 then bbCachePart21 else
  if key ≤ 4462365 then bbCachePart22 else
  if key ≤ 4472865 then bbCachePart23 else
  if key ≤ 4481820 then bbCachePart24 else
  if key ≤ 4620436 then bbCachePart25 else
  if key ≤ 4696185 then bbCachePart26 else
  bbCachePart27

noncomputable def bbVerifiedLeaf (table : BBTable) : Bool :=
  bbClosed table [0] || bbClosed table [0,1] || bbClosed table [0,2] ||
  bbClosed table [0,1,2] || bbCached (bbAllCache (bbKey table)) table

lemma bbVerifiedLeafSound : bbLeafSound bbVerifiedLeaf := by
  intro table h
  simp only [bbVerifiedLeaf, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact bbClosedSound h
  · exact bbClosedSound h
  · exact bbClosedSound h
  · exact bbClosedSound h
  · exact bbCachedSound _ table h

noncomputable def bbA0 : PAction (Fin 3) Bool := ⟨false, .left, 0⟩

noncomputable def bbA1 : PAction (Fin 3) Bool := ⟨false, .right, 0⟩

noncomputable def bbA2 : PAction (Fin 3) Bool := ⟨true, .left, 0⟩

noncomputable def bbA3 : PAction (Fin 3) Bool := ⟨true, .right, 0⟩

noncomputable def bbA4 : PAction (Fin 3) Bool := ⟨false, .left, 1⟩

noncomputable def bbA5 : PAction (Fin 3) Bool := ⟨false, .right, 1⟩

noncomputable def bbA6 : PAction (Fin 3) Bool := ⟨true, .left, 1⟩

noncomputable def bbA7 : PAction (Fin 3) Bool := ⟨true, .right, 1⟩

noncomputable def bbA8 : PAction (Fin 3) Bool := ⟨false, .left, 2⟩

noncomputable def bbA9 : PAction (Fin 3) Bool := ⟨false, .right, 2⟩

noncomputable def bbA10 : PAction (Fin 3) Bool := ⟨true, .left, 2⟩

noncomputable def bbA11 : PAction (Fin 3) Bool := ⟨true, .right, 2⟩

lemma bbActionListNamed : bbActionList =
    [bbA0,bbA1,bbA2,bbA3,bbA4,bbA5,bbA6,bbA7,bbA8,bbA9,bbA10,bbA11] := rfl

noncomputable def bbVerifiedFirst (action : PAction (Fin 3) Bool) : Bool :=
  bbFiniteSearch bbVerifiedLeaf 20 (bbSet bbEmpty 0 false action)
    (bbFiniteStep ⟨0,false,[],[]⟩ action)

noncomputable def bbVerifiedSecond (a b : PAction (Fin 3) Bool) : Bool :=
  bbFiniteSearch bbVerifiedLeaf 19 (bbSet (bbSet bbEmpty 0 false a) a.next false b)
    (bbFiniteStep (bbFiniteStep ⟨0,false,[],[]⟩ a) b)

end OpenProofs.Lib.BBThree

end

section

/- Verified search checkpoints grouped for kernel replay. -/

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

lemma bbFirstChecked0 : bbVerifiedFirst bbA0 = true := by decide +kernel

lemma bbFirstChecked1 : bbVerifiedFirst bbA1 = true := by decide +kernel

lemma bbFirstChecked2 : bbVerifiedFirst bbA2 = true := by decide +kernel

lemma bbFirstChecked3 : bbVerifiedFirst bbA3 = true := by decide +kernel

end OpenProofs.Lib.BBThree

end

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable5 : BBTable := (bbSet bbEmpty 0 false bbA4)

noncomputable def bbShardCfg5 : BBFiniteCfg := ⟨1,false,[],[false]⟩

noncomputable def bbShardTable9 : BBTable := (bbSet bbShardTable5 bbShardCfg5.state bbShardCfg5.center bbA3)

noncomputable def bbShardCfg9 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable16 : BBTable := (bbSet bbShardTable9 bbShardCfg9.state bbShardCfg9.center bbA6)

noncomputable def bbShardCfg16 : BBFiniteCfg := ⟨0,true,[true],[false]⟩

noncomputable def bbShardTable524 : BBTable := (bbSet bbShardTable9 bbShardCfg9.state bbShardCfg9.center bbA10)

noncomputable def bbShardCfg524 : BBFiniteCfg := ⟨2,false,[],[true,false]⟩

noncomputable def bbShardTable885 : BBTable := (bbSet bbShardTable9 bbShardCfg9.state bbShardCfg9.center bbA11)

noncomputable def bbShardCfg885 : BBFiniteCfg := ⟨2,false,[true],[]⟩

noncomputable def bbShardTable1118 : BBTable := (bbSet bbShardTable5 bbShardCfg5.state bbShardCfg5.center bbA8)

noncomputable def bbShardCfg1118 : BBFiniteCfg := ⟨2,false,[],[false,false]⟩

noncomputable def bbShardTable1122 : BBTable := (bbSet bbShardTable1118 bbShardCfg1118.state bbShardCfg1118.center bbA3)

noncomputable def bbShardCfg1122 : BBFiniteCfg := ⟨1,true,[],[false,false]⟩

noncomputable def bbShardTable1335 : BBTable := (bbSet bbShardTable5 bbShardCfg5.state bbShardCfg5.center bbA9)

noncomputable def bbShardCfg1335 : BBFiniteCfg := ⟨2,false,[false],[]⟩

noncomputable def bbShardTable1339 : BBTable := (bbSet bbShardTable1335 bbShardCfg1335.state bbShardCfg1335.center bbA3)

noncomputable def bbShardCfg1339 : BBFiniteCfg := ⟨1,true,[false],[false]⟩

noncomputable def bbShardTable1600 : BBTable := (bbSet bbShardTable5 bbShardCfg5.state bbShardCfg5.center bbA10)

noncomputable def bbShardCfg1600 : BBFiniteCfg := ⟨2,false,[],[true,false]⟩

noncomputable def bbShardTable1602 : BBTable := (bbSet bbShardTable1600 bbShardCfg1600.state bbShardCfg1600.center bbA1)

noncomputable def bbShardCfg1602 : BBFiniteCfg := ⟨0,true,[false],[false]⟩

noncomputable def bbShardTable1760 : BBTable := (bbSet bbShardTable1600 bbShardCfg1600.state bbShardCfg1600.center bbA3)

noncomputable def bbShardCfg1760 : BBFiniteCfg := ⟨0,true,[true],[false]⟩

noncomputable def bbShardTable2436 : BBTable := (bbSet bbShardTable1600 bbShardCfg1600.state bbShardCfg1600.center bbA7)

noncomputable def bbShardCfg2436 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable2920 : BBTable := (bbSet bbShardTable1600 bbShardCfg1600.state bbShardCfg1600.center bbA11)

noncomputable def bbShardCfg2920 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable3197 : BBTable := (bbSet bbShardTable5 bbShardCfg5.state bbShardCfg5.center bbA11)

noncomputable def bbShardCfg3197 : BBFiniteCfg := ⟨2,false,[true],[]⟩

noncomputable def bbShardTable3198 : BBTable := (bbSet bbShardTable3197 bbShardCfg3197.state bbShardCfg3197.center bbA0)

noncomputable def bbShardCfg3198 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable3332 : BBTable := (bbSet bbShardTable3197 bbShardCfg3197.state bbShardCfg3197.center bbA2)

noncomputable def bbShardCfg3332 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable3693 : BBTable := (bbSet bbShardTable3197 bbShardCfg3197.state bbShardCfg3197.center bbA3)

noncomputable def bbShardCfg3693 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable4116 : BBTable := (bbSet bbShardTable3197 bbShardCfg3197.state bbShardCfg3197.center bbA6)

noncomputable def bbShardCfg4116 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable4516 : BBTable := (bbSet bbShardTable3197 bbShardCfg3197.state bbShardCfg3197.center bbA10)

noncomputable def bbShardCfg4516 : BBFiniteCfg := ⟨2,true,[],[true]⟩

lemma bbShardChecked16 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable16 bbShardCfg16 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable16 bbShardCfg16 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked524 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable524 bbShardCfg524 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable524 bbShardCfg524 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked885 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable885 bbShardCfg885 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable885 bbShardCfg885 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked9 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable9 bbShardCfg9 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable9 bbShardCfg9 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    exact bbShardChecked16
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked524
  · exact bbShardChecked885


lemma bbShardChecked1122 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable1122 bbShardCfg1122 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable1122 bbShardCfg1122 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked1118 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable1118 bbShardCfg1118 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable1118 bbShardCfg1118 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA4 (by rfl)).trans ?_
    exact bbShardChecked1122
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked1339 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable1339 bbShardCfg1339 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable1339 bbShardCfg1339 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked1335 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable1335 bbShardCfg1335 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable1335 bbShardCfg1335 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA4 (by rfl)).trans ?_
    exact bbShardChecked1339
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked1602 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable1602 bbShardCfg1602 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable1602 bbShardCfg1602 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked1760 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable1760 bbShardCfg1760 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable1760 bbShardCfg1760 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked2436 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable2436 bbShardCfg2436 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable2436 bbShardCfg2436 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked2920 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable2920 bbShardCfg2920 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable2920 bbShardCfg2920 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked1600 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable1600 bbShardCfg1600 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable1600 bbShardCfg1600 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked1602
  · decide +kernel
  · exact bbShardChecked1760
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked2436
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked2920


lemma bbShardChecked3198 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable3198 bbShardCfg3198 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable3198 bbShardCfg3198 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked3332 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable3332 bbShardCfg3332 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable3332 bbShardCfg3332 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked3693 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable3693 bbShardCfg3693 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable3693 bbShardCfg3693 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked4116 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable4116 bbShardCfg4116 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable4116 bbShardCfg4116 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked4516 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable4516 bbShardCfg4516 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable4516 bbShardCfg4516 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked3197 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable3197 bbShardCfg3197 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable3197 bbShardCfg3197 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked3198
  · decide +kernel
  · exact bbShardChecked3332
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA4 (by rfl)).trans ?_
    exact bbShardChecked3693
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked4116
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked4516
  · decide +kernel


lemma bbShardChecked5 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable5 bbShardCfg5 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable5 bbShardCfg5 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA4 (by rfl)).trans ?_
    exact bbShardChecked9
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked1118
  · exact bbShardChecked1335
  · exact bbShardChecked1600
  · exact bbShardChecked3197

lemma bbFirstChecked4 : bbVerifiedFirst bbA4 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked5

end OpenProofs.Lib.BBThree

end

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable4710 : BBTable := (bbSet bbEmpty 0 false bbA5)

noncomputable def bbShardCfg4710 : BBFiniteCfg := ⟨1,false,[false],[]⟩

noncomputable def bbShardTable4713 : BBTable := (bbSet bbShardTable4710 bbShardCfg4710.state bbShardCfg4710.center bbA2)

noncomputable def bbShardCfg4713 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable4721 : BBTable := (bbSet bbShardTable4713 bbShardCfg4713.state bbShardCfg4713.center bbA7)

noncomputable def bbShardCfg4721 : BBFiniteCfg := ⟨0,true,[false],[true]⟩

noncomputable def bbShardTable5228 : BBTable := (bbSet bbShardTable4713 bbShardCfg4713.state bbShardCfg4713.center bbA10)

noncomputable def bbShardCfg5228 : BBFiniteCfg := ⟨2,false,[],[true]⟩

noncomputable def bbShardTable5457 : BBTable := (bbSet bbShardTable4713 bbShardCfg4713.state bbShardCfg4713.center bbA11)

noncomputable def bbShardCfg5457 : BBFiniteCfg := ⟨2,false,[true,false],[]⟩

noncomputable def bbShardTable5823 : BBTable := (bbSet bbShardTable4710 bbShardCfg4710.state bbShardCfg4710.center bbA8)

noncomputable def bbShardCfg5823 : BBFiniteCfg := ⟨2,false,[],[false]⟩

noncomputable def bbShardTable5826 : BBTable := (bbSet bbShardTable5823 bbShardCfg5823.state bbShardCfg5823.center bbA2)

noncomputable def bbShardCfg5826 : BBFiniteCfg := ⟨1,true,[false],[false]⟩

noncomputable def bbShardTable6088 : BBTable := (bbSet bbShardTable4710 bbShardCfg4710.state bbShardCfg4710.center bbA9)

noncomputable def bbShardCfg6088 : BBFiniteCfg := ⟨2,false,[false,false],[]⟩

noncomputable def bbShardTable6091 : BBTable := (bbSet bbShardTable6088 bbShardCfg6088.state bbShardCfg6088.center bbA2)

noncomputable def bbShardCfg6091 : BBFiniteCfg := ⟨1,true,[false,false],[]⟩

noncomputable def bbShardTable6305 : BBTable := (bbSet bbShardTable4710 bbShardCfg4710.state bbShardCfg4710.center bbA10)

noncomputable def bbShardCfg6305 : BBFiniteCfg := ⟨2,false,[],[true]⟩

noncomputable def bbShardTable6307 : BBTable := (bbSet bbShardTable6305 bbShardCfg6305.state bbShardCfg6305.center bbA1)

noncomputable def bbShardCfg6307 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable6440 : BBTable := (bbSet bbShardTable6305 bbShardCfg6305.state bbShardCfg6305.center bbA2)

noncomputable def bbShardCfg6440 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable6789 : BBTable := (bbSet bbShardTable6305 bbShardCfg6305.state bbShardCfg6305.center bbA3)

noncomputable def bbShardCfg6789 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable7225 : BBTable := (bbSet bbShardTable6305 bbShardCfg6305.state bbShardCfg6305.center bbA7)

noncomputable def bbShardCfg7225 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable7625 : BBTable := (bbSet bbShardTable6305 bbShardCfg6305.state bbShardCfg6305.center bbA11)

noncomputable def bbShardCfg7625 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable7818 : BBTable := (bbSet bbShardTable4710 bbShardCfg4710.state bbShardCfg4710.center bbA11)

noncomputable def bbShardCfg7818 : BBFiniteCfg := ⟨2,false,[true,false],[]⟩

noncomputable def bbShardTable7819 : BBTable := (bbSet bbShardTable7818 bbShardCfg7818.state bbShardCfg7818.center bbA0)

noncomputable def bbShardCfg7819 : BBFiniteCfg := ⟨0,true,[false],[false]⟩

noncomputable def bbShardTable7977 : BBTable := (bbSet bbShardTable7818 bbShardCfg7818.state bbShardCfg7818.center bbA2)

noncomputable def bbShardCfg7977 : BBFiniteCfg := ⟨0,true,[false],[true]⟩

noncomputable def bbShardTable8653 : BBTable := (bbSet bbShardTable7818 bbShardCfg7818.state bbShardCfg7818.center bbA6)

noncomputable def bbShardCfg8653 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable9137 : BBTable := (bbSet bbShardTable7818 bbShardCfg7818.state bbShardCfg7818.center bbA10)

noncomputable def bbShardCfg9137 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

lemma bbShardChecked4721 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable4721 bbShardCfg4721 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable4721 bbShardCfg4721 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked5228 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable5228 bbShardCfg5228 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable5228 bbShardCfg5228 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked5457 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable5457 bbShardCfg5457 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable5457 bbShardCfg5457 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked4713 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable4713 bbShardCfg4713 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable4713 bbShardCfg4713 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    exact bbShardChecked4721
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked5228
  · exact bbShardChecked5457


lemma bbShardChecked5826 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable5826 bbShardCfg5826 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable5826 bbShardCfg5826 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked5823 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable5823 bbShardCfg5823 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable5823 bbShardCfg5823 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA5 (by rfl)).trans ?_
    exact bbShardChecked5826
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked6091 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable6091 bbShardCfg6091 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable6091 bbShardCfg6091 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked6088 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable6088 bbShardCfg6088 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable6088 bbShardCfg6088 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA5 (by rfl)).trans ?_
    exact bbShardChecked6091
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked6307 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable6307 bbShardCfg6307 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable6307 bbShardCfg6307 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked6440 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable6440 bbShardCfg6440 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable6440 bbShardCfg6440 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked6789 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable6789 bbShardCfg6789 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable6789 bbShardCfg6789 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked7225 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable7225 bbShardCfg7225 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable7225 bbShardCfg7225 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked7625 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable7625 bbShardCfg7625 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable7625 bbShardCfg7625 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked6305 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable6305 bbShardCfg6305 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable6305 bbShardCfg6305 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked6307
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA5 (by rfl)).trans ?_
    exact bbShardChecked6440
  · exact bbShardChecked6789
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked7225
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked7625


lemma bbShardChecked7819 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable7819 bbShardCfg7819 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable7819 bbShardCfg7819 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked7977 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable7977 bbShardCfg7977 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable7977 bbShardCfg7977 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked8653 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable8653 bbShardCfg8653 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable8653 bbShardCfg8653 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked9137 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable9137 bbShardCfg9137 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable9137 bbShardCfg9137 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked7818 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable7818 bbShardCfg7818 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable7818 bbShardCfg7818 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked7819
  · decide +kernel
  · exact bbShardChecked7977
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked8653
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked9137
  · decide +kernel


lemma bbShardChecked4710 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable4710 bbShardCfg4710 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable4710 bbShardCfg4710 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA5 (by rfl)).trans ?_
    exact bbShardChecked4713
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked5823
  · exact bbShardChecked6088
  · exact bbShardChecked6305
  · exact bbShardChecked7818

lemma bbFirstChecked5 : bbVerifiedFirst bbA5 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked4710

end OpenProofs.Lib.BBThree

end

end

section

/- Verified search checkpoints grouped for kernel replay. -/

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable9415 : BBTable := (bbSet bbEmpty 0 false bbA6)

noncomputable def bbShardCfg9415 : BBFiniteCfg := ⟨1,false,[],[true]⟩

noncomputable def bbShardTable9417 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA1)

noncomputable def bbShardCfg9417 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable9421 : BBTable := (bbSet bbShardTable9417 bbShardCfg9417.state bbShardCfg9417.center bbA3)

noncomputable def bbShardCfg9421 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable9932 : BBTable := (bbSet bbShardTable9417 bbShardCfg9417.state bbShardCfg9417.center bbA10)

noncomputable def bbShardCfg9932 : BBFiniteCfg := ⟨2,false,[],[true]⟩

noncomputable def bbShardTable10161 : BBTable := (bbSet bbShardTable9417 bbShardCfg9417.state bbShardCfg9417.center bbA11)

noncomputable def bbShardCfg10161 : BBFiniteCfg := ⟨2,false,[true,false],[]⟩

noncomputable def bbShardTable10523 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA3)

noncomputable def bbShardCfg10523 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable10527 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA3)

noncomputable def bbShardCfg10527 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable10840 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA4)

noncomputable def bbShardCfg10840 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable11093 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA5)

noncomputable def bbShardCfg11093 : BBFiniteCfg := ⟨1,true,[false,true],[true]⟩

noncomputable def bbShardTable11406 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA6)

noncomputable def bbShardCfg11406 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable11647 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA7)

noncomputable def bbShardCfg11647 : BBFiniteCfg := ⟨1,true,[true,true],[true]⟩

noncomputable def bbShardTable11996 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA8)

noncomputable def bbShardCfg11996 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable12453 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA9)

noncomputable def bbShardCfg12453 : BBFiniteCfg := ⟨2,false,[false,true],[]⟩

noncomputable def bbShardTable13102 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA10)

noncomputable def bbShardCfg13102 : BBFiniteCfg := ⟨2,true,[],[true]⟩

noncomputable def bbShardTable13571 : BBTable := (bbSet bbShardTable10523 bbShardCfg10523.state bbShardCfg10523.center bbA11)

noncomputable def bbShardCfg13571 : BBFiniteCfg := ⟨2,false,[true,true],[]⟩

noncomputable def bbShardTable14185 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA5)

noncomputable def bbShardCfg14185 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable14189 : BBTable := (bbSet bbShardTable14185 bbShardCfg14185.state bbShardCfg14185.center bbA3)

noncomputable def bbShardCfg14189 : BBFiniteCfg := ⟨0,true,[true,false],[]⟩

noncomputable def bbShardTable14508 : BBTable := (bbSet bbShardTable14185 bbShardCfg14185.state bbShardCfg14185.center bbA10)

noncomputable def bbShardCfg14508 : BBFiniteCfg := ⟨2,false,[],[true]⟩

noncomputable def bbShardTable14725 : BBTable := (bbSet bbShardTable14185 bbShardCfg14185.state bbShardCfg14185.center bbA11)

noncomputable def bbShardCfg14725 : BBFiniteCfg := ⟨2,false,[true,false],[]⟩

noncomputable def bbShardTable15027 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA7)

noncomputable def bbShardCfg15027 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable15028 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA0)

noncomputable def bbShardCfg15028 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable15174 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA2)

noncomputable def bbShardCfg15174 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable15451 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA3)

noncomputable def bbShardCfg15451 : BBFiniteCfg := ⟨0,true,[true,true],[]⟩

noncomputable def bbShardTable15744 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA8)

noncomputable def bbShardCfg15744 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable15889 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA9)

noncomputable def bbShardCfg15889 : BBFiniteCfg := ⟨2,false,[false,true],[]⟩

noncomputable def bbShardTable16070 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA10)

noncomputable def bbShardCfg16070 : BBFiniteCfg := ⟨2,true,[],[true]⟩

noncomputable def bbShardTable16419 : BBTable := (bbSet bbShardTable15027 bbShardCfg15027.state bbShardCfg15027.center bbA11)

noncomputable def bbShardCfg16419 : BBFiniteCfg := ⟨2,false,[true,true],[]⟩

noncomputable def bbShardTable16804 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA8)

noncomputable def bbShardCfg16804 : BBFiniteCfg := ⟨2,false,[],[false,true]⟩

noncomputable def bbShardTable16808 : BBTable := (bbSet bbShardTable16804 bbShardCfg16804.state bbShardCfg16804.center bbA3)

noncomputable def bbShardCfg16808 : BBFiniteCfg := ⟨1,true,[],[true,true]⟩

noncomputable def bbShardTable17232 : BBTable := (bbSet bbShardTable16804 bbShardCfg16804.state bbShardCfg16804.center bbA7)

noncomputable def bbShardCfg17232 : BBFiniteCfg := ⟨2,true,[],[false,true]⟩

noncomputable def bbShardTable17548 : BBTable := (bbSet bbShardTable16804 bbShardCfg16804.state bbShardCfg16804.center bbA11)

noncomputable def bbShardCfg17548 : BBFiniteCfg := ⟨2,true,[true,true],[]⟩

noncomputable def bbShardTable17969 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA9)

noncomputable def bbShardCfg17969 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable17973 : BBTable := (bbSet bbShardTable17969 bbShardCfg17969.state bbShardCfg17969.center bbA3)

noncomputable def bbShardCfg17973 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable18685 : BBTable := (bbSet bbShardTable17969 bbShardCfg17969.state bbShardCfg17969.center bbA7)

noncomputable def bbShardCfg18685 : BBFiniteCfg := ⟨2,false,[false,true,false],[]⟩

noncomputable def bbShardTable19108 : BBTable := (bbSet bbShardTable17969 bbShardCfg17969.state bbShardCfg17969.center bbA10)

noncomputable def bbShardCfg19108 : BBFiniteCfg := ⟨2,false,[],[true]⟩

noncomputable def bbShardTable19313 : BBTable := (bbSet bbShardTable17969 bbShardCfg17969.state bbShardCfg17969.center bbA11)

noncomputable def bbShardCfg19313 : BBFiniteCfg := ⟨2,false,[true,false],[]⟩

noncomputable def bbShardTable19602 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA10)

noncomputable def bbShardCfg19602 : BBFiniteCfg := ⟨2,false,[],[true,true]⟩

noncomputable def bbShardTable19604 : BBTable := (bbSet bbShardTable19602 bbShardCfg19602.state bbShardCfg19602.center bbA1)

noncomputable def bbShardCfg19604 : BBFiniteCfg := ⟨0,true,[false],[true]⟩

noncomputable def bbShardTable19954 : BBTable := (bbSet bbShardTable19602 bbShardCfg19602.state bbShardCfg19602.center bbA3)

noncomputable def bbShardCfg19954 : BBFiniteCfg := ⟨0,true,[true],[true]⟩

noncomputable def bbShardTable20214 : BBTable := (bbSet bbShardTable19954 bbShardCfg19954.state bbShardCfg19954.center bbA7)

noncomputable def bbShardCfg20214 : BBFiniteCfg := ⟨1,true,[true,true],[]⟩

noncomputable def bbShardTable20420 : BBTable := (bbSet bbShardTable19954 bbShardCfg19954.state bbShardCfg19954.center bbA9)

noncomputable def bbShardCfg20420 : BBFiniteCfg := ⟨2,true,[false,true],[]⟩

noncomputable def bbShardTable20748 : BBTable := (bbSet bbShardTable19602 bbShardCfg19602.state bbShardCfg19602.center bbA5)

noncomputable def bbShardCfg20748 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable20966 : BBTable := (bbSet bbShardTable19602 bbShardCfg19602.state bbShardCfg19602.center bbA7)

noncomputable def bbShardCfg20966 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable21460 : BBTable := (bbSet bbShardTable19602 bbShardCfg19602.state bbShardCfg19602.center bbA9)

noncomputable def bbShardCfg21460 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

noncomputable def bbShardTable21654 : BBTable := (bbSet bbShardTable19602 bbShardCfg19602.state bbShardCfg19602.center bbA11)

noncomputable def bbShardCfg21654 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable22015 : BBTable := (bbSet bbShardTable9415 bbShardCfg9415.state bbShardCfg9415.center bbA11)

noncomputable def bbShardCfg22015 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable22016 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA0)

noncomputable def bbShardCfg22016 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable22450 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA2)

noncomputable def bbShardCfg22450 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable22907 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA3)

noncomputable def bbShardCfg22907 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable23568 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA4)

noncomputable def bbShardCfg23568 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable23869 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA5)

noncomputable def bbShardCfg23869 : BBFiniteCfg := ⟨2,false,[true,false,true],[]⟩

noncomputable def bbShardTable24230 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA6)

noncomputable def bbShardCfg24230 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable24579 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA7)

noncomputable def bbShardCfg24579 : BBFiniteCfg := ⟨2,false,[true,true,true],[]⟩

noncomputable def bbShardTable25085 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA9)

noncomputable def bbShardCfg25085 : BBFiniteCfg := ⟨2,false,[false,true],[]⟩

noncomputable def bbShardTable25374 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA10)

noncomputable def bbShardCfg25374 : BBFiniteCfg := ⟨2,false,[],[true,true]⟩

noncomputable def bbShardTable25639 : BBTable := (bbSet bbShardTable22015 bbShardCfg22015.state bbShardCfg22015.center bbA11)

noncomputable def bbShardCfg25639 : BBFiniteCfg := ⟨2,false,[true,true],[]⟩

lemma bbShardChecked9421 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable9421 bbShardCfg9421 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable9421 bbShardCfg9421 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked9932 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable9932 bbShardCfg9932 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable9932 bbShardCfg9932 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked10161 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable10161 bbShardCfg10161 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable10161 bbShardCfg10161 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked9417 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable9417 bbShardCfg9417 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable9417 bbShardCfg9417 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked9421
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked9932
  · exact bbShardChecked10161


lemma bbShardChecked10527 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable10527 bbShardCfg10527 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable10527 bbShardCfg10527 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked10840 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable10840 bbShardCfg10840 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable10840 bbShardCfg10840 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked11093 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable11093 bbShardCfg11093 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable11093 bbShardCfg11093 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked11406 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable11406 bbShardCfg11406 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable11406 bbShardCfg11406 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked11647 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable11647 bbShardCfg11647 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable11647 bbShardCfg11647 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked11996 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable11996 bbShardCfg11996 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable11996 bbShardCfg11996 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked12453 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable12453 bbShardCfg12453 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable12453 bbShardCfg12453 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked13102 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable13102 bbShardCfg13102 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable13102 bbShardCfg13102 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked13571 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable13571 bbShardCfg13571 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable13571 bbShardCfg13571 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked10523 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable10523 bbShardCfg10523 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable10523 bbShardCfg10523 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked10527
  · exact bbShardChecked10840
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked11093
  · exact bbShardChecked11406
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked11647
  · exact bbShardChecked11996
  · exact bbShardChecked12453
  · exact bbShardChecked13102
  · exact bbShardChecked13571


lemma bbShardChecked14189 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable14189 bbShardCfg14189 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable14189 bbShardCfg14189 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked14508 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable14508 bbShardCfg14508 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable14508 bbShardCfg14508 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked14725 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable14725 bbShardCfg14725 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable14725 bbShardCfg14725 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked14185 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable14185 bbShardCfg14185 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable14185 bbShardCfg14185 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    exact bbShardChecked14189
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked14508
  · exact bbShardChecked14725


lemma bbShardChecked15028 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable15028 bbShardCfg15028 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable15028 bbShardCfg15028 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked15174 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable15174 bbShardCfg15174 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable15174 bbShardCfg15174 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked15451 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable15451 bbShardCfg15451 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable15451 bbShardCfg15451 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked15744 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable15744 bbShardCfg15744 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable15744 bbShardCfg15744 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked15889 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable15889 bbShardCfg15889 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable15889 bbShardCfg15889 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked16070 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable16070 bbShardCfg16070 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable16070 bbShardCfg16070 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked16419 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable16419 bbShardCfg16419 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable16419 bbShardCfg16419 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked15027 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable15027 bbShardCfg15027 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable15027 bbShardCfg15027 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked15028
  · decide +kernel
  · exact bbShardChecked15174
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    exact bbShardChecked15451
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked15744
  · exact bbShardChecked15889
  · exact bbShardChecked16070
  · exact bbShardChecked16419


lemma bbShardChecked16808 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable16808 bbShardCfg16808 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable16808 bbShardCfg16808 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked17232 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable17232 bbShardCfg17232 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable17232 bbShardCfg17232 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked17548 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable17548 bbShardCfg17548 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable17548 bbShardCfg17548 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked16804 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable16804 bbShardCfg16804 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable16804 bbShardCfg16804 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked16808
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA8 (by rfl)).trans ?_
    exact bbShardChecked17232
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked17548


lemma bbShardChecked17973 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable17973 bbShardCfg17973 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable17973 bbShardCfg17973 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked18685 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable18685 bbShardCfg18685 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable18685 bbShardCfg18685 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked19108 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable19108 bbShardCfg19108 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable19108 bbShardCfg19108 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked19313 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable19313 bbShardCfg19313 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable19313 bbShardCfg19313 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked17969 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable17969 bbShardCfg17969 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable17969 bbShardCfg17969 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked17973
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA9 (by rfl)).trans ?_
    exact bbShardChecked18685
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked19108
  · exact bbShardChecked19313


lemma bbShardChecked19604 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable19604 bbShardCfg19604 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable19604 bbShardCfg19604 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked20214 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable20214 bbShardCfg20214 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable20214 bbShardCfg20214 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked20420 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable20420 bbShardCfg20420 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable20420 bbShardCfg20420 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked19954 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable19954 bbShardCfg19954 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable19954 bbShardCfg19954 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked20214
  · decide +kernel
  · exact bbShardChecked20420
  · decide +kernel
  · decide +kernel


lemma bbShardChecked20748 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable20748 bbShardCfg20748 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable20748 bbShardCfg20748 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked20966 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable20966 bbShardCfg20966 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable20966 bbShardCfg20966 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked21460 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable21460 bbShardCfg21460 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable21460 bbShardCfg21460 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked21654 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable21654 bbShardCfg21654 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable21654 bbShardCfg21654 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked19602 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable19602 bbShardCfg19602 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable19602 bbShardCfg19602 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked19604
  · decide +kernel
  · exact bbShardChecked19954
  · decide +kernel
  · exact bbShardChecked20748
  · decide +kernel
  · exact bbShardChecked20966
  · decide +kernel
  · exact bbShardChecked21460
  · decide +kernel
  · exact bbShardChecked21654


lemma bbShardChecked22016 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable22016 bbShardCfg22016 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable22016 bbShardCfg22016 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked22450 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable22450 bbShardCfg22450 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable22450 bbShardCfg22450 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked22907 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable22907 bbShardCfg22907 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable22907 bbShardCfg22907 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked23568 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable23568 bbShardCfg23568 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable23568 bbShardCfg23568 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked23869 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable23869 bbShardCfg23869 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable23869 bbShardCfg23869 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked24230 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable24230 bbShardCfg24230 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable24230 bbShardCfg24230 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked24579 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable24579 bbShardCfg24579 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable24579 bbShardCfg24579 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked25085 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable25085 bbShardCfg25085 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable25085 bbShardCfg25085 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked25374 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable25374 bbShardCfg25374 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable25374 bbShardCfg25374 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked25639 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable25639 bbShardCfg25639 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable25639 bbShardCfg25639 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked22015 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable22015 bbShardCfg22015 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable22015 bbShardCfg22015 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked22016
  · decide +kernel
  · exact bbShardChecked22450
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked22907
  · exact bbShardChecked23568
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked23869
  · exact bbShardChecked24230
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked24579
  · decide +kernel
  · exact bbShardChecked25085
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked25374
  · exact bbShardChecked25639


lemma bbShardChecked9415 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable9415 bbShardCfg9415 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable9415 bbShardCfg9415 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked9417
  · decide +kernel
  · exact bbShardChecked10523
  · decide +kernel
  · exact bbShardChecked14185
  · decide +kernel
  · exact bbShardChecked15027
  · exact bbShardChecked16804
  · exact bbShardChecked17969
  · exact bbShardChecked19602
  · exact bbShardChecked22015

lemma bbFirstChecked6 : bbVerifiedFirst bbA6 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked9415

end OpenProofs.Lib.BBThree

end

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable25964 : BBTable := (bbSet bbEmpty 0 false bbA7)

noncomputable def bbShardCfg25964 : BBFiniteCfg := ⟨1,false,[true],[]⟩

noncomputable def bbShardTable25965 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA0)

noncomputable def bbShardCfg25965 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable25968 : BBTable := (bbSet bbShardTable25965 bbShardCfg25965.state bbShardCfg25965.center bbA2)

noncomputable def bbShardCfg25968 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable26480 : BBTable := (bbSet bbShardTable25965 bbShardCfg25965.state bbShardCfg25965.center bbA10)

noncomputable def bbShardCfg26480 : BBFiniteCfg := ⟨2,false,[],[true,false]⟩

noncomputable def bbShardTable26841 : BBTable := (bbSet bbShardTable25965 bbShardCfg25965.state bbShardCfg25965.center bbA11)

noncomputable def bbShardCfg26841 : BBFiniteCfg := ⟨2,false,[true],[]⟩

noncomputable def bbShardTable27071 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA2)

noncomputable def bbShardCfg27071 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable27074 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA2)

noncomputable def bbShardCfg27074 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable27388 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA4)

noncomputable def bbShardCfg27388 : BBFiniteCfg := ⟨1,true,[true],[false,true]⟩

noncomputable def bbShardTable27701 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA5)

noncomputable def bbShardCfg27701 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable27954 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA6)

noncomputable def bbShardCfg27954 : BBFiniteCfg := ⟨1,true,[true],[true,true]⟩

noncomputable def bbShardTable28303 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA7)

noncomputable def bbShardCfg28303 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable28544 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA8)

noncomputable def bbShardCfg28544 : BBFiniteCfg := ⟨2,false,[],[false,true]⟩

noncomputable def bbShardTable29193 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA9)

noncomputable def bbShardCfg29193 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable29650 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA10)

noncomputable def bbShardCfg29650 : BBFiniteCfg := ⟨2,false,[],[true,true]⟩

noncomputable def bbShardTable30263 : BBTable := (bbSet bbShardTable27071 bbShardCfg27071.state bbShardCfg27071.center bbA11)

noncomputable def bbShardCfg30263 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable30733 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA4)

noncomputable def bbShardCfg30733 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable30736 : BBTable := (bbSet bbShardTable30733 bbShardCfg30733.state bbShardCfg30733.center bbA2)

noncomputable def bbShardCfg30736 : BBFiniteCfg := ⟨0,true,[],[true,false]⟩

noncomputable def bbShardTable31056 : BBTable := (bbSet bbShardTable30733 bbShardCfg30733.state bbShardCfg30733.center bbA10)

noncomputable def bbShardCfg31056 : BBFiniteCfg := ⟨2,false,[],[true,false]⟩

noncomputable def bbShardTable31357 : BBTable := (bbSet bbShardTable30733 bbShardCfg30733.state bbShardCfg30733.center bbA11)

noncomputable def bbShardCfg31357 : BBFiniteCfg := ⟨2,false,[true],[]⟩

noncomputable def bbShardTable31575 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA6)

noncomputable def bbShardCfg31575 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable31577 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA1)

noncomputable def bbShardCfg31577 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable31722 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA2)

noncomputable def bbShardCfg31722 : BBFiniteCfg := ⟨0,true,[],[true,true]⟩

noncomputable def bbShardTable32011 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA3)

noncomputable def bbShardCfg32011 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable32292 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA8)

noncomputable def bbShardCfg32292 : BBFiniteCfg := ⟨2,false,[],[false,true]⟩

noncomputable def bbShardTable32473 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA9)

noncomputable def bbShardCfg32473 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable32618 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA10)

noncomputable def bbShardCfg32618 : BBFiniteCfg := ⟨2,false,[],[true,true]⟩

noncomputable def bbShardTable33003 : BBTable := (bbSet bbShardTable31575 bbShardCfg31575.state bbShardCfg31575.center bbA11)

noncomputable def bbShardCfg33003 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable33353 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA8)

noncomputable def bbShardCfg33353 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable33356 : BBTable := (bbSet bbShardTable33353 bbShardCfg33353.state bbShardCfg33353.center bbA2)

noncomputable def bbShardCfg33356 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable34068 : BBTable := (bbSet bbShardTable33353 bbShardCfg33353.state bbShardCfg33353.center bbA6)

noncomputable def bbShardCfg34068 : BBFiniteCfg := ⟨2,false,[],[false,true,false]⟩

noncomputable def bbShardTable34492 : BBTable := (bbSet bbShardTable33353 bbShardCfg33353.state bbShardCfg33353.center bbA10)

noncomputable def bbShardCfg34492 : BBFiniteCfg := ⟨2,false,[],[true,false]⟩

noncomputable def bbShardTable34781 : BBTable := (bbSet bbShardTable33353 bbShardCfg33353.state bbShardCfg33353.center bbA11)

noncomputable def bbShardCfg34781 : BBFiniteCfg := ⟨2,false,[true],[]⟩

noncomputable def bbShardTable34986 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA9)

noncomputable def bbShardCfg34986 : BBFiniteCfg := ⟨2,false,[false,true],[]⟩

noncomputable def bbShardTable34989 : BBTable := (bbSet bbShardTable34986 bbShardCfg34986.state bbShardCfg34986.center bbA2)

noncomputable def bbShardCfg34989 : BBFiniteCfg := ⟨1,true,[true,true],[]⟩

noncomputable def bbShardTable35413 : BBTable := (bbSet bbShardTable34986 bbShardCfg34986.state bbShardCfg34986.center bbA6)

noncomputable def bbShardCfg35413 : BBFiniteCfg := ⟨2,true,[false,true],[]⟩

noncomputable def bbShardTable35729 : BBTable := (bbSet bbShardTable34986 bbShardCfg34986.state bbShardCfg34986.center bbA10)

noncomputable def bbShardCfg35729 : BBFiniteCfg := ⟨2,true,[],[true,true]⟩

noncomputable def bbShardTable36151 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA10)

noncomputable def bbShardCfg36151 : BBFiniteCfg := ⟨2,true,[],[true]⟩

noncomputable def bbShardTable36153 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA1)

noncomputable def bbShardCfg36153 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable36586 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA2)

noncomputable def bbShardCfg36586 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable37247 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA3)

noncomputable def bbShardCfg37247 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable37704 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA4)

noncomputable def bbShardCfg37704 : BBFiniteCfg := ⟨2,false,[],[true,false,true]⟩

noncomputable def bbShardTable38065 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA5)

noncomputable def bbShardCfg38065 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable38366 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA6)

noncomputable def bbShardCfg38366 : BBFiniteCfg := ⟨2,false,[],[true,true,true]⟩

noncomputable def bbShardTable38775 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA7)

noncomputable def bbShardCfg38775 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable39124 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA8)

noncomputable def bbShardCfg39124 : BBFiniteCfg := ⟨2,false,[],[false,true]⟩

noncomputable def bbShardTable39510 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA10)

noncomputable def bbShardCfg39510 : BBFiniteCfg := ⟨2,false,[],[true,true]⟩

noncomputable def bbShardTable39835 : BBTable := (bbSet bbShardTable36151 bbShardCfg36151.state bbShardCfg36151.center bbA11)

noncomputable def bbShardCfg39835 : BBFiniteCfg := ⟨2,false,[true,true],[]⟩

noncomputable def bbShardTable40100 : BBTable := (bbSet bbShardTable25964 bbShardCfg25964.state bbShardCfg25964.center bbA11)

noncomputable def bbShardCfg40100 : BBFiniteCfg := ⟨2,false,[true,true],[]⟩

noncomputable def bbShardTable40101 : BBTable := (bbSet bbShardTable40100 bbShardCfg40100.state bbShardCfg40100.center bbA0)

noncomputable def bbShardCfg40101 : BBFiniteCfg := ⟨0,true,[true],[false]⟩

noncomputable def bbShardTable40451 : BBTable := (bbSet bbShardTable40100 bbShardCfg40100.state bbShardCfg40100.center bbA2)

noncomputable def bbShardCfg40451 : BBFiniteCfg := ⟨0,true,[true],[true]⟩

noncomputable def bbShardTable40662 : BBTable := (bbSet bbShardTable40451 bbShardCfg40451.state bbShardCfg40451.center bbA6)

noncomputable def bbShardCfg40662 : BBFiniteCfg := ⟨1,true,[],[true,true]⟩

noncomputable def bbShardTable40844 : BBTable := (bbSet bbShardTable40451 bbShardCfg40451.state bbShardCfg40451.center bbA8)

noncomputable def bbShardCfg40844 : BBFiniteCfg := ⟨2,true,[],[false,true]⟩

noncomputable def bbShardTable41245 : BBTable := (bbSet bbShardTable40100 bbShardCfg40100.state bbShardCfg40100.center bbA4)

noncomputable def bbShardCfg41245 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable41463 : BBTable := (bbSet bbShardTable40100 bbShardCfg40100.state bbShardCfg40100.center bbA6)

noncomputable def bbShardCfg41463 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable41957 : BBTable := (bbSet bbShardTable40100 bbShardCfg40100.state bbShardCfg40100.center bbA8)

noncomputable def bbShardCfg41957 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable42151 : BBTable := (bbSet bbShardTable40100 bbShardCfg40100.state bbShardCfg40100.center bbA10)

noncomputable def bbShardCfg42151 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

lemma bbShardChecked25968 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable25968 bbShardCfg25968 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable25968 bbShardCfg25968 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked26480 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable26480 bbShardCfg26480 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable26480 bbShardCfg26480 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked26841 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable26841 bbShardCfg26841 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable26841 bbShardCfg26841 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked25965 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable25965 bbShardCfg25965 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable25965 bbShardCfg25965 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked25968
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked26480
  · exact bbShardChecked26841


lemma bbShardChecked27074 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable27074 bbShardCfg27074 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable27074 bbShardCfg27074 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked27388 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable27388 bbShardCfg27388 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable27388 bbShardCfg27388 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked27701 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable27701 bbShardCfg27701 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable27701 bbShardCfg27701 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked27954 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable27954 bbShardCfg27954 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable27954 bbShardCfg27954 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked28303 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable28303 bbShardCfg28303 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable28303 bbShardCfg28303 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked28544 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable28544 bbShardCfg28544 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable28544 bbShardCfg28544 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked29193 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable29193 bbShardCfg29193 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable29193 bbShardCfg29193 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked29650 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable29650 bbShardCfg29650 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable29650 bbShardCfg29650 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked30263 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable30263 bbShardCfg30263 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable30263 bbShardCfg30263 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked27071 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable27071 bbShardCfg27071 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable27071 bbShardCfg27071 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked27074
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked27388
  · exact bbShardChecked27701
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked27954
  · exact bbShardChecked28303
  · exact bbShardChecked28544
  · exact bbShardChecked29193
  · exact bbShardChecked29650
  · exact bbShardChecked30263


lemma bbShardChecked30736 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable30736 bbShardCfg30736 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable30736 bbShardCfg30736 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked31056 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable31056 bbShardCfg31056 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable31056 bbShardCfg31056 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked31357 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable31357 bbShardCfg31357 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable31357 bbShardCfg31357 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked30733 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable30733 bbShardCfg30733 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable30733 bbShardCfg30733 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    exact bbShardChecked30736
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked31056
  · exact bbShardChecked31357


lemma bbShardChecked31577 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable31577 bbShardCfg31577 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable31577 bbShardCfg31577 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked31722 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable31722 bbShardCfg31722 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable31722 bbShardCfg31722 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked32011 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable32011 bbShardCfg32011 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable32011 bbShardCfg32011 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked32292 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable32292 bbShardCfg32292 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable32292 bbShardCfg32292 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked32473 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable32473 bbShardCfg32473 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable32473 bbShardCfg32473 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked32618 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable32618 bbShardCfg32618 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable32618 bbShardCfg32618 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked33003 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable33003 bbShardCfg33003 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable33003 bbShardCfg33003 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked31575 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable31575 bbShardCfg31575 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable31575 bbShardCfg31575 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked31577
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    exact bbShardChecked31722
  · exact bbShardChecked32011
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked32292
  · exact bbShardChecked32473
  · exact bbShardChecked32618
  · exact bbShardChecked33003


lemma bbShardChecked33356 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable33356 bbShardCfg33356 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable33356 bbShardCfg33356 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked34068 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable34068 bbShardCfg34068 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable34068 bbShardCfg34068 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked34492 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable34492 bbShardCfg34492 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable34492 bbShardCfg34492 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked34781 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable34781 bbShardCfg34781 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable34781 bbShardCfg34781 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked33353 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable33353 bbShardCfg33353 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable33353 bbShardCfg33353 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked33356
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA8 (by rfl)).trans ?_
    exact bbShardChecked34068
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked34492
  · exact bbShardChecked34781


lemma bbShardChecked34989 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable34989 bbShardCfg34989 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable34989 bbShardCfg34989 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked35413 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable35413 bbShardCfg35413 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable35413 bbShardCfg35413 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked35729 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable35729 bbShardCfg35729 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable35729 bbShardCfg35729 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked34986 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable34986 bbShardCfg34986 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable34986 bbShardCfg34986 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked34989
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA9 (by rfl)).trans ?_
    exact bbShardChecked35413
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked35729
  · decide +kernel


lemma bbShardChecked36153 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable36153 bbShardCfg36153 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable36153 bbShardCfg36153 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked36586 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable36586 bbShardCfg36586 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable36586 bbShardCfg36586 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked37247 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable37247 bbShardCfg37247 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable37247 bbShardCfg37247 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked37704 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable37704 bbShardCfg37704 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable37704 bbShardCfg37704 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked38065 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable38065 bbShardCfg38065 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable38065 bbShardCfg38065 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked38366 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable38366 bbShardCfg38366 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable38366 bbShardCfg38366 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked38775 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable38775 bbShardCfg38775 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable38775 bbShardCfg38775 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked39124 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable39124 bbShardCfg39124 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable39124 bbShardCfg39124 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked39510 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable39510 bbShardCfg39510 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable39510 bbShardCfg39510 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked39835 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable39835 bbShardCfg39835 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable39835 bbShardCfg39835 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked36151 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable36151 bbShardCfg36151 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable36151 bbShardCfg36151 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked36153
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked36586
  · exact bbShardChecked37247
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked37704
  · exact bbShardChecked38065
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked38366
  · exact bbShardChecked38775
  · exact bbShardChecked39124
  · decide +kernel
  · exact bbShardChecked39510
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked39835


lemma bbShardChecked40101 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable40101 bbShardCfg40101 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable40101 bbShardCfg40101 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked40662 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable40662 bbShardCfg40662 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable40662 bbShardCfg40662 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked40844 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable40844 bbShardCfg40844 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable40844 bbShardCfg40844 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked40451 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable40451 bbShardCfg40451 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable40451 bbShardCfg40451 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked40662
  · decide +kernel
  · exact bbShardChecked40844
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked41245 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable41245 bbShardCfg41245 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable41245 bbShardCfg41245 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked41463 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable41463 bbShardCfg41463 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable41463 bbShardCfg41463 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked41957 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable41957 bbShardCfg41957 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable41957 bbShardCfg41957 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked42151 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable42151 bbShardCfg42151 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable42151 bbShardCfg42151 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked40100 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable40100 bbShardCfg40100 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable40100 bbShardCfg40100 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked40101
  · decide +kernel
  · exact bbShardChecked40451
  · decide +kernel
  · exact bbShardChecked41245
  · decide +kernel
  · exact bbShardChecked41463
  · decide +kernel
  · exact bbShardChecked41957
  · decide +kernel
  · exact bbShardChecked42151
  · decide +kernel


lemma bbShardChecked25964 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable25964 bbShardCfg25964 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable25964 bbShardCfg25964 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked25965
  · decide +kernel
  · exact bbShardChecked27071
  · decide +kernel
  · exact bbShardChecked30733
  · decide +kernel
  · exact bbShardChecked31575
  · decide +kernel
  · exact bbShardChecked33353
  · exact bbShardChecked34986
  · exact bbShardChecked36151
  · exact bbShardChecked40100

lemma bbFirstChecked7 : bbVerifiedFirst bbA7 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked25964

end OpenProofs.Lib.BBThree

end

end

section

/- Verified search checkpoints grouped for kernel replay. -/

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable42513 : BBTable := (bbSet bbEmpty 0 false bbA8)

noncomputable def bbShardCfg42513 : BBFiniteCfg := ⟨2,false,[],[false]⟩

noncomputable def bbShardTable42517 : BBTable := (bbSet bbShardTable42513 bbShardCfg42513.state bbShardCfg42513.center bbA3)

noncomputable def bbShardCfg42517 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable42716 : BBTable := (bbSet bbShardTable42517 bbShardCfg42517.state bbShardCfg42517.center bbA6)

noncomputable def bbShardCfg42716 : BBFiniteCfg := ⟨1,false,[],[true,false]⟩

noncomputable def bbShardTable43077 : BBTable := (bbSet bbShardTable42517 bbShardCfg42517.state bbShardCfg42517.center bbA7)

noncomputable def bbShardCfg43077 : BBFiniteCfg := ⟨1,false,[true],[]⟩

noncomputable def bbShardTable43308 : BBTable := (bbSet bbShardTable42517 bbShardCfg42517.state bbShardCfg42517.center bbA10)

noncomputable def bbShardCfg43308 : BBFiniteCfg := ⟨0,true,[true],[false]⟩

noncomputable def bbShardTable43622 : BBTable := (bbSet bbShardTable42513 bbShardCfg42513.state bbShardCfg42513.center bbA4)

noncomputable def bbShardCfg43622 : BBFiniteCfg := ⟨1,false,[],[false,false]⟩

noncomputable def bbShardTable43626 : BBTable := (bbSet bbShardTable43622 bbShardCfg43622.state bbShardCfg43622.center bbA3)

noncomputable def bbShardCfg43626 : BBFiniteCfg := ⟨2,true,[],[false,false]⟩

noncomputable def bbShardTable43839 : BBTable := (bbSet bbShardTable42513 bbShardCfg42513.state bbShardCfg42513.center bbA5)

noncomputable def bbShardCfg43839 : BBFiniteCfg := ⟨1,false,[false],[]⟩

noncomputable def bbShardTable43843 : BBTable := (bbSet bbShardTable43839 bbShardCfg43839.state bbShardCfg43839.center bbA3)

noncomputable def bbShardCfg43843 : BBFiniteCfg := ⟨2,true,[false],[false]⟩

noncomputable def bbShardTable44104 : BBTable := (bbSet bbShardTable42513 bbShardCfg42513.state bbShardCfg42513.center bbA6)

noncomputable def bbShardCfg44104 : BBFiniteCfg := ⟨1,false,[],[true,false]⟩

noncomputable def bbShardTable44106 : BBTable := (bbSet bbShardTable44104 bbShardCfg44104.state bbShardCfg44104.center bbA1)

noncomputable def bbShardCfg44106 : BBFiniteCfg := ⟨0,true,[false],[false]⟩

noncomputable def bbShardTable44264 : BBTable := (bbSet bbShardTable44104 bbShardCfg44104.state bbShardCfg44104.center bbA3)

noncomputable def bbShardCfg44264 : BBFiniteCfg := ⟨0,true,[true],[false]⟩

noncomputable def bbShardTable44976 : BBTable := (bbSet bbShardTable44104 bbShardCfg44104.state bbShardCfg44104.center bbA7)

noncomputable def bbShardCfg44976 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable45304 : BBTable := (bbSet bbShardTable44104 bbShardCfg44104.state bbShardCfg44104.center bbA11)

noncomputable def bbShardCfg45304 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable45701 : BBTable := (bbSet bbShardTable42513 bbShardCfg42513.state bbShardCfg42513.center bbA7)

noncomputable def bbShardCfg45701 : BBFiniteCfg := ⟨1,false,[true],[]⟩

noncomputable def bbShardTable45702 : BBTable := (bbSet bbShardTable45701 bbShardCfg45701.state bbShardCfg45701.center bbA0)

noncomputable def bbShardCfg45702 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable45836 : BBTable := (bbSet bbShardTable45701 bbShardCfg45701.state bbShardCfg45701.center bbA2)

noncomputable def bbShardCfg45836 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable46197 : BBTable := (bbSet bbShardTable45701 bbShardCfg45701.state bbShardCfg45701.center bbA3)

noncomputable def bbShardCfg46197 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable46620 : BBTable := (bbSet bbShardTable45701 bbShardCfg45701.state bbShardCfg45701.center bbA6)

noncomputable def bbShardCfg46620 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable46888 : BBTable := (bbSet bbShardTable45701 bbShardCfg45701.state bbShardCfg45701.center bbA10)

noncomputable def bbShardCfg46888 : BBFiniteCfg := ⟨2,true,[],[true]⟩

lemma bbShardChecked42716 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable42716 bbShardCfg42716 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable42716 bbShardCfg42716 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked43077 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable43077 bbShardCfg43077 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable43077 bbShardCfg43077 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked43308 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable43308 bbShardCfg43308 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable43308 bbShardCfg43308 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked42517 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable42517 bbShardCfg42517 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable42517 bbShardCfg42517 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked42716
  · exact bbShardChecked43077
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    exact bbShardChecked43308
  · decide +kernel


lemma bbShardChecked43626 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable43626 bbShardCfg43626 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable43626 bbShardCfg43626 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked43622 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable43622 bbShardCfg43622 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable43622 bbShardCfg43622 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA8 (by rfl)).trans ?_
    exact bbShardChecked43626
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked43843 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable43843 bbShardCfg43843 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable43843 bbShardCfg43843 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked43839 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable43839 bbShardCfg43839 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable43839 bbShardCfg43839 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA8 (by rfl)).trans ?_
    exact bbShardChecked43843
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked44106 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable44106 bbShardCfg44106 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable44106 bbShardCfg44106 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked44264 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable44264 bbShardCfg44264 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable44264 bbShardCfg44264 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked44976 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable44976 bbShardCfg44976 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable44976 bbShardCfg44976 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked45304 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable45304 bbShardCfg45304 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable45304 bbShardCfg45304 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked44104 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable44104 bbShardCfg44104 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable44104 bbShardCfg44104 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked44106
  · decide +kernel
  · exact bbShardChecked44264
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked44976
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked45304


lemma bbShardChecked45702 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable45702 bbShardCfg45702 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable45702 bbShardCfg45702 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked45836 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable45836 bbShardCfg45836 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable45836 bbShardCfg45836 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked46197 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable46197 bbShardCfg46197 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable46197 bbShardCfg46197 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked46620 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable46620 bbShardCfg46620 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable46620 bbShardCfg46620 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked46888 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable46888 bbShardCfg46888 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable46888 bbShardCfg46888 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked45701 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable45701 bbShardCfg45701 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable45701 bbShardCfg45701 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked45702
  · decide +kernel
  · exact bbShardChecked45836
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA8 (by rfl)).trans ?_
    exact bbShardChecked46197
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked46620
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked46888
  · decide +kernel


lemma bbShardChecked42513 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable42513 bbShardCfg42513 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable42513 bbShardCfg42513 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA8 (by rfl)).trans ?_
    exact bbShardChecked42517
  · exact bbShardChecked43622
  · exact bbShardChecked43839
  · exact bbShardChecked44104
  · exact bbShardChecked45701
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma bbFirstChecked8 : bbVerifiedFirst bbA8 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked42513

end OpenProofs.Lib.BBThree

end

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable47218 : BBTable := (bbSet bbEmpty 0 false bbA9)

noncomputable def bbShardCfg47218 : BBFiniteCfg := ⟨2,false,[false],[]⟩

noncomputable def bbShardTable47221 : BBTable := (bbSet bbShardTable47218 bbShardCfg47218.state bbShardCfg47218.center bbA2)

noncomputable def bbShardCfg47221 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable47420 : BBTable := (bbSet bbShardTable47221 bbShardCfg47221.state bbShardCfg47221.center bbA6)

noncomputable def bbShardCfg47420 : BBFiniteCfg := ⟨1,false,[],[true]⟩

noncomputable def bbShardTable47649 : BBTable := (bbSet bbShardTable47221 bbShardCfg47221.state bbShardCfg47221.center bbA7)

noncomputable def bbShardCfg47649 : BBFiniteCfg := ⟨1,false,[true,false],[]⟩

noncomputable def bbShardTable48013 : BBTable := (bbSet bbShardTable47221 bbShardCfg47221.state bbShardCfg47221.center bbA11)

noncomputable def bbShardCfg48013 : BBFiniteCfg := ⟨0,true,[false],[true]⟩

noncomputable def bbShardTable48327 : BBTable := (bbSet bbShardTable47218 bbShardCfg47218.state bbShardCfg47218.center bbA4)

noncomputable def bbShardCfg48327 : BBFiniteCfg := ⟨1,false,[],[false]⟩

noncomputable def bbShardTable48330 : BBTable := (bbSet bbShardTable48327 bbShardCfg48327.state bbShardCfg48327.center bbA2)

noncomputable def bbShardCfg48330 : BBFiniteCfg := ⟨2,true,[false],[false]⟩

noncomputable def bbShardTable48592 : BBTable := (bbSet bbShardTable47218 bbShardCfg47218.state bbShardCfg47218.center bbA5)

noncomputable def bbShardCfg48592 : BBFiniteCfg := ⟨1,false,[false,false],[]⟩

noncomputable def bbShardTable48595 : BBTable := (bbSet bbShardTable48592 bbShardCfg48592.state bbShardCfg48592.center bbA2)

noncomputable def bbShardCfg48595 : BBFiniteCfg := ⟨2,true,[false,false],[]⟩

noncomputable def bbShardTable48809 : BBTable := (bbSet bbShardTable47218 bbShardCfg47218.state bbShardCfg47218.center bbA6)

noncomputable def bbShardCfg48809 : BBFiniteCfg := ⟨1,false,[],[true]⟩

noncomputable def bbShardTable48811 : BBTable := (bbSet bbShardTable48809 bbShardCfg48809.state bbShardCfg48809.center bbA1)

noncomputable def bbShardCfg48811 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable48944 : BBTable := (bbSet bbShardTable48809 bbShardCfg48809.state bbShardCfg48809.center bbA2)

noncomputable def bbShardCfg48944 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

noncomputable def bbShardTable49293 : BBTable := (bbSet bbShardTable48809 bbShardCfg48809.state bbShardCfg48809.center bbA3)

noncomputable def bbShardCfg49293 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable49729 : BBTable := (bbSet bbShardTable48809 bbShardCfg48809.state bbShardCfg48809.center bbA7)

noncomputable def bbShardCfg49729 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable49997 : BBTable := (bbSet bbShardTable48809 bbShardCfg48809.state bbShardCfg48809.center bbA11)

noncomputable def bbShardCfg49997 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable50322 : BBTable := (bbSet bbShardTable47218 bbShardCfg47218.state bbShardCfg47218.center bbA7)

noncomputable def bbShardCfg50322 : BBFiniteCfg := ⟨1,false,[true,false],[]⟩

noncomputable def bbShardTable50323 : BBTable := (bbSet bbShardTable50322 bbShardCfg50322.state bbShardCfg50322.center bbA0)

noncomputable def bbShardCfg50323 : BBFiniteCfg := ⟨0,true,[false],[false]⟩

noncomputable def bbShardTable50481 : BBTable := (bbSet bbShardTable50322 bbShardCfg50322.state bbShardCfg50322.center bbA2)

noncomputable def bbShardCfg50481 : BBFiniteCfg := ⟨0,true,[false],[true]⟩

noncomputable def bbShardTable51193 : BBTable := (bbSet bbShardTable50322 bbShardCfg50322.state bbShardCfg50322.center bbA6)

noncomputable def bbShardCfg51193 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable51521 : BBTable := (bbSet bbShardTable50322 bbShardCfg50322.state bbShardCfg50322.center bbA10)

noncomputable def bbShardCfg51521 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

lemma bbShardChecked47420 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable47420 bbShardCfg47420 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable47420 bbShardCfg47420 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked47649 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable47649 bbShardCfg47649 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable47649 bbShardCfg47649 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48013 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable48013 bbShardCfg48013 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable48013 bbShardCfg48013 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked47221 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable47221 bbShardCfg47221 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable47221 bbShardCfg47221 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked47420
  · exact bbShardChecked47649
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    exact bbShardChecked48013


lemma bbShardChecked48330 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable48330 bbShardCfg48330 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable48330 bbShardCfg48330 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48327 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable48327 bbShardCfg48327 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable48327 bbShardCfg48327 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA9 (by rfl)).trans ?_
    exact bbShardChecked48330
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48595 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable48595 bbShardCfg48595 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable48595 bbShardCfg48595 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48592 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable48592 bbShardCfg48592 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable48592 bbShardCfg48592 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA9 (by rfl)).trans ?_
    exact bbShardChecked48595
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48811 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable48811 bbShardCfg48811 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable48811 bbShardCfg48811 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48944 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable48944 bbShardCfg48944 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable48944 bbShardCfg48944 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked49293 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable49293 bbShardCfg49293 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable49293 bbShardCfg49293 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked49729 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable49729 bbShardCfg49729 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable49729 bbShardCfg49729 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked49997 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable49997 bbShardCfg49997 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable49997 bbShardCfg49997 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked48809 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable48809 bbShardCfg48809 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable48809 bbShardCfg48809 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked48811
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA9 (by rfl)).trans ?_
    exact bbShardChecked48944
  · exact bbShardChecked49293
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked49729
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked49997


lemma bbShardChecked50323 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable50323 bbShardCfg50323 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable50323 bbShardCfg50323 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked50481 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable50481 bbShardCfg50481 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable50481 bbShardCfg50481 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked51193 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable51193 bbShardCfg51193 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable51193 bbShardCfg51193 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked51521 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable51521 bbShardCfg51521 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable51521 bbShardCfg51521 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked50322 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable50322 bbShardCfg50322 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable50322 bbShardCfg50322 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked50323
  · decide +kernel
  · exact bbShardChecked50481
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked51193
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked51521
  · decide +kernel


lemma bbShardChecked47218 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable47218 bbShardCfg47218 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable47218 bbShardCfg47218 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA9 (by rfl)).trans ?_
    exact bbShardChecked47221
  · decide +kernel
  · exact bbShardChecked48327
  · exact bbShardChecked48592
  · exact bbShardChecked48809
  · exact bbShardChecked50322
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma bbFirstChecked9 : bbVerifiedFirst bbA9 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked47218

end OpenProofs.Lib.BBThree

end

end

section

/- Verified search checkpoints grouped for kernel replay. -/

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable51923 : BBTable := (bbSet bbEmpty 0 false bbA10)

noncomputable def bbShardCfg51923 : BBFiniteCfg := ⟨2,false,[],[true]⟩

noncomputable def bbShardTable51925 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA1)

noncomputable def bbShardCfg51925 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable51929 : BBTable := (bbSet bbShardTable51925 bbShardCfg51925.state bbShardCfg51925.center bbA3)

noncomputable def bbShardCfg51929 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

noncomputable def bbShardTable52436 : BBTable := (bbSet bbShardTable51925 bbShardCfg51925.state bbShardCfg51925.center bbA6)

noncomputable def bbShardCfg52436 : BBFiniteCfg := ⟨1,false,[],[true]⟩

noncomputable def bbShardTable52665 : BBTable := (bbSet bbShardTable51925 bbShardCfg51925.state bbShardCfg51925.center bbA7)

noncomputable def bbShardCfg52665 : BBFiniteCfg := ⟨1,false,[true,false],[]⟩

noncomputable def bbShardTable53031 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA3)

noncomputable def bbShardCfg53031 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable53035 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA3)

noncomputable def bbShardCfg53035 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable53348 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA4)

noncomputable def bbShardCfg53348 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable53805 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA5)

noncomputable def bbShardCfg53805 : BBFiniteCfg := ⟨1,false,[false,true],[]⟩

noncomputable def bbShardTable54454 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA6)

noncomputable def bbShardCfg54454 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable54923 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA7)

noncomputable def bbShardCfg54923 : BBFiniteCfg := ⟨1,false,[true,true],[]⟩

noncomputable def bbShardTable55536 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA8)

noncomputable def bbShardCfg55536 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable55789 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA9)

noncomputable def bbShardCfg55789 : BBFiniteCfg := ⟨2,true,[false,true],[true]⟩

noncomputable def bbShardTable56102 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA10)

noncomputable def bbShardCfg56102 : BBFiniteCfg := ⟨2,true,[],[true]⟩

noncomputable def bbShardTable56343 : BBTable := (bbSet bbShardTable53031 bbShardCfg53031.state bbShardCfg53031.center bbA11)

noncomputable def bbShardCfg56343 : BBFiniteCfg := ⟨2,true,[true,true],[true]⟩

noncomputable def bbShardTable56692 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA4)

noncomputable def bbShardCfg56692 : BBFiniteCfg := ⟨1,false,[],[false,true]⟩

noncomputable def bbShardTable56696 : BBTable := (bbSet bbShardTable56692 bbShardCfg56692.state bbShardCfg56692.center bbA3)

noncomputable def bbShardCfg56696 : BBFiniteCfg := ⟨2,true,[],[true,true]⟩

noncomputable def bbShardTable57204 : BBTable := (bbSet bbShardTable56692 bbShardCfg56692.state bbShardCfg56692.center bbA7)

noncomputable def bbShardCfg57204 : BBFiniteCfg := ⟨1,true,[true,true],[]⟩

noncomputable def bbShardTable57628 : BBTable := (bbSet bbShardTable56692 bbShardCfg56692.state bbShardCfg56692.center bbA11)

noncomputable def bbShardCfg57628 : BBFiniteCfg := ⟨1,true,[],[false,true]⟩

noncomputable def bbShardTable57857 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA5)

noncomputable def bbShardCfg57857 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable57861 : BBTable := (bbSet bbShardTable57857 bbShardCfg57857.state bbShardCfg57857.center bbA3)

noncomputable def bbShardCfg57861 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

noncomputable def bbShardTable58524 : BBTable := (bbSet bbShardTable57857 bbShardCfg57857.state bbShardCfg57857.center bbA6)

noncomputable def bbShardCfg58524 : BBFiniteCfg := ⟨1,false,[],[true]⟩

noncomputable def bbShardTable58729 : BBTable := (bbSet bbShardTable57857 bbShardCfg57857.state bbShardCfg57857.center bbA7)

noncomputable def bbShardCfg58729 : BBFiniteCfg := ⟨1,false,[true,false],[]⟩

noncomputable def bbShardTable59225 : BBTable := (bbSet bbShardTable57857 bbShardCfg57857.state bbShardCfg57857.center bbA11)

noncomputable def bbShardCfg59225 : BBFiniteCfg := ⟨1,false,[false,true,false],[]⟩

noncomputable def bbShardTable59490 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA6)

noncomputable def bbShardCfg59490 : BBFiniteCfg := ⟨1,false,[],[true,true]⟩

noncomputable def bbShardTable59492 : BBTable := (bbSet bbShardTable59490 bbShardCfg59490.state bbShardCfg59490.center bbA1)

noncomputable def bbShardCfg59492 : BBFiniteCfg := ⟨0,true,[false],[true]⟩

noncomputable def bbShardTable59842 : BBTable := (bbSet bbShardTable59490 bbShardCfg59490.state bbShardCfg59490.center bbA3)

noncomputable def bbShardCfg59842 : BBFiniteCfg := ⟨0,true,[true],[true]⟩

noncomputable def bbShardTable59992 : BBTable := (bbSet bbShardTable59842 bbShardCfg59842.state bbShardCfg59842.center bbA5)

noncomputable def bbShardCfg59992 : BBFiniteCfg := ⟨1,true,[false,true],[]⟩

noncomputable def bbShardTable60502 : BBTable := (bbSet bbShardTable59842 bbShardCfg59842.state bbShardCfg59842.center bbA11)

noncomputable def bbShardCfg60502 : BBFiniteCfg := ⟨2,true,[true,true],[]⟩

noncomputable def bbShardTable60636 : BBTable := (bbSet bbShardTable59490 bbShardCfg59490.state bbShardCfg59490.center bbA5)

noncomputable def bbShardCfg60636 : BBFiniteCfg := ⟨1,true,[false],[true]⟩

noncomputable def bbShardTable60830 : BBTable := (bbSet bbShardTable59490 bbShardCfg59490.state bbShardCfg59490.center bbA7)

noncomputable def bbShardCfg60830 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable61192 : BBTable := (bbSet bbShardTable59490 bbShardCfg59490.state bbShardCfg59490.center bbA9)

noncomputable def bbShardCfg61192 : BBFiniteCfg := ⟨2,true,[false],[true]⟩

noncomputable def bbShardTable61410 : BBTable := (bbSet bbShardTable59490 bbShardCfg59490.state bbShardCfg59490.center bbA11)

noncomputable def bbShardCfg61410 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable61903 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA7)

noncomputable def bbShardCfg61903 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable61904 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA0)

noncomputable def bbShardCfg61904 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable62338 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA2)

noncomputable def bbShardCfg62338 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable62795 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA3)

noncomputable def bbShardCfg62795 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable63553 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA5)

noncomputable def bbShardCfg63553 : BBFiniteCfg := ⟨1,false,[false,true],[]⟩

noncomputable def bbShardTable63842 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA6)

noncomputable def bbShardCfg63842 : BBFiniteCfg := ⟨1,false,[],[true,true]⟩

noncomputable def bbShardTable64107 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA7)

noncomputable def bbShardCfg64107 : BBFiniteCfg := ⟨1,false,[true,true],[]⟩

noncomputable def bbShardTable64432 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA8)

noncomputable def bbShardCfg64432 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable64733 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA9)

noncomputable def bbShardCfg64733 : BBFiniteCfg := ⟨1,false,[true,false,true],[]⟩

noncomputable def bbShardTable65094 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA10)

noncomputable def bbShardCfg65094 : BBFiniteCfg := ⟨2,true,[],[true]⟩

noncomputable def bbShardTable65443 : BBTable := (bbSet bbShardTable61903 bbShardCfg61903.state bbShardCfg61903.center bbA11)

noncomputable def bbShardCfg65443 : BBFiniteCfg := ⟨1,false,[true,true,true],[]⟩

noncomputable def bbShardTable65853 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA9)

noncomputable def bbShardCfg65853 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable65857 : BBTable := (bbSet bbShardTable65853 bbShardCfg65853.state bbShardCfg65853.center bbA3)

noncomputable def bbShardCfg65857 : BBFiniteCfg := ⟨0,true,[true,false],[]⟩

noncomputable def bbShardTable66172 : BBTable := (bbSet bbShardTable65853 bbShardCfg65853.state bbShardCfg65853.center bbA6)

noncomputable def bbShardCfg66172 : BBFiniteCfg := ⟨1,false,[],[true]⟩

noncomputable def bbShardTable66389 : BBTable := (bbSet bbShardTable65853 bbShardCfg65853.state bbShardCfg65853.center bbA7)

noncomputable def bbShardCfg66389 : BBFiniteCfg := ⟨1,false,[true,false],[]⟩

noncomputable def bbShardTable66695 : BBTable := (bbSet bbShardTable51923 bbShardCfg51923.state bbShardCfg51923.center bbA11)

noncomputable def bbShardCfg66695 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable66696 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA0)

noncomputable def bbShardCfg66696 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable66842 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA2)

noncomputable def bbShardCfg66842 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable67119 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA3)

noncomputable def bbShardCfg67119 : BBFiniteCfg := ⟨0,true,[true,true],[]⟩

noncomputable def bbShardTable67408 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA4)

noncomputable def bbShardCfg67408 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable67553 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA5)

noncomputable def bbShardCfg67553 : BBFiniteCfg := ⟨1,false,[false,true],[]⟩

noncomputable def bbShardTable67734 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA6)

noncomputable def bbShardCfg67734 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable68083 : BBTable := (bbSet bbShardTable66695 bbShardCfg66695.state bbShardCfg66695.center bbA7)

noncomputable def bbShardCfg68083 : BBFiniteCfg := ⟨1,false,[true,true],[]⟩

lemma bbShardChecked51929 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable51929 bbShardCfg51929 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable51929 bbShardCfg51929 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked52436 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable52436 bbShardCfg52436 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable52436 bbShardCfg52436 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked52665 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable52665 bbShardCfg52665 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable52665 bbShardCfg52665 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked51925 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable51925 bbShardCfg51925 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable51925 bbShardCfg51925 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked51929
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked52436
  · exact bbShardChecked52665
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked53035 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable53035 bbShardCfg53035 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable53035 bbShardCfg53035 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked53348 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable53348 bbShardCfg53348 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable53348 bbShardCfg53348 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked53805 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable53805 bbShardCfg53805 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable53805 bbShardCfg53805 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked54454 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable54454 bbShardCfg54454 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable54454 bbShardCfg54454 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked54923 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable54923 bbShardCfg54923 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable54923 bbShardCfg54923 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked55536 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable55536 bbShardCfg55536 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable55536 bbShardCfg55536 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked55789 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable55789 bbShardCfg55789 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable55789 bbShardCfg55789 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked56102 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable56102 bbShardCfg56102 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable56102 bbShardCfg56102 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked56343 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable56343 bbShardCfg56343 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable56343 bbShardCfg56343 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked53031 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable53031 bbShardCfg53031 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable53031 bbShardCfg53031 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked53035
  · exact bbShardChecked53348
  · exact bbShardChecked53805
  · exact bbShardChecked54454
  · exact bbShardChecked54923
  · exact bbShardChecked55536
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked55789
  · exact bbShardChecked56102
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked56343


lemma bbShardChecked56696 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable56696 bbShardCfg56696 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable56696 bbShardCfg56696 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked57204 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable57204 bbShardCfg57204 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable57204 bbShardCfg57204 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked57628 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable57628 bbShardCfg57628 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable57628 bbShardCfg57628 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked56692 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable56692 bbShardCfg56692 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable56692 bbShardCfg56692 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked56696
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked57204
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA4 (by rfl)).trans ?_
    exact bbShardChecked57628


lemma bbShardChecked57861 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable57861 bbShardCfg57861 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable57861 bbShardCfg57861 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked58524 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable58524 bbShardCfg58524 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable58524 bbShardCfg58524 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked58729 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable58729 bbShardCfg58729 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable58729 bbShardCfg58729 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked59225 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable59225 bbShardCfg59225 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable59225 bbShardCfg59225 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked57857 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable57857 bbShardCfg57857 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable57857 bbShardCfg57857 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked57861
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked58524
  · exact bbShardChecked58729
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA5 (by rfl)).trans ?_
    exact bbShardChecked59225


lemma bbShardChecked59492 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable59492 bbShardCfg59492 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable59492 bbShardCfg59492 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked59992 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable59992 bbShardCfg59992 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable59992 bbShardCfg59992 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked60502 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable60502 bbShardCfg60502 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable60502 bbShardCfg60502 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked59842 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable59842 bbShardCfg59842 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable59842 bbShardCfg59842 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked59992
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked60502


lemma bbShardChecked60636 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable60636 bbShardCfg60636 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable60636 bbShardCfg60636 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked60830 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable60830 bbShardCfg60830 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable60830 bbShardCfg60830 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked61192 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable61192 bbShardCfg61192 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable61192 bbShardCfg61192 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked61410 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable61410 bbShardCfg61410 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable61410 bbShardCfg61410 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked59490 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable59490 bbShardCfg59490 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable59490 bbShardCfg59490 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked59492
  · decide +kernel
  · exact bbShardChecked59842
  · decide +kernel
  · exact bbShardChecked60636
  · decide +kernel
  · exact bbShardChecked60830
  · decide +kernel
  · exact bbShardChecked61192
  · decide +kernel
  · exact bbShardChecked61410


lemma bbShardChecked61904 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable61904 bbShardCfg61904 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable61904 bbShardCfg61904 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked62338 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable62338 bbShardCfg62338 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable62338 bbShardCfg62338 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked62795 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable62795 bbShardCfg62795 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable62795 bbShardCfg62795 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked63553 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable63553 bbShardCfg63553 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable63553 bbShardCfg63553 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked63842 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable63842 bbShardCfg63842 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable63842 bbShardCfg63842 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked64107 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable64107 bbShardCfg64107 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable64107 bbShardCfg64107 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked64432 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable64432 bbShardCfg64432 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable64432 bbShardCfg64432 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked64733 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable64733 bbShardCfg64733 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable64733 bbShardCfg64733 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked65094 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable65094 bbShardCfg65094 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable65094 bbShardCfg65094 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked65443 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable65443 bbShardCfg65443 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable65443 bbShardCfg65443 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked61903 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable61903 bbShardCfg61903 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable61903 bbShardCfg61903 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked61904
  · decide +kernel
  · exact bbShardChecked62338
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    exact bbShardChecked62795
  · decide +kernel
  · exact bbShardChecked63553
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked63842
  · exact bbShardChecked64107
  · exact bbShardChecked64432
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked64733
  · exact bbShardChecked65094
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked65443


lemma bbShardChecked65857 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable65857 bbShardCfg65857 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable65857 bbShardCfg65857 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked66172 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable66172 bbShardCfg66172 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable66172 bbShardCfg66172 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked66389 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable66389 bbShardCfg66389 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable66389 bbShardCfg66389 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked65853 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable65853 bbShardCfg65853 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable65853 bbShardCfg65853 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    exact bbShardChecked65857
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked66172
  · exact bbShardChecked66389
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked66696 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable66696 bbShardCfg66696 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable66696 bbShardCfg66696 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked66842 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable66842 bbShardCfg66842 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable66842 bbShardCfg66842 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked67119 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable67119 bbShardCfg67119 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable67119 bbShardCfg67119 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked67408 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable67408 bbShardCfg67408 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable67408 bbShardCfg67408 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked67553 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable67553 bbShardCfg67553 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable67553 bbShardCfg67553 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked67734 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable67734 bbShardCfg67734 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable67734 bbShardCfg67734 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked68083 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable68083 bbShardCfg68083 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable68083 bbShardCfg68083 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked66695 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable66695 bbShardCfg66695 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable66695 bbShardCfg66695 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked66696
  · decide +kernel
  · exact bbShardChecked66842
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA10 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA3 (by rfl)).trans ?_
    exact bbShardChecked67119
  · exact bbShardChecked67408
  · exact bbShardChecked67553
  · exact bbShardChecked67734
  · exact bbShardChecked68083
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked51923 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable51923 bbShardCfg51923 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable51923 bbShardCfg51923 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked51925
  · decide +kernel
  · exact bbShardChecked53031
  · exact bbShardChecked56692
  · exact bbShardChecked57857
  · exact bbShardChecked59490
  · exact bbShardChecked61903
  · decide +kernel
  · exact bbShardChecked65853
  · decide +kernel
  · exact bbShardChecked66695

lemma bbFirstChecked10 : bbVerifiedFirst bbA10 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked51923

end OpenProofs.Lib.BBThree

end

section
namespace OpenProofs.Lib.BBThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def bbShardTable68472 : BBTable := (bbSet bbEmpty 0 false bbA11)

noncomputable def bbShardCfg68472 : BBFiniteCfg := ⟨2,false,[true],[]⟩

noncomputable def bbShardTable68473 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA0)

noncomputable def bbShardCfg68473 : BBFiniteCfg := ⟨0,true,[],[false]⟩

noncomputable def bbShardTable68476 : BBTable := (bbSet bbShardTable68473 bbShardCfg68473.state bbShardCfg68473.center bbA2)

noncomputable def bbShardCfg68476 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable68984 : BBTable := (bbSet bbShardTable68473 bbShardCfg68473.state bbShardCfg68473.center bbA6)

noncomputable def bbShardCfg68984 : BBFiniteCfg := ⟨1,false,[],[true,false]⟩

noncomputable def bbShardTable69345 : BBTable := (bbSet bbShardTable68473 bbShardCfg68473.state bbShardCfg68473.center bbA7)

noncomputable def bbShardCfg69345 : BBFiniteCfg := ⟨1,false,[true],[]⟩

noncomputable def bbShardTable69579 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA2)

noncomputable def bbShardCfg69579 : BBFiniteCfg := ⟨0,true,[],[true]⟩

noncomputable def bbShardTable69582 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA2)

noncomputable def bbShardCfg69582 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable69896 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA4)

noncomputable def bbShardCfg69896 : BBFiniteCfg := ⟨1,false,[],[false,true]⟩

noncomputable def bbShardTable70545 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA5)

noncomputable def bbShardCfg70545 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable71002 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA6)

noncomputable def bbShardCfg71002 : BBFiniteCfg := ⟨1,false,[],[true,true]⟩

noncomputable def bbShardTable71615 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA7)

noncomputable def bbShardCfg71615 : BBFiniteCfg := ⟨1,true,[true],[]⟩

noncomputable def bbShardTable72084 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA8)

noncomputable def bbShardCfg72084 : BBFiniteCfg := ⟨2,true,[true],[false,true]⟩

noncomputable def bbShardTable72397 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA9)

noncomputable def bbShardCfg72397 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable72650 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA10)

noncomputable def bbShardCfg72650 : BBFiniteCfg := ⟨2,true,[true],[true,true]⟩

noncomputable def bbShardTable72999 : BBTable := (bbSet bbShardTable69579 bbShardCfg69579.state bbShardCfg69579.center bbA11)

noncomputable def bbShardCfg72999 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable73241 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA4)

noncomputable def bbShardCfg73241 : BBFiniteCfg := ⟨1,true,[],[false]⟩

noncomputable def bbShardTable73244 : BBTable := (bbSet bbShardTable73241 bbShardCfg73241.state bbShardCfg73241.center bbA2)

noncomputable def bbShardCfg73244 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable73908 : BBTable := (bbSet bbShardTable73241 bbShardCfg73241.state bbShardCfg73241.center bbA6)

noncomputable def bbShardCfg73908 : BBFiniteCfg := ⟨1,false,[],[true,false]⟩

noncomputable def bbShardTable74197 : BBTable := (bbSet bbShardTable73241 bbShardCfg73241.state bbShardCfg73241.center bbA7)

noncomputable def bbShardCfg74197 : BBFiniteCfg := ⟨1,false,[true],[]⟩

noncomputable def bbShardTable74608 : BBTable := (bbSet bbShardTable73241 bbShardCfg73241.state bbShardCfg73241.center bbA10)

noncomputable def bbShardCfg74608 : BBFiniteCfg := ⟨1,false,[],[false,true,false]⟩

noncomputable def bbShardTable74874 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA5)

noncomputable def bbShardCfg74874 : BBFiniteCfg := ⟨1,false,[false,true],[]⟩

noncomputable def bbShardTable74877 : BBTable := (bbSet bbShardTable74874 bbShardCfg74874.state bbShardCfg74874.center bbA2)

noncomputable def bbShardCfg74877 : BBFiniteCfg := ⟨2,true,[true,true],[]⟩

noncomputable def bbShardTable75385 : BBTable := (bbSet bbShardTable74874 bbShardCfg74874.state bbShardCfg74874.center bbA6)

noncomputable def bbShardCfg75385 : BBFiniteCfg := ⟨1,true,[],[true,true]⟩

noncomputable def bbShardTable75809 : BBTable := (bbSet bbShardTable74874 bbShardCfg74874.state bbShardCfg74874.center bbA10)

noncomputable def bbShardCfg75809 : BBFiniteCfg := ⟨1,true,[false,true],[]⟩

noncomputable def bbShardTable76039 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA6)

noncomputable def bbShardCfg76039 : BBFiniteCfg := ⟨1,true,[],[true]⟩

noncomputable def bbShardTable76041 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA1)

noncomputable def bbShardCfg76041 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable76474 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA2)

noncomputable def bbShardCfg76474 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable77135 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA3)

noncomputable def bbShardCfg77135 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable77592 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA4)

noncomputable def bbShardCfg77592 : BBFiniteCfg := ⟨1,false,[],[false,true]⟩

noncomputable def bbShardTable77978 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA6)

noncomputable def bbShardCfg77978 : BBFiniteCfg := ⟨1,false,[],[true,true]⟩

noncomputable def bbShardTable78303 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA7)

noncomputable def bbShardCfg78303 : BBFiniteCfg := ⟨1,false,[true,true],[]⟩

noncomputable def bbShardTable78568 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA8)

noncomputable def bbShardCfg78568 : BBFiniteCfg := ⟨1,false,[],[true,false,true]⟩

noncomputable def bbShardTable78929 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA9)

noncomputable def bbShardCfg78929 : BBFiniteCfg := ⟨2,true,[false],[]⟩

noncomputable def bbShardTable79230 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA10)

noncomputable def bbShardCfg79230 : BBFiniteCfg := ⟨1,false,[],[true,true,true]⟩

noncomputable def bbShardTable79639 : BBTable := (bbSet bbShardTable76039 bbShardCfg76039.state bbShardCfg76039.center bbA11)

noncomputable def bbShardCfg79639 : BBFiniteCfg := ⟨2,true,[true],[]⟩

noncomputable def bbShardTable79988 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA7)

noncomputable def bbShardCfg79988 : BBFiniteCfg := ⟨1,false,[true,true],[]⟩

noncomputable def bbShardTable79989 : BBTable := (bbSet bbShardTable79988 bbShardCfg79988.state bbShardCfg79988.center bbA0)

noncomputable def bbShardCfg79989 : BBFiniteCfg := ⟨0,true,[true],[false]⟩

noncomputable def bbShardTable80339 : BBTable := (bbSet bbShardTable79988 bbShardCfg79988.state bbShardCfg79988.center bbA2)

noncomputable def bbShardCfg80339 : BBFiniteCfg := ⟨0,true,[true],[true]⟩

noncomputable def bbShardTable80416 : BBTable := (bbSet bbShardTable80339 bbShardCfg80339.state bbShardCfg80339.center bbA4)

noncomputable def bbShardCfg80416 : BBFiniteCfg := ⟨1,true,[],[false,true]⟩

noncomputable def bbShardTable80950 : BBTable := (bbSet bbShardTable80339 bbShardCfg80339.state bbShardCfg80339.center bbA10)

noncomputable def bbShardCfg80950 : BBFiniteCfg := ⟨2,true,[],[true,true]⟩

noncomputable def bbShardTable81133 : BBTable := (bbSet bbShardTable79988 bbShardCfg79988.state bbShardCfg79988.center bbA4)

noncomputable def bbShardCfg81133 : BBFiniteCfg := ⟨1,true,[true],[false]⟩

noncomputable def bbShardTable81327 : BBTable := (bbSet bbShardTable79988 bbShardCfg79988.state bbShardCfg79988.center bbA6)

noncomputable def bbShardCfg81327 : BBFiniteCfg := ⟨1,true,[true],[true]⟩

noncomputable def bbShardTable81689 : BBTable := (bbSet bbShardTable79988 bbShardCfg79988.state bbShardCfg79988.center bbA8)

noncomputable def bbShardCfg81689 : BBFiniteCfg := ⟨2,true,[true],[false]⟩

noncomputable def bbShardTable81907 : BBTable := (bbSet bbShardTable79988 bbShardCfg79988.state bbShardCfg79988.center bbA10)

noncomputable def bbShardCfg81907 : BBFiniteCfg := ⟨2,true,[true],[true]⟩

noncomputable def bbShardTable82401 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA8)

noncomputable def bbShardCfg82401 : BBFiniteCfg := ⟨2,true,[],[false]⟩

noncomputable def bbShardTable82404 : BBTable := (bbSet bbShardTable82401 bbShardCfg82401.state bbShardCfg82401.center bbA2)

noncomputable def bbShardCfg82404 : BBFiniteCfg := ⟨0,true,[],[true,false]⟩

noncomputable def bbShardTable82720 : BBTable := (bbSet bbShardTable82401 bbShardCfg82401.state bbShardCfg82401.center bbA6)

noncomputable def bbShardCfg82720 : BBFiniteCfg := ⟨1,false,[],[true,false]⟩

noncomputable def bbShardTable83021 : BBTable := (bbSet bbShardTable82401 bbShardCfg82401.state bbShardCfg82401.center bbA7)

noncomputable def bbShardCfg83021 : BBFiniteCfg := ⟨1,false,[true],[]⟩

noncomputable def bbShardTable83243 : BBTable := (bbSet bbShardTable68472 bbShardCfg68472.state bbShardCfg68472.center bbA10)

noncomputable def bbShardCfg83243 : BBFiniteCfg := ⟨2,true,[],[true]⟩

noncomputable def bbShardTable83245 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA1)

noncomputable def bbShardCfg83245 : BBFiniteCfg := ⟨0,true,[false],[]⟩

noncomputable def bbShardTable83390 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA2)

noncomputable def bbShardCfg83390 : BBFiniteCfg := ⟨0,true,[],[true,true]⟩

noncomputable def bbShardTable83679 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA3)

noncomputable def bbShardCfg83679 : BBFiniteCfg := ⟨0,true,[true],[]⟩

noncomputable def bbShardTable83956 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA4)

noncomputable def bbShardCfg83956 : BBFiniteCfg := ⟨1,false,[],[false,true]⟩

noncomputable def bbShardTable84137 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA5)

noncomputable def bbShardCfg84137 : BBFiniteCfg := ⟨1,true,[false],[]⟩

noncomputable def bbShardTable84282 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA6)

noncomputable def bbShardCfg84282 : BBFiniteCfg := ⟨1,false,[],[true,true]⟩

noncomputable def bbShardTable84667 : BBTable := (bbSet bbShardTable83243 bbShardCfg83243.state bbShardCfg83243.center bbA7)

noncomputable def bbShardCfg84667 : BBFiniteCfg := ⟨1,true,[true],[]⟩

lemma bbShardChecked68476 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable68476 bbShardCfg68476 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable68476 bbShardCfg68476 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked68984 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable68984 bbShardCfg68984 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable68984 bbShardCfg68984 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked69345 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable69345 bbShardCfg69345 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable69345 bbShardCfg69345 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked68473 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable68473 bbShardCfg68473 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable68473 bbShardCfg68473 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked68476
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked68984
  · exact bbShardChecked69345
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked69582 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable69582 bbShardCfg69582 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable69582 bbShardCfg69582 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked69896 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable69896 bbShardCfg69896 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable69896 bbShardCfg69896 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked70545 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable70545 bbShardCfg70545 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable70545 bbShardCfg70545 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked71002 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable71002 bbShardCfg71002 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable71002 bbShardCfg71002 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked71615 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable71615 bbShardCfg71615 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable71615 bbShardCfg71615 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked72084 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable72084 bbShardCfg72084 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable72084 bbShardCfg72084 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked72397 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable72397 bbShardCfg72397 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable72397 bbShardCfg72397 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked72650 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable72650 bbShardCfg72650 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable72650 bbShardCfg72650 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked72999 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable72999 bbShardCfg72999 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable72999 bbShardCfg72999 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked69579 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable69579 bbShardCfg69579 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable69579 bbShardCfg69579 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked69582
  · decide +kernel
  · exact bbShardChecked69896
  · exact bbShardChecked70545
  · exact bbShardChecked71002
  · exact bbShardChecked71615
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked72084
  · exact bbShardChecked72397
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked72650
  · exact bbShardChecked72999


lemma bbShardChecked73244 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable73244 bbShardCfg73244 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable73244 bbShardCfg73244 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked73908 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable73908 bbShardCfg73908 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable73908 bbShardCfg73908 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked74197 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable74197 bbShardCfg74197 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable74197 bbShardCfg74197 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked74608 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable74608 bbShardCfg74608 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable74608 bbShardCfg74608 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked73241 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable73241 bbShardCfg73241 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable73241 bbShardCfg73241 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked73244
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked73908
  · exact bbShardChecked74197
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA4 (by rfl)).trans ?_
    exact bbShardChecked74608
  · decide +kernel


lemma bbShardChecked74877 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable74877 bbShardCfg74877 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable74877 bbShardCfg74877 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked75385 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable75385 bbShardCfg75385 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable75385 bbShardCfg75385 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked75809 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable75809 bbShardCfg75809 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable75809 bbShardCfg75809 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked74874 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable74874 bbShardCfg74874 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable74874 bbShardCfg74874 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked74877
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked75385
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA5 (by rfl)).trans ?_
    exact bbShardChecked75809
  · decide +kernel


lemma bbShardChecked76041 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable76041 bbShardCfg76041 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable76041 bbShardCfg76041 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked76474 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable76474 bbShardCfg76474 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable76474 bbShardCfg76474 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked77135 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable77135 bbShardCfg77135 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable77135 bbShardCfg77135 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked77592 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable77592 bbShardCfg77592 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable77592 bbShardCfg77592 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked77978 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable77978 bbShardCfg77978 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable77978 bbShardCfg77978 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked78303 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable78303 bbShardCfg78303 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable78303 bbShardCfg78303 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked78568 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable78568 bbShardCfg78568 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable78568 bbShardCfg78568 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked78929 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable78929 bbShardCfg78929 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable78929 bbShardCfg78929 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked79230 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable79230 bbShardCfg79230 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable79230 bbShardCfg79230 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked79639 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable79639 bbShardCfg79639 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable79639 bbShardCfg79639 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked76039 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable76039 bbShardCfg76039 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable76039 bbShardCfg76039 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked76041
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    exact bbShardChecked76474
  · exact bbShardChecked77135
  · exact bbShardChecked77592
  · decide +kernel
  · exact bbShardChecked77978
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA7 (by rfl)).trans ?_
    exact bbShardChecked78303
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked78568
  · exact bbShardChecked78929
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA6 (by rfl)).trans ?_
    exact bbShardChecked79230
  · exact bbShardChecked79639


lemma bbShardChecked79989 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable79989 bbShardCfg79989 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable79989 bbShardCfg79989 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked80416 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable80416 bbShardCfg80416 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable80416 bbShardCfg80416 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked80950 : bbFiniteSearch bbVerifiedLeaf 17 bbShardTable80950 bbShardCfg80950 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 16 bbShardTable80950 bbShardCfg80950 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked80339 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable80339 bbShardCfg80339 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable80339 bbShardCfg80339 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked80416
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked80950
  · decide +kernel


lemma bbShardChecked81133 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable81133 bbShardCfg81133 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable81133 bbShardCfg81133 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked81327 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable81327 bbShardCfg81327 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable81327 bbShardCfg81327 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked81689 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable81689 bbShardCfg81689 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable81689 bbShardCfg81689 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked81907 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable81907 bbShardCfg81907 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable81907 bbShardCfg81907 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked79988 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable79988 bbShardCfg79988 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable79988 bbShardCfg79988 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked79989
  · decide +kernel
  · exact bbShardChecked80339
  · decide +kernel
  · exact bbShardChecked81133
  · decide +kernel
  · exact bbShardChecked81327
  · decide +kernel
  · exact bbShardChecked81689
  · decide +kernel
  · exact bbShardChecked81907
  · decide +kernel


lemma bbShardChecked82404 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable82404 bbShardCfg82404 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable82404 bbShardCfg82404 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked82720 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable82720 bbShardCfg82720 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable82720 bbShardCfg82720 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked83021 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable83021 bbShardCfg83021 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable83021 bbShardCfg83021 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked82401 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable82401 bbShardCfg82401 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable82401 bbShardCfg82401 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    exact bbShardChecked82404
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact bbShardChecked82720
  · exact bbShardChecked83021
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked83245 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable83245 bbShardCfg83245 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable83245 bbShardCfg83245 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked83390 : bbFiniteSearch bbVerifiedLeaf 16 bbShardTable83390 bbShardCfg83390 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 15 bbShardTable83390 bbShardCfg83390 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked83679 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable83679 bbShardCfg83679 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable83679 bbShardCfg83679 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked83956 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable83956 bbShardCfg83956 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable83956 bbShardCfg83956 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked84137 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable84137 bbShardCfg84137 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable84137 bbShardCfg84137 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked84282 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable84282 bbShardCfg84282 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable84282 bbShardCfg84282 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked84667 : bbFiniteSearch bbVerifiedLeaf 18 bbShardTable84667 bbShardCfg84667 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 17 bbShardTable84667 bbShardCfg84667 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked83243 : bbFiniteSearch bbVerifiedLeaf 19 bbShardTable83243 bbShardCfg83243 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 18 bbShardTable83243 bbShardCfg83243 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact bbShardChecked83245
  · refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA11 (by rfl)).trans ?_
    refine (bbFiniteAssigned bbVerifiedLeaf _ _ _ bbA2 (by rfl)).trans ?_
    exact bbShardChecked83390
  · exact bbShardChecked83679
  · exact bbShardChecked83956
  · exact bbShardChecked84137
  · exact bbShardChecked84282
  · exact bbShardChecked84667
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


lemma bbShardChecked68472 : bbFiniteSearch bbVerifiedLeaf 20 bbShardTable68472 bbShardCfg68472 = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 19 bbShardTable68472 bbShardCfg68472 (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbShardChecked68473
  · decide +kernel
  · exact bbShardChecked69579
  · decide +kernel
  · exact bbShardChecked73241
  · exact bbShardChecked74874
  · exact bbShardChecked76039
  · exact bbShardChecked79988
  · exact bbShardChecked82401
  · decide +kernel
  · exact bbShardChecked83243
  · decide +kernel

lemma bbFirstChecked11 : bbVerifiedFirst bbA11 = true := by
  simp only [bbVerifiedFirst]
  exact bbShardChecked68472

end OpenProofs.Lib.BBThree

end

end

section

/- The complete three-state search has only bounded halting or verified nonhalting leaves. -/
namespace OpenProofs.Lib.BBThree
open OpenProofs.Lib.BBNGram
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

lemma bbThreeFiniteSearchChecked :
    bbFiniteSearch bbVerifiedLeaf 21 bbEmpty ⟨0,false,[],[]⟩ = true := by
  refine (bbFiniteUnassigned bbVerifiedLeaf 20 bbEmpty ⟨0,false,[],[]⟩ (by rfl)).trans ?_
  apply List.all_eq_true.mpr
  intro action ha
  simp [bbActionListNamed] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [bbVerifiedFirst] using bbFirstChecked0
  · simpa only [bbVerifiedFirst] using bbFirstChecked1
  · simpa only [bbVerifiedFirst] using bbFirstChecked2
  · simpa only [bbVerifiedFirst] using bbFirstChecked3
  · simpa only [bbVerifiedFirst] using bbFirstChecked4
  · simpa only [bbVerifiedFirst] using bbFirstChecked5
  · simpa only [bbVerifiedFirst] using bbFirstChecked6
  · simpa only [bbVerifiedFirst] using bbFirstChecked7
  · simpa only [bbVerifiedFirst] using bbFirstChecked8
  · simpa only [bbVerifiedFirst] using bbFirstChecked9
  · simpa only [bbVerifiedFirst] using bbFirstChecked10
  · simpa only [bbVerifiedFirst] using bbFirstChecked11

lemma bbThreeSearchChecked :
    bbSearch bbVerifiedLeaf 21 bbEmpty (PConfig.blank (0 : Fin 3) false) = true :=
  (bbFiniteSearchEq bbVerifiedLeaf 21 bbEmpty ⟨0,false,[],[]⟩).symm.trans
    bbThreeFiniteSearchChecked

lemma bbThreeBoolUpper (M : Turing.BusyBeaver.Machine Bool (Fin 3))
    (hM : M.IsHalting) : M.haltingNumber ≤ 21 :=
  bbUpperOfSearch bbVerifiedLeafSound bbThreeSearchChecked M hM

end OpenProofs.Lib.BBThree

end

/-
# `BusyBeaver.BB_3`

Upstream: `BusyBeaver.BB_3`, FormalConjectures/Wikipedia/BusyBeaver.lean line 84.
Transport reduces arbitrary candidate types to Boolean symbols and three indexed states.
A lazy exhaustive search follows continuing transitions for at most twenty-one shifts;
all remaining branches have individually checked finite nonhalting certificates.
A separate execution projection connects those certificates to Mathlib's machine model,
including both immediate halting and a final write/move to the halting state.
A concrete twenty-one-shift machine attains the bound. The source generator and search
merely propose finite data; Lean checks the certificates, search coverage, and semantics.
-/

open Turing BusyBeaver
open BusyBeaver

namespace OpenProofs.BusyBeaver
open OpenProofs.Lib.BBThree

lemma bbThreeUpperBound : BB 3 ≤ 21 := by
  apply csSup_le
  · exact ⟨21, ⟨Bool, Fin 3, inferInstance, by decide, inferInstance,
      inferInstance, by decide, inferInstance, bbChampion, bbChampionHalting⟩,
      bbChampionNumber⟩
  · rintro N ⟨C, hC⟩
    obtain ⟨e, he⟩ := bbExists_pointed_equiv (α := C.Γ) (β := Bool)
      (C.Γ_card.trans (by decide))
    obtain ⟨f, hf⟩ := bbExists_pointed_equiv (α := C.Λ) (β := Fin 3)
      (C.Λ_card.trans (by decide))
    have := C.M_isHalting
    have hu := bbThreeBoolUpper (bbTransportMachine e f C.M)
      (bbTransport_isHalting e he f hf C.M)
    rw [bbTransport_haltingNumber e he f hf, hC] at hu
    exact_mod_cast hu

theorem BB_3 : BB 3 = 21 := by
  exact le_antisymm bbThreeUpperBound bbThreeLower

end OpenProofs.BusyBeaver
