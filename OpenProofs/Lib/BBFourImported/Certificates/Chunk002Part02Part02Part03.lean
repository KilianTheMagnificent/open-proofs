import OpenProofs.Lib.BBFourImported.Certificates.Chunk000
import OpenProofs.Lib.BBFourImported.Reduction

/-! Packed certificate sources from ProveIt commit
1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

section

/- Source: BusyBeaver.BB4.Certificates.R05.A02.A08.Common -/
namespace OpenProofs.Lib.BBFourImported.BB4.Certificates
noncomputable def thirdTableA02A08 : PTable :=
  (((PTable.empty.set (0 : Fin 4) false a05).set a05.next false a02).set
    a02.next false a08)
noncomputable def beforeFourthA02A08 : Config 4 :=
  stepGo (stepGo (stepGo (stepGo (initial 4) a05) a02) a08) a05
noncomputable def fourthBranchA02A08 (fourth : GoAction) : Bool :=
  TNF.checkFrom leaf 102
    (TNF.grow
      (TNF.grow (TNF.grow (TNF.grow 1 a05) a02) a08)
      fourth)
    (thirdTableA02A08.set a05.next true fourth)
    (stepGo beforeFourthA02A08 fourth)
end OpenProofs.Lib.BBFourImported.BB4.Certificates

end
