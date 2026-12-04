import OpenProofs.Lib.BBFourImported.Certificates.Chunk002Part02Part02Part03
import OpenProofs.Lib.BBFourImported.Reduction

/-! Smaller proof units for the four-state coverage certificate.
Adapted from ProveIt commit 1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def bb4R05A02A08A03Fifth (action : GoAction) : Bool :=
  TNF.checkFrom leaf 101 (TNF.grow 4 action)
    ((thirdTableA02A08.set a05.next true a03).set a03.next false action)
    (stepGo (stepGo beforeFourthA02A08 a03) action)


end OpenProofs.Lib.BBFourImported.BB4.Certificates
