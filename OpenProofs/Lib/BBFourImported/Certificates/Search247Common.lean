import OpenProofs.Lib.BBFourImported.Certificates.Leaf225Common

/-! Smaller proof units for the four-state coverage certificate.
Adapted from ProveIt commit 1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

noncomputable def bb4LegacySplit247 (action : GoAction) : Bool :=
  TNF.checkFrom leaf 97 (TNF.grow 4 action)
    ((((((PTable.empty.set (0 : Fin 4) false a05).set (1 : Fin 4) false a02).set (2 : Fin 4) false a08).set (1 : Fin 4) true a03).set (3 : Fin 4) false a12).set (0 : Fin 4) true action)
    (stepGo ({ state := some (0 : Fin 4), head := -1, tape := [0, -1] } : Config 4) action)

end OpenProofs.Lib.BBFourImported.BB4.Certificates
