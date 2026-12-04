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

theorem bb4R05A02A08A03Fifth_a03 : bb4R05A02A08A03Fifth a03 = true := by decide +kernel

end OpenProofs.Lib.BBFourImported.BB4.Certificates
