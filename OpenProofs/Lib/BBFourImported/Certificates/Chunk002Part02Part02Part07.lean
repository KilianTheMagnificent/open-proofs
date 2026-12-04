import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A00
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A01
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A02
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A03
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A04
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A05
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A06
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A07
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A08
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A09
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A10
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A11
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A12
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A13
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A14
import OpenProofs.Lib.BBFourImported.Certificates.Leaf225A15

/-! Smaller proof units for the four-state coverage certificate.
Adapted from ProveIt commit 1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem fourthBranchA02A08_a03 : fourthBranchA02A08 a03 = true := by
  unfold fourthBranchA02A08
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · exact bb4AllCanonical4 bb4R05A02A08A03Fifth
      bb4R05A02A08A03Fifth_a00 bb4R05A02A08A03Fifth_a01 bb4R05A02A08A03Fifth_a02 bb4R05A02A08A03Fifth_a03
      bb4R05A02A08A03Fifth_a04 bb4R05A02A08A03Fifth_a05 bb4R05A02A08A03Fifth_a06 bb4R05A02A08A03Fifth_a07
      bb4R05A02A08A03Fifth_a08 bb4R05A02A08A03Fifth_a09 bb4R05A02A08A03Fifth_a10 bb4R05A02A08A03Fifth_a11
      bb4R05A02A08A03Fifth_a12 bb4R05A02A08A03Fifth_a13 bb4R05A02A08A03Fifth_a14 bb4R05A02A08A03Fifth_a15

end OpenProofs.Lib.BBFourImported.BB4.Certificates
