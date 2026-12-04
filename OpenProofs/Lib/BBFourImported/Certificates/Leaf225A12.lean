import OpenProofs.Lib.BBFourImported.Certificates.Search247A00
import OpenProofs.Lib.BBFourImported.Certificates.Search247A01
import OpenProofs.Lib.BBFourImported.Certificates.Search247A02
import OpenProofs.Lib.BBFourImported.Certificates.Search247A03
import OpenProofs.Lib.BBFourImported.Certificates.Search247A04
import OpenProofs.Lib.BBFourImported.Certificates.Search247A05
import OpenProofs.Lib.BBFourImported.Certificates.Search247A06
import OpenProofs.Lib.BBFourImported.Certificates.Search247A07
import OpenProofs.Lib.BBFourImported.Certificates.Search247A08
import OpenProofs.Lib.BBFourImported.Certificates.Search247A09
import OpenProofs.Lib.BBFourImported.Certificates.Search247A10
import OpenProofs.Lib.BBFourImported.Certificates.Search247A11
import OpenProofs.Lib.BBFourImported.Certificates.Search247A12
import OpenProofs.Lib.BBFourImported.Certificates.Search247A13
import OpenProofs.Lib.BBFourImported.Certificates.Search247A14
import OpenProofs.Lib.BBFourImported.Certificates.Search247A15

/-! Smaller proof units for the four-state coverage certificate.
Adapted from ProveIt commit 1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace OpenProofs.Lib.BBFourImported.BB4.Certificates

theorem bb4R05A02A08A03Fifth_a12 : bb4R05A02A08A03Fifth a12 = true := by
  unfold bb4R05A02A08A03Fifth
  refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_
  refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_
  refine Eq.trans (TNF.bb4SearchKnown rfl rfl) ?_
  refine Eq.trans (TNF.bb4SearchFresh rfl rfl) ?_
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · exact bb4AllCanonical4 bb4LegacySplit247
      bb4LegacySplit247_a00 bb4LegacySplit247_a01 bb4LegacySplit247_a02 bb4LegacySplit247_a03
      bb4LegacySplit247_a04 bb4LegacySplit247_a05 bb4LegacySplit247_a06 bb4LegacySplit247_a07
      bb4LegacySplit247_a08 bb4LegacySplit247_a09 bb4LegacySplit247_a10 bb4LegacySplit247_a11
      bb4LegacySplit247_a12 bb4LegacySplit247_a13 bb4LegacySplit247_a14 bb4LegacySplit247_a15

end OpenProofs.Lib.BBFourImported.BB4.Certificates
