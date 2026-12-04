import OpenProofs.Lib.BBFourImported.BB4.Certificates.R05.A14.Guided.HistoryInvariantA00
import OpenProofs.Lib.BBFourImported.BB4.Certificates.R05.A14.Guided.HistoryInvariantA09

/-! Adapted from VladimirReshetnikov/ProveIt, commit
1e262d7dfd52b7303b313c10d9504d46c1a60768.
Copyright 2026 ProveIt Contributors. Licensed under MIT-0.
Source: BusyBeaver/BB4/Certificates/R05/A14/Guided/HistoryInvariant.lean. -/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/- A single guided-search leaf covering the two bespoke R05/A14 invariants. -/



namespace OpenProofs.Lib.BBFourImported.BB4.Certificates.R05A14HistoryInvariant

noncomputable def leaf (table : PTable) (cfg : Config 4) : Bool :=
  R05A14HistoryInvariantA00.leaf table cfg ||
    R05A14HistoryInvariantA09.leaf table cfg

theorem leaf_sound : LeafSound leaf := by
  intro table cfg machine hAgree hCheck steps
  rcases Bool.or_eq_true_iff.mp hCheck with hA00 | hA09
  · exact R05A14HistoryInvariantA00.leaf_sound table cfg machine
      hAgree hA00 steps
  · exact R05A14HistoryInvariantA09.leaf_sound table cfg machine
      hAgree hA09 steps

end OpenProofs.Lib.BBFourImported.BB4.Certificates.R05A14HistoryInvariant
