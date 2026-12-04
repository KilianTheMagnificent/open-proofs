import OpenProofs.Lib.A92243Engine

/-! Each local prime-gap tally is computed by reduction and certified by reflexivity. -/

namespace OpenProofs.Lib.A92243

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def sliceCert7 : {s : GapSum // s = slice 7} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert8 : {s : GapSum // s = slice 8} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert9 : {s : GapSum // s = slice 9} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert10 : {s : GapSum // s = slice 10} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert11 : {s : GapSum // s = slice 11} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert12 : {s : GapSum // s = slice 12} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert13 : {s : GapSum // s = slice 13} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

end OpenProofs.Lib.A92243
