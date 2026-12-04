import OpenProofs.Lib.A92243Engine

/-! Each local prime-gap tally is computed by reduction and certified by reflexivity. -/

namespace OpenProofs.Lib.A92243

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def sliceCert14 : {s : GapSum // s = slice 14} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert15 : {s : GapSum // s = slice 15} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert16 : {s : GapSum // s = slice 16} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert17 : {s : GapSum // s = slice 17} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert18 : {s : GapSum // s = slice 18} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert19 : {s : GapSum // s = slice 19} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert20 : {s : GapSum // s = slice 20} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

end OpenProofs.Lib.A92243
