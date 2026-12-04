import OpenProofs.Lib.A92243Engine

/-! Each local prime-gap tally is computed by reduction and certified by reflexivity. -/

namespace OpenProofs.Lib.A92243

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def sliceCert0 : {s : GapSum // s = slice 0} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert1 : {s : GapSum // s = slice 1} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert2 : {s : GapSum // s = slice 2} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert3 : {s : GapSum // s = slice 3} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert4 : {s : GapSum // s = slice 4} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert5 : {s : GapSum // s = slice 5} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert6 : {s : GapSum // s = slice 6} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

end OpenProofs.Lib.A92243
