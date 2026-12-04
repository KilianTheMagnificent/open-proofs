import OpenProofs.Lib.A92243Engine

/-! Each local prime-gap tally is computed by reduction and certified by reflexivity. -/

namespace OpenProofs.Lib.A92243

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def sliceCert21 : {s : GapSum // s = slice 21} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert22 : {s : GapSum // s = slice 22} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert23 : {s : GapSum // s = slice 23} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert24 : {s : GapSum // s = slice 24} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert25 : {s : GapSum // s = slice 25} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert26 : {s : GapSum // s = slice 26} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

def sliceCert27 : {s : GapSum // s = slice 27} := by
  refine ⟨?_, ?_⟩
  swap
  reduce
  rfl

end OpenProofs.Lib.A92243
