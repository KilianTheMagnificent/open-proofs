import OpenProofs.Lib.BBFourImported.LegacyBound

/-! A checked time bound for four-state machines sharing a fixed prefix. -/

namespace OpenProofs.BusyBeaver

theorem BB_4_prefix (machine : Turing.BusyBeaver.Machine Bool (Fin 4))
    (h0 : machine 0 false = some (some 1, ⟨false, .right⟩))
    (h1 : machine 1 false = some (some 2, ⟨false, .left⟩))
    (h2 : machine 2 false = some (some 0, ⟨true, .left⟩))
    (h3 : machine 1 true = some (some 3, ⟨false, .left⟩))
    (hHalts : machine.IsHalting) : machine.haltingNumber ≤ 107 := by
  exact OpenProofs.Lib.BBFourImported.bb4PrefixMathlibTime machine h0 h1 h2 h3 hHalts

end OpenProofs.BusyBeaver
