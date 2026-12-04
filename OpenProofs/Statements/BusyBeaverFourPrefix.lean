import FormalConjectures.Wikipedia.BusyBeaver

/-! A time bound for machines with four specified transitions. -/

namespace OpenProofs.Statements.BusyBeaverFourPrefix

theorem bound (machine : Turing.BusyBeaver.Machine Bool (Fin 4))
    (h0 : machine 0 false = some (some 1, ⟨false, .right⟩))
    (h1 : machine 1 false = some (some 2, ⟨false, .left⟩))
    (h2 : machine 2 false = some (some 0, ⟨true, .left⟩))
    (h3 : machine 1 true = some (some 3, ⟨false, .left⟩))
    (hHalts : machine.IsHalting) : machine.haltingNumber ≤ 107 := by
  sorry

end OpenProofs.Statements.BusyBeaverFourPrefix
