import FormalConjectures.Wikipedia.PierceBirkhoff

namespace OpenProofs.Statements.PierceBirkhoffNeg

/-- Disproof statement: `PierceBirkhoff.pierce_birkhoff_conjecture` is false. -/
theorem pierce_birkhoff_conjecture_false :
    ¬ (type_of% @PierceBirkhoff.pierce_birkhoff_conjecture) := by
  sorry

end OpenProofs.Statements.PierceBirkhoffNeg
