import OpenProofs.Lib.HadamardCases

/-! The Hadamard constant exceeds every realized order through 668. -/

theorem OpenProofs.Hadamard.HadamardConjecture.variants.«167» : 668 < _root_.Hadamard.hadamardConstant := by
  exact OpenProofs.Lib.Hadamard.strict_of_cases OpenProofs.Lib.Hadamard.through_167
