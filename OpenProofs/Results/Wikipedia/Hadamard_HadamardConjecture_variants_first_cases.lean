import OpenProofs.Lib.HadamardCases

/-! The Hadamard constant exceeds every realized order through 668. -/

theorem OpenProofs.Hadamard.HadamardConjecture.variants.first_cases : 668 ≤ _root_.Hadamard.hadamardConstant := by
  exact le_of_lt (OpenProofs.Lib.Hadamard.strict_of_cases OpenProofs.Lib.Hadamard.through_167)
