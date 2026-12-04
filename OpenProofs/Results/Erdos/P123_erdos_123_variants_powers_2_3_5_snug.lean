import OpenProofs.Lib.Erdos123InitialInterval

/-! Snug sums of powers of two, three and five. -/

namespace OpenProofs.Erdos123

theorem erdos_123.variants.powers_2_3_5_snug :
    type_of% @_root_.Erdos123.erdos_123.variants.powers_2_3_5_snug := by
  exact OpenProofs.Lib.Erdos123Snug.of_baseIntervals OpenProofs.Lib.Erdos123Snug.initial_intervals

end OpenProofs.Erdos123
