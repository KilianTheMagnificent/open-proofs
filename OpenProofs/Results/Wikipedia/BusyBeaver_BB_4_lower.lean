import OpenProofs.Lib.BBFourChampion

/-! A concrete four-state machine attains one hundred and seven shifts. -/

namespace OpenProofs.BusyBeaver

theorem bbFour_lower_107 : 107 ≤ _root_.BusyBeaver.BB 4 :=
  OpenProofs.Lib.BBFour.bbFourLower

end OpenProofs.BusyBeaver
