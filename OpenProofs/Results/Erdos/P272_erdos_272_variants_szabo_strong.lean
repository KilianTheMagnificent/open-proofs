import OpenProofs.Lib.Erdos272Main

/-! The szabo_strong variant of Erdős problem 272. -/

open Filter Asymptotics Erdos272

namespace OpenProofs.Erdos272

theorem erdos_272.variants.szabo_strong :
    (fun N ↦ (maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  exact OpenProofs.Lib.Erdos272Final.uniformSzabo272

end OpenProofs.Erdos272
