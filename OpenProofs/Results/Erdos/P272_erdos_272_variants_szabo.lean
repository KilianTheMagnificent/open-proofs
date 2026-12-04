import OpenProofs.Lib.Erdos272Corollaries
import OpenProofs.Lib.Erdos272Main

/-! The szabo variant of Erdős problem 272. -/

open Filter Asymptotics Erdos272

namespace OpenProofs.Erdos272

theorem erdos_272.variants.szabo :
    (fun N ↦ (maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop]
      fun N : ℕ ↦ N ^ ((5 : ℝ) /  3) * (Real.log N) ^ 3 := by
  exact OpenProofs.Lib.Erdos272Corollaries.szaboOfStrong272 maxArithInterCard
    OpenProofs.Lib.Erdos272Final.uniformSzabo272

end OpenProofs.Erdos272
