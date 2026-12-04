import OpenProofs.Lib.Erdos272Quadratic

/-! The isBigO_sq variant of Erdős problem 272. -/

open Filter Asymptotics Erdos272

namespace OpenProofs.Erdos272

theorem erdos_272.variants.isBigO_sq :
    (fun N ↦ (maxArithInterCard N : ℝ)) =O[atTop] fun N ↦ (N : ℝ) ^ 2 := by
  exact OpenProofs.Lib.Erdos272Quadratic.quadraticMaximum272

end OpenProofs.Erdos272
