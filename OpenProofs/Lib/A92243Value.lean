import OpenProofs.Lib.A92243Block0
import OpenProofs.Lib.A92243Block1
import OpenProofs.Lib.A92243Block2
import OpenProofs.Lib.A92243Block3

/-! Combine the 28 independently checked slices in their original order. -/

namespace OpenProofs.Lib.A92243

private theorem tally_succ92243 (b : ℕ) : tally (b+1) = merge (tally b) (slice b) := by
  simp [tally, List.range_succ]

private def extendTally92243 {b : ℕ} (prev : {s : GapSum // tally b = s})
    (part : {s : GapSum // s = slice b}) : {s : GapSum // tally (b+1) = s} :=
  ⟨merge prev.val part.val, (tally_succ92243 b).trans (congrArg₂ merge prev.property part.property.symm)⟩

theorem tally_value :
    tally 28 = .many 261151 2 3 3666539 3666581 126044 126043 := by
  let t0 : {s : GapSum // tally 0 = s} := ⟨.single 2, rfl⟩
  let t1 := extendTally92243 t0 sliceCert0
  let t2 := extendTally92243 t1 sliceCert1
  let t3 := extendTally92243 t2 sliceCert2
  let t4 := extendTally92243 t3 sliceCert3
  let t5 := extendTally92243 t4 sliceCert4
  let t6 := extendTally92243 t5 sliceCert5
  let t7 := extendTally92243 t6 sliceCert6
  let t8 := extendTally92243 t7 sliceCert7
  let t9 := extendTally92243 t8 sliceCert8
  let t10 := extendTally92243 t9 sliceCert9
  let t11 := extendTally92243 t10 sliceCert10
  let t12 := extendTally92243 t11 sliceCert11
  let t13 := extendTally92243 t12 sliceCert12
  let t14 := extendTally92243 t13 sliceCert13
  let t15 := extendTally92243 t14 sliceCert14
  let t16 := extendTally92243 t15 sliceCert15
  let t17 := extendTally92243 t16 sliceCert16
  let t18 := extendTally92243 t17 sliceCert17
  let t19 := extendTally92243 t18 sliceCert18
  let t20 := extendTally92243 t19 sliceCert19
  let t21 := extendTally92243 t20 sliceCert20
  let t22 := extendTally92243 t21 sliceCert21
  let t23 := extendTally92243 t22 sliceCert22
  let t24 := extendTally92243 t23 sliceCert23
  let t25 := extendTally92243 t24 sliceCert24
  let t26 := extendTally92243 t25 sliceCert25
  let t27 := extendTally92243 t26 sliceCert26
  let t28 := extendTally92243 t27 sliceCert27
  exact t28.property.trans (by rfl)

end OpenProofs.Lib.A92243
