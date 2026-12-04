import OpenProofs.Lib.A92243Score
import OpenProofs.Lib.A92243Value

/-! At index 261150, the count of increases exceeds the count of decreases by one. -/

namespace OpenProofs.OeisA92243

open OpenProofs.Lib.A92243

theorem witness_score : _root_.OeisA92243.a 261150 = 1 := by
  have h := tally_prefix.symm.trans tally_value
  have hc := congrArg size h
  rw [size_summary] at hc
  change (List.map _ (List.range _)).length = 261151 at hc
  simp only [List.length_map, List.length_range] at hc
  rw [hc] at h
  obtain ⟨x, y, hs, hscore⟩ := primePrefix_score 261149
  rw [h] at hs
  obtain ⟨_, _, _, _, _, hx, hy⟩ := GapSum.many.inj hs
  rw [← hx, ← hy] at hscore
  exact hscore.symm.trans (by decide)

theorem conjecture1 : type_of% @_root_.OeisA92243.conjecture1 := by
  exact ⟨261150, by decide, by rw [witness_score]; decide⟩

end OpenProofs.OeisA92243
