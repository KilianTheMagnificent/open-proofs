import OpenProofs.Lib.A92243Engine

namespace OpenProofs.Lib.A92243

theorem merge_assoc (a b c : GapSum) : merge (merge a b) c = merge a (merge b c) := by
  cases a <;> cases b <;> cases c <;> simp [merge, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def summary (l : List ℕ) := l.foldr (fun p s => merge (.single p) s) .empty

theorem summary_append (l r : List ℕ) :
    summary (l ++ r) = merge (summary l) (summary r) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change merge (.single p) (summary (l ++ r)) = merge (merge (.single p) (summary l)) (summary r)
    rw [ih, merge_assoc]

def size : GapSum → ℕ
  | .empty => 0
  | .single _ => 1
  | .many c _ _ _ _ _ _ => c

theorem size_merge (a b : GapSum) : size (merge a b) = size a + size b := by
  cases a <;> cases b <;> simp [merge, size]

theorem size_summary (l : List ℕ) : size (summary l) = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change size (merge (.single p) (summary l)) = l.length + 1
    rw [size_merge, ih]; simp [size, Nat.add_comm]

def oddList (w base mask : ℕ) := (List.range w).filterMap fun j =>
  if mask.testBit j then some (2*(base+j)+1) else none

private theorem oddList_zero (w base : ℕ) : oddList w base 0 = [] := by
  simp [oddList]

private theorem oddList_split (w base m : ℕ) :
    oddList (w+w) base m = oddList w base (m &&& ((1 <<< w)-1)) ++
      oddList w (base+w) (m >>> w) := by
  simp only [oddList, List.range_add, List.filterMap_append, List.filterMap_map]
  congr 1
  · apply List.filterMap_congr
    intro j hj
    have h := List.mem_range.mp hj
    simp [Nat.one_shiftLeft, h]
  · simp [Nat.add_assoc]

theorem evalChunk_spec (d base mask : ℕ) :
    evalChunk d base mask = summary (oddList (1 <<< d) base mask) := by
  induction d generalizing base mask with
  | zero =>
    cases h : mask.testBit 0 <;> simp_all [evalChunk, oddList, summary, merge, Nat.testBit_zero]
  | succ d ih =>
    have hw : 1 <<< (d+1) = (1 <<< d)+(1 <<< d) := by simp [Nat.one_shiftLeft, pow_succ]; omega
    change (if mask = 0 then _ else merge _ _) = _
    by_cases hm : mask = 0
    · simp [hm, oddList_zero, summary]
    · rw [if_neg hm, hw, oddList_split, summary_append, ← ih, ← ih]; rfl

end OpenProofs.Lib.A92243
