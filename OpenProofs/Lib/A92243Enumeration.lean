import OpenProofs.Lib.A92243Sieve
import OpenProofs.Lib.A92243Summary

namespace OpenProofs.Lib.A92243

def primeSegment92243 (base w : ℕ) := (List.range w).filterMap fun j =>
  if base+j < limit ∧ (2*(base+j)+1).Prime then some (2*(base+j)+1) else none

theorem mask_list (base w : ℕ) : oddList w base (primeMask base w) = primeSegment92243 base w := by
  apply List.filterMap_congr
  intro j hj
  simp only [primeMask_bit, List.mem_range.mp hj, true_and]

theorem segment_add (base u v : ℕ) :
    primeSegment92243 base (u+v) = primeSegment92243 base u ++ primeSegment92243 (base+u) v := by
  simp [primeSegment92243, List.range_add, List.filterMap_map, Nat.add_assoc]

theorem tally_spec (b : ℕ) :
    tally b = summary (2 :: primeSegment92243 0 (65536*b)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (List.range (b+1)).foldl _ _ = _
    rw [List.range_succ, List.foldl_append]
    change merge (tally b) (slice b) = _
    rw [ih, slice, evalChunk_spec]
    change merge _ (summary (oddList 65536 (65536*b) (primeMask (65536*b) 65536))) = _
    rw [mask_list, ← summary_append, Nat.mul_succ, segment_add]
    simp

private theorem segment_cut (extra : ℕ) : primeSegment92243 limit extra = [] := by
  simp [primeSegment92243]

private theorem whole_segment (k : ℕ) (hk : k+2 ≤ limit) :
    2 :: primeSegment92243 0 (k+2) = (List.range (2*(k+2))).filter Nat.Prime := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hbound : k+2 < limit := by omega
    have h := ih (by omega)
    rw [show k+1+2 = (k+2)+1 by omega, segment_add]
    rw [show 2*(k+2+1) = 2*(k+2)+1+1 by omega, List.range_succ, List.range_succ]
    have hnp : ¬ (2*(k+2)).Prime := Nat.not_prime_mul (by decide) (by omega)
    have hseg : primeSegment92243 (k+2) 1 =
        (if (2*(k+2)+1).Prime then [2*(k+2)+1] else []) := by
      by_cases hp : (2*(k+2)+1).Prime <;> simp [primeSegment92243,hbound,hp]
    simp only [zero_add, hseg, List.filter_append]
    rw [← List.cons_append, h]
    by_cases hp : (2*(k+2)+1).Prime <;> simp [hnp,hp]

noncomputable def primePrefix (n : ℕ) := (List.range n).map (Nat.nth Nat.Prime)

private theorem enumerate (m : ℕ) :
    (List.range m).filter Nat.Prime = primePrefix (Nat.count Nat.Prime m) := by
  induction m with
  | zero => simp [primePrefix]
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih, Nat.count_succ]
    by_cases hp : m.Prime
    · simp [hp, primePrefix, List.range_succ, Nat.nth_count hp]
    · simp [hp]

theorem tally_prefix : tally 28 = summary (primePrefix (Nat.count Nat.Prime (2*limit))) := by
  rw [tally_spec]
  have hw : 65536*28 = limit + 1717 := by decide
  rw [hw, segment_add, Nat.zero_add, segment_cut, List.append_nil]
  have h := whole_segment (limit-2) (by decide)
  rw [show limit-2+2=limit by decide] at h
  rw [h, enumerate]

end OpenProofs.Lib.A92243
