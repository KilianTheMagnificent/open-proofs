import OpenProofs.Lib.OrdinaryLineCounting

/-!
Counting criterion for the Csima-Sawyer bound. The geometric attachment
properties remain explicit hypotheses. The argument follows Lenchner (2007),
Theorem 11, https://dominoweb.draco.res.ibm.com/reports/rc24181.pdf.
-/
namespace OpenProofs.Lib.OrdinaryLineCounting
open Finset EuclideanGeometry
open scoped Classical

lemma ol_csima_from_rank (s : Finset ℝ²) (rank : ℝ² → ℕ)
    (hindex : ∀ p ∈ s, ol_order s p ≠ 2 → 3 ≤ ol_order s p + rank p)
    (hrank : (∑ p ∈ s, rank p) ≤ 4 * (ordinaryLines s).card)
    (hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      ol_order s p = 2 → rank p = 0 → ol_order s q = 2 → rank q = 0 →
        line[ℝ, p, q] ∉ ordinaryLines s) : 6 * s.card ≤ 13 * (ordinaryLines s).card := by
  classical
  let B := s.filter (fun p => ol_order s p = 2 ∧ rank p = 0)
  have hbad : ∀ L ∈ ordinaryLines s, (B.filter (fun p => p ∈ L)).card ≤ 1 := by
    intro L hL
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    have hpB := mem_filter.mp (mem_filter.mp hp).1
    have hqB := mem_filter.mp (mem_filter.mp hq).1
    have he := ol_eq (ol_ordinary.mp hL).1 (mem_filter.mp hp).2 (mem_filter.mp hq).2 hpq
    exact hsep p hpB.1 q hqB.1 hpq hpB.2.1 hpB.2.2 hqB.2.1 hqB.2.2 (he ▸ hL)
  have hb : 2 * B.card ≤ (ordinaryLines s).card := by
    have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := B) (t := ordinaryLines s) (fun p L => p ∈ L)
    change (∑ p ∈ B, ol_order s p) = ∑ L ∈ ordinaryLines s, (B.filter (fun p => p ∈ L)).card at he
    calc
      _ = ∑ p ∈ B, ol_order s p := by
        calc
          _ = ∑ _p ∈ B, 2 := by simp [Nat.mul_comm]
          _ = _ := sum_congr rfl (fun p hp => (mem_filter.mp hp).2.1.symm)
      _ = _ := he
      _ ≤ ∑ _L ∈ ordinaryLines s, 1 := sum_le_sum hbad
      _ = _ := by simp
  have hp : ∀ p ∈ s, 3 ≤ ol_order s p + rank p +
      (if ol_order s p = 2 ∧ rank p = 0 then 1 else 0) := by
    intro p hp
    by_cases ho : ol_order s p = 2
    · by_cases hr : rank p = 0
      · simp [ho, hr]
      · simp only [ho, hr, and_false, if_false, add_zero]
        omega
    · have hi := hindex p hp ho
      simpa only [ho, false_and, if_false, add_zero] using hi
  have hs : 3 * s.card ≤ (∑ p ∈ s, ol_order s p) + (∑ p ∈ s, rank p) + B.card := by
    calc
      _ = ∑ _p ∈ s, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ s, (ol_order s p + rank p +
          (if ol_order s p = 2 ∧ rank p = 0 then 1 else 0)) := sum_le_sum hp
      _ = _ := by simp [sum_add_distrib, B]
  rw [ol_order_sum] at hs
  omega

end OpenProofs.Lib.OrdinaryLineCounting
