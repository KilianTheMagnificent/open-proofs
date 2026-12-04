import FormalConjectures.ErdosProblems.«264»
import OpenProofs.Lib.IntervalChoiceSeries

/-! Five positive shifts give an interval of dyadic reciprocal sums.
The interval construction follows the argument of Kovac, Section 4 of
https://arxiv.org/html/2406.17593v2, with an exact adjacent-gap comparison. -/
namespace OpenProofs.Lib.IntervalChoiceSeries
open Filter Finset
open scoped Topology

noncomputable def ic_dyadicTerm (n k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ n + k + 1)
noncomputable def ic_dyadicTail (k n : ℕ) : ℝ := ∑' j, ic_dyadicTerm (j + n) k

lemma ic_dyadic_pos (n k : ℕ) : 0 < ic_dyadicTerm n k := by
  unfold ic_dyadicTerm
  positivity

lemma ic_dyadic_bound (n k : ℕ) : ic_dyadicTerm n k ≤ (1 / 2 : ℝ) ^ n := by
  unfold ic_dyadicTerm
  calc
    _ ≤ 1 / (2 : ℝ) ^ n := one_div_le_one_div_of_le (by positivity) (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    _ = _ := by simp

lemma ic_dyadic_summable (k : ℕ) : Summable (fun n => ic_dyadicTerm n k) :=
  Summable.of_nonneg_of_le (fun n => (ic_dyadic_pos n k).le)
    (fun n => ic_dyadic_bound n k) (summable_geometric_of_norm_lt_one (by norm_num))

lemma ic_dyadic_mono (n k l : ℕ) (hkl : k ≤ l) : ic_dyadicTerm n l ≤ ic_dyadicTerm n k := by
  unfold ic_dyadicTerm
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show (2 : ℝ) ^ n + k + 1 ≤ (2 : ℝ) ^ n + l + 1 by gcongr)

lemma ic_dyadic_tail_nonneg (k n : ℕ) : 0 ≤ ic_dyadicTail k n :=
  tsum_nonneg (fun j => (ic_dyadic_pos (j + n) k).le)

lemma ic_dyadic_tail_step (k n : ℕ) :
    ic_dyadicTail k n = ic_dyadicTerm n k + ic_dyadicTail k (n + 1) := by
  have h := ((summable_nat_add_iff n).mpr (ic_dyadic_summable k)).tsum_eq_zero_add
  simpa only [ic_dyadicTail, zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

lemma ic_dyadic_tail_order (n : ℕ) : ic_dyadicTail 4 n ≤ ic_dyadicTail 0 n := by
  apply Summable.tsum_le_tsum (fun j => ic_dyadic_mono (j + n) 0 4 (by omega))
    ((summable_nat_add_iff n).mpr (ic_dyadic_summable 4))
    ((summable_nat_add_iff n).mpr (ic_dyadic_summable 0))

lemma ic_dyadic_tail_strict : ic_dyadicTail 4 0 < ic_dyadicTail 0 0 := by
  change (∑' j, ic_dyadicTerm j 4) < ∑' j, ic_dyadicTerm j 0
  have hi : ic_dyadicTerm 0 4 < ic_dyadicTerm 0 0 := by norm_num [ic_dyadicTerm]
  exact Summable.tsum_lt_tsum (fun j => ic_dyadic_mono j 0 4 (by omega)) hi
    (ic_dyadic_summable 4) (ic_dyadic_summable 0)

lemma ic_dyadic_gap (n k : ℕ) :
    ic_dyadicTerm n k - ic_dyadicTerm n (k + 1) ≤
      ic_dyadicTerm (n + 1) 0 - ic_dyadicTerm (n + 1) 4 := by
  unfold ic_dyadicTerm
  simp only [pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, add_zero]
  have ha : 0 < (2 : ℝ) ^ n := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc
    _ = 1 / (((2 : ℝ) ^ n + k + 1) * ((2 : ℝ) ^ n + k + 2)) := by
      field_simp
      ring
    _ ≤ 4 / (((2 : ℝ) ^ n * 2 + 1) * ((2 : ℝ) ^ n * 2 + 5)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg ha.le hk]
    _ = _ := by
      field_simp
      ring

lemma ic_dyadic_tail_gap (n k : ℕ) :
    ic_dyadicTerm n k - ic_dyadicTerm n (k + 1) ≤
      ic_dyadicTail 0 (n + 1) - ic_dyadicTail 4 (n + 1) := by
  have hg := ic_dyadic_gap n k
  have ht := ic_dyadic_tail_order (n + 1 + 1)
  rw [ic_dyadic_tail_step 0 (n + 1), ic_dyadic_tail_step 4 (n + 1)]
  linarith

lemma ic_dyadic_interval (x : ℝ)
    (hx : ic_dyadicTail 4 0 ≤ x ∧ x ≤ ic_dyadicTail 0 0) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ 4) ∧ HasSum (fun n => ic_dyadicTerm n (d n)) x := by
  apply ic_series_interval 4 ic_dyadicTerm (ic_dyadicTail 4) (ic_dyadicTail 0)
    (ic_dyadic_tail_nonneg 4) (tendsto_sum_nat_add (fun n => ic_dyadicTerm n 0))
    (fun n k _ => (ic_dyadic_pos n k).le) (ic_dyadic_tail_step 4) (ic_dyadic_tail_step 0)
    (fun n k _ => ic_dyadic_tail_gap n k) x hx

lemma ic_dyadic_not_irrationality : ¬ Erdos264.IsIrrationalitySequence (2 ^ ·) := by
  obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn ic_dyadic_tail_strict
  obtain ⟨d, hd, hs⟩ := ic_dyadic_interval (q : ℝ) ⟨hqL.le, hqU.le⟩
  let b : ℕ → ℤ := fun n => (d n : ℤ) + 1
  have hbpos (n : ℕ) : 0 < b n := by dsimp [b]; omega
  have hbup : BddAbove (Set.range b) := by
    refine ⟨5, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [b]
    have h := hd n
    omega
  have hblo : BddBelow (Set.range b) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := hbpos n
    omega
  have hden : 0 ∉ Set.range (fun n => ((2 ^ n : ℕ) : ℤ) + b n) := by
    rintro ⟨n, hn⟩
    change ((2 ^ n : ℕ) : ℤ) + b n = 0 at hn
    have hpow : (0 : ℤ) < (2 ^ n : ℕ) := by positivity
    have h := hbpos n
    omega
  have hbne : 0 ∉ Set.range b := by
    rintro ⟨n, hn⟩
    have h := hbpos n
    omega
  intro h
  have hirr := h b hbup hblo hden hbne
  have heq : (∑' n, (1 : ℝ) / (((2 ^ n : ℕ) : ℤ) + b n)) = (q : ℝ) := by
    calc
      _ = ∑' n, ic_dyadicTerm n (d n) := by
        apply tsum_congr
        intro n
        simp [b, ic_dyadicTerm, add_assoc]
      _ = _ := hs.tsum_eq
  rw [heq] at hirr
  exact q.not_irrational hirr

end OpenProofs.Lib.IntervalChoiceSeries
