import FormalConjectures.ErdosProblems.«394»
import OpenProofs.Lib.P394Imported.FirstQuestionBundle

/-! Original transfer from the licensed prime reciprocal block bound to the divisor-witness sum. -/

open Nat Finset Filter Asymptotics

namespace OpenProofs.Lib.PrimeWitnessLower

private noncomputable def pl_sum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (_root_.Erdos394.t 2 n : ℝ)

private theorem pl_prime {p : ℕ} (hp : p.Prime) :
    _root_.Erdos394.t 2 p = p - 1 := by
  refine _root_.Erdos394.t_eq_of (by have := hp.two_le; omega) ?_ ?_
  · have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    simp [Finset.prod_range_succ, he]
  · intro m hm hmpos hd
    have hm' : m < p - 1 := Finset.mem_range.mp hm
    have hd' : p ∣ m * (m + 1) := by simpa [Finset.prod_range_succ] using hd
    rcases hp.dvd_mul.mp hd' with h | h
    · have := Nat.le_of_dvd hmpos h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < m + 1) h
      omega

private theorem pl_sum_mono {a b : ℕ} (hab : a ≤ b) : pl_sum a ≤ pl_sum b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
  intro i _ _
  positivity

private theorem pl_block {N : ℕ} (hN : 2 ≤ N)
    (hrec : Real.log 2 / (16 * Real.log N) ≤
      P394Imported.primeReciprocalSum (16 * N) - P394Imported.primeReciprocalSum N) :
    Real.log 2 * (N : ℝ) ^ 2 / (16 * Real.log N) ≤ pl_sum (16 * N) := by
  let B := (16 * N).primesLE \ N.primesLE
  have hsub : N.primesLE ⊆ (16 * N).primesLE := Nat.primesLE_mono (by omega)
  have hdiff : (∑ p ∈ B, (1 / (p : ℝ))) =
      P394Imported.primeReciprocalSum (16 * N) - P394Imported.primeReciprocalSum N := by
    have hs := Finset.sum_sdiff hsub (f := fun p : ℕ => 1 / (p : ℝ))
    dsimp [B, P394Imported.primeReciprocalSum] at *
    linarith
  have hterm : ∀ p ∈ B, (N : ℝ) ^ 2 * (1 / (p : ℝ)) ≤
      (_root_.Erdos394.t 2 p : ℝ) := by
    intro p hpB
    have hp' := Finset.mem_sdiff.mp hpB
    have hp := (Nat.mem_primesLE.mp hp'.1).2
    have hNp : N < p := by
      by_contra h
      exact hp'.2 (Nat.mem_primesLE.mpr ⟨by omega, hp⟩)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hn : N * N ≤ (p - 1) * p := Nat.mul_le_mul (by omega) (by omega)
    have hr : (N : ℝ) * N ≤ ((p : ℝ) - 1) * p := by
      have hcast : ((N * N : ℕ) : ℝ) ≤ (((p - 1) * p : ℕ) : ℝ) := by exact_mod_cast hn
      simpa only [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] using hcast
    rw [pl_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [mul_one_div, div_le_iff₀ hpR]
    nlinarith
  have hB : B ⊆ Icc 1 (16 * N) := by
    intro p hpB
    have hp := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpB).1
    exact Finset.mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
  calc
    Real.log 2 * (N : ℝ) ^ 2 / (16 * Real.log N) =
        (N : ℝ) ^ 2 * (Real.log 2 / (16 * Real.log N)) := by ring
    _ ≤ (N : ℝ) ^ 2 * (P394Imported.primeReciprocalSum (16 * N) -
        P394Imported.primeReciprocalSum N) :=
      mul_le_mul_of_nonneg_left hrec (sq_nonneg _)
    _ = ∑ p ∈ B, (N : ℝ) ^ 2 * (1 / (p : ℝ)) := by rw [← hdiff, Finset.mul_sum]
    _ ≤ ∑ p ∈ B, (_root_.Erdos394.t 2 p : ℝ) := Finset.sum_le_sum hterm
    _ ≤ pl_sum (16 * N) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hB
      intro i _ _
      positivity

theorem pl_lower_bound :
    (fun n : ℕ => (n : ℝ) ^ 2 / Real.log n) =O[atTop]
      (fun n => ∑ k ∈ Icc 1 n, (_root_.Erdos394.t 2 k : ℝ)) := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp P394Imported.eventually_primeReciprocal_block_lower
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (16384 / Real.log 2)
  filter_upwards [eventually_ge_atTop (16 * max N0 2)] with n hn
  let N := n / 16
  have hN0' : N0 ≤ N := by dsimp [N]; omega
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have h16 : 16 * N ≤ n := by dsimp [N]; omega
  have hn32 : n ≤ 32 * N := by dsimp [N] at *; omega
  have hNn : N ≤ n := by omega
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogN : 0 < Real.log N := Real.log_pos hNR
  have hlogn : 0 < Real.log n := Real.log_pos hnR
  have hlogs : Real.log N ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast hNn)
  have hsquare : (n : ℝ) ^ 2 ≤ 1024 * (N : ℝ) ^ 2 := by
    calc
      (n : ℝ) ^ 2 ≤ (32 * (N : ℝ)) ^ 2 := by
        gcongr
        exact_mod_cast hn32
      _ = 1024 * (N : ℝ) ^ 2 := by ring
  have hratio : (n : ℝ) ^ 2 / Real.log n ≤ 1024 * (N : ℝ) ^ 2 / Real.log N := by
    calc
      (n : ℝ) ^ 2 / Real.log n ≤ 1024 * (N : ℝ) ^ 2 / Real.log n :=
        div_le_div_of_nonneg_right hsquare hlogn.le
      _ ≤ 1024 * (N : ℝ) ^ 2 / Real.log N :=
        div_le_div_of_nonneg_left (by positivity) hlogN hlogs
  have hblock := pl_block hN2 (hN0 N hN0')
  have hscaled := mul_le_mul_of_nonneg_left hblock
    (show 0 ≤ (16384 : ℝ) / Real.log 2 by positivity)
  have heq : (16384 / Real.log 2) *
      (Real.log 2 * (N : ℝ) ^ 2 / (16 * Real.log N)) =
      1024 * (N : ℝ) ^ 2 / Real.log N := by
    field_simp [ne_of_gt hlog2, ne_of_gt hlogN]
    ring
  rw [heq] at hscaled
  have hfinal : (n : ℝ) ^ 2 / Real.log n ≤ (16384 / Real.log 2) * pl_sum n :=
    hratio.trans (hscaled.trans (mul_le_mul_of_nonneg_left (pl_sum_mono h16)
      (by positivity)))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2 / Real.log n),
    abs_of_nonneg (by positivity : 0 ≤ ∑ k ∈ Icc 1 n, (_root_.Erdos394.t 2 k : ℝ)),
    pl_sum] using hfinal

end OpenProofs.Lib.PrimeWitnessLower
