import FormalConjectures.ErdosProblems.«252»
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summability, tails, and integer obstructions for factorial series. -/
namespace OpenProofs.Lib.FactorialSeries
open Filter Finset
open scoped Nat ArithmeticFunction.sigma

noncomputable def fs_sum (a : ℕ → ℕ) : ℝ := ∑' n, (a n : ℝ) / n !
noncomputable def fs_tail (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n ! : ℝ) * (fs_sum a - ∑ i ∈ range (n + 1), (a i : ℝ) / i !)

lemma fs_summable_of_poly (a : ℕ → ℕ) (k : ℕ) (ha : ∀ n, a n ≤ n ^ k) :
    Summable (fun n => (a n : ℝ) / n !) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) (Real.summable_pow_div_factorial ((2 : ℝ) ^ k))
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have h := (ha n).trans (Nat.pow_le_pow_left hn k)
  have hr : (a n : ℝ) ≤ ((2 : ℝ) ^ n) ^ k := by exact_mod_cast h
  simpa only [← pow_mul, Nat.mul_comm n k] using hr

lemma fs_sigma_summable (k : ℕ) : Summable (fun n => (σ k n : ℝ) / n !) :=
  fs_summable_of_poly (σ k) (k + 1) (ArithmeticFunction.sigma_le_pow_succ k)

lemma fs_tail_eq_tsum (a : ℕ → ℕ) (hs : Summable (fun n => (a n : ℝ) / n !))
    (n : ℕ) : fs_tail a n = (n ! : ℝ) * ∑' j, (a (j + (n + 1)) : ℝ) / (j + (n + 1)) ! := by
  have h := hs.sum_add_tsum_nat_add (n + 1)
  unfold fs_tail fs_sum
  congr 1
  linarith

lemma fs_tail_pos (a : ℕ → ℕ) (hs : Summable (fun n => (a n : ℝ) / n !))
    (n : ℕ) (ha : 0 < a (n + 1)) : 0 < fs_tail a n := by
  rw [fs_tail_eq_tsum a hs n]
  apply mul_pos (by positivity)
  apply ((summable_nat_add_iff (n + 1)).mpr hs).tsum_pos (fun j => by positivity) 0
  simp only [zero_add]
  exact div_pos (by exact_mod_cast ha) (by positivity)

lemma fs_tail_step (a : ℕ → ℕ) (n : ℕ) :
    fs_tail a n = ((a (n + 1) : ℝ) + fs_tail a (n + 1)) / (n + 1) := by
  unfold fs_tail
  simp only [sum_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma fs_tail_integer (a : ℕ → ℕ) (q : ℚ) (hq : fs_sum a = q)
    (n : ℕ) (hn : q.den ≤ n) : ∃ z : ℤ, (z : ℝ) = fs_tail a n := by
  have hd : q.den ∣ n ! := Nat.dvd_factorial q.pos hn
  have hmain : ((n ! / q.den : ℕ) : ℝ) * (q.num : ℝ) = (n ! : ℝ) * (q : ℝ) := by
    rw [Nat.cast_div hd (by exact_mod_cast q.pos.ne'), Rat.cast_def]
    ring
  have hterm (i : ℕ) (hi : i ∈ range (n + 1)) :
      ((a i * (n ! / i !) : ℕ) : ℝ) = (n ! : ℝ) * ((a i : ℝ) / i !) := by
    rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial (by simpa using mem_range.mp hi)) (by positivity)]
    ring
  refine ⟨((n ! / q.den : ℕ) : ℤ) * q.num -
    ∑ i ∈ range (n + 1), ((a i * (n ! / i !) : ℕ) : ℤ), ?_⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  rw [hmain, show (∑ i ∈ range (n + 1), ((a i * (n ! / i !) : ℕ) : ℝ)) =
      (n ! : ℝ) * ∑ i ∈ range (n + 1), (a i : ℝ) / i ! from by
    rw [mul_sum]; exact sum_congr rfl hterm]
  rw [fs_tail, hq]
  ring

lemma fs_tail_bound (a : ℕ → ℕ) (hs : Summable (fun n => (a n : ℝ) / n !))
    (b : ℕ → ℝ) (n : ℕ) (hb : ∀ m, n ≤ m → 0 ≤ b m)
    (hstep : ∀ m, n ≤ m → (a (m + 1) : ℝ) ≤ (m + 1) * b m - b (m + 1)) :
    fs_tail a n ≤ b n := by
  have htel (m : ℕ) :
      ∑ j ∈ range m, (a (j + (n + 1)) : ℝ) / (j + (n + 1)) ! ≤
        b n / (n ! : ℝ) - b (n + m) / ((n + m) ! : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hf : (0 : ℝ) < ((n + m + 1) !) := by positivity
      have hi := hstep (n + m) (by omega)
      have hineq : (a (n + m + 1) : ℝ) / (n + m + 1) ! ≤
          b (n + m) / ((n + m) ! : ℝ) - b (n + m + 1) / ((n + m + 1) ! : ℝ) := by
        apply (div_le_iff₀ hf).mpr
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hf), Nat.factorial_succ, Nat.cast_mul]
        have he : b (n + m) / ((n + m) ! : ℝ) *
            ((n + m + 1 : ℕ) : ℝ) * ((n + m) ! : ℝ) =
            ((n + m + 1 : ℕ) : ℝ) * b (n + m) := by
          field_simp
        rw [← mul_assoc, he]
        simpa only [Nat.cast_add, Nat.cast_one] using hi
      calc
        _ ≤ (b n / (n ! : ℝ) - b (n + m) / ((n + m) ! : ℝ)) +
            (b (n + m) / ((n + m) ! : ℝ) - b (n + m + 1) / ((n + m + 1) ! : ℝ)) := by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using add_le_add ih hineq
        _ = _ := by simp only [Nat.add_assoc]; ring
  have hbound (m : ℕ) : ∑ j ∈ range m, (a (j + (n + 1)) : ℝ) / (j + (n + 1)) ! ≤ b n / (n ! : ℝ) :=
    (htel m).trans (sub_le_self _ (div_nonneg (hb _ (by omega)) (by positivity)))
  have hlim := ((summable_nat_add_iff (n + 1)).mpr hs).hasSum.tendsto_sum_nat
  have ht := le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  rw [fs_tail_eq_tsum a hs n]
  have hf : (0 : ℝ) < n ! := by positivity
  calc
    (n ! : ℝ) * ∑' j, (a (j + (n + 1)) : ℝ) / (j + (n + 1)) ! ≤
        (n ! : ℝ) * (b n / (n ! : ℝ)) := mul_le_mul_of_nonneg_left ht hf.le
    _ = b n := by field_simp

lemma fs_irrational_of_nonintegral_tail (a : ℕ → ℕ)
    (h : ∀ B : ℕ, ∃ n ≥ B, ∀ z : ℤ, (z : ℝ) ≠ fs_tail a n) :
    Irrational (fs_sum a) := by
  intro hrat
  obtain ⟨q, hq⟩ := hrat
  obtain ⟨n, hn, ht⟩ := h q.den
  obtain ⟨z, hz⟩ := fs_tail_integer a q hq.symm n hn
  exact ht z hz

lemma fs_sigma_prime (k p : ℕ) (hp : p.Prime) : σ k p = 1 + p ^ k := by
  simpa [sum_range_succ] using ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) hp

lemma fs_sigma_one_bound (n : ℕ) : 2 * σ 1 n ≤ n * (n + 1) := by
  have hsub : n.divisors ⊆ range (n + 1) := by
    intro d hd
    exact mem_range.mpr (by have := Nat.divisor_le hd; omega)
  have hs : ∑ d ∈ n.divisors, d ≤ ∑ d ∈ range (n + 1), d :=
    sum_le_sum_of_subset hsub
  have hr := sum_range_id_mul_two (n + 1)
  rw [ArithmeticFunction.sigma_one_apply]
  simp only [Nat.add_sub_cancel] at hr
  nlinarith

lemma fs_sigma_zero_tail_bound (n : ℕ) (hn : 1 ≤ n) : fs_tail (σ 0) n ≤ 2 := by
  apply fs_tail_bound (σ 0) (fs_sigma_summable 0) (fun _ => 2) n
  · intros; norm_num
  · intro m hm
    have h := ArithmeticFunction.sigma_le_pow_succ 0 (m + 1)
    simp only [zero_add, pow_one] at h
    have hr : (σ 0 (m + 1) : ℝ) ≤ m + 1 := by exact_mod_cast h
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (hn.trans hm)
    linarith

lemma fs_sigma_one_tail_bound (n : ℕ) (hn : 3 ≤ n) :
    fs_tail (σ 1) n ≤ (n : ℝ) / 2 + 2 := by
  apply fs_tail_bound (σ 1) (fs_sigma_summable 1) (fun m => (m : ℝ) / 2 + 2) n
  · intros; positivity
  · intro m hm
    have h := fs_sigma_one_bound (m + 1)
    have hr : 2 * (σ 1 (m + 1) : ℝ) ≤ (m + 1) * (m + 2) := by exact_mod_cast h
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (hn.trans hm)
    push_cast
    nlinarith

lemma fs_sigma_zero_irrational : Irrational (Erdos252.erdos_252_sum 0) := by
  change Irrational (fs_sum (σ 0))
  apply fs_irrational_of_nonintegral_tail
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max (B + 1) 5)
  have hp5 : 5 ≤ p := (le_max_right _ _).trans hpB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hstep := fs_tail_step (σ 0) (p - 1)
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have her : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast he
  rw [he, her, fs_sigma_prime 0 p hp] at hstep
  norm_num at hstep
  have hlo : 0 < fs_tail (σ 0) (p - 1) :=
    fs_tail_pos (σ 0) (fs_sigma_summable 0) _ (by rw [he]; exact ArithmeticFunction.sigma_pos 0 p hp.ne_zero)
  have hbd := fs_sigma_zero_tail_bound p hp.one_le
  have hhi : fs_tail (σ 0) (p - 1) < 1 := by
    rw [hstep]
    apply (div_lt_iff₀ hp0).mpr
    have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  refine ⟨p - 1, by have := (le_max_left (B + 1) 5).trans hpB; omega, ?_⟩
  intro z hz
  rw [← hz] at hlo hhi
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hlo
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hhi
  omega

lemma fs_sigma_one_irrational : Irrational (Erdos252.erdos_252_sum 1) := by
  change Irrational (fs_sum (σ 1))
  apply fs_irrational_of_nonintegral_tail
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max (B + 1) 7)
  have hp7 : 7 ≤ p := (le_max_right _ _).trans hpB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hstep := fs_tail_step (σ 1) (p - 1)
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have her : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast he
  rw [he, her, fs_sigma_prime 1 p hp, pow_one] at hstep
  push_cast at hstep
  have htpos := fs_tail_pos (σ 1) (fs_sigma_summable 1) p
    (ArithmeticFunction.sigma_pos 1 (p + 1) (by omega))
  have hlo : 1 < fs_tail (σ 1) (p - 1) := by
    rw [hstep]
    apply (lt_div_iff₀ hp0).mpr
    linarith
  have hbd := fs_sigma_one_tail_bound p (by omega)
  have hhi : fs_tail (σ 1) (p - 1) < 2 := by
    rw [hstep]
    apply (div_lt_iff₀ hp0).mpr
    have hp7r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
    linarith
  refine ⟨p - 1, by have := (le_max_left (B + 1) 7).trans hpB; omega, ?_⟩
  intro z hz
  rw [← hz] at hlo hhi
  have hz1 : (1 : ℤ) < z := by exact_mod_cast hlo
  have hz2 : z < (2 : ℤ) := by exact_mod_cast hhi
  omega

end OpenProofs.Lib.FactorialSeries
