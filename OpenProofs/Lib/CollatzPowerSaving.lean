import OpenProofs.Lib.CollatzKorec
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Power bounds for exceptional Collatz orbits

On each interval from a power of two up to the next one, every parity residue occurs once.
Exponential weights bound the number of orbits with too many odd steps. Summing these bounds
over the intervals gives the entropy exponent of Lagarias (1985), Theorem F, p. 12.
-/

namespace OpenProofs.Lib.CollatzPowerSaving

open CollatzConjecture OpenProofs.Lib.CollatzTerras OpenProofs.Lib.CollatzKorec

private lemma dyadic_count (P : ℕ → Prop) [DecidablePred P] (α B : ℝ)
    (hα : 0 < α) (hB : 0 ≤ B)
    (hblock : ∀ k : ℕ, (∑ a ∈ Finset.range (2 ^ k),
      (if P (2 ^ k + a) then 1 else 0 : ℝ)) ≤ B * ((2 : ℝ) ^ α) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, ({n : ℕ | n < x ∧ P n}.ncard : ℝ) ≤ C * (x : ℝ) ^ α := by
  let R := (2 : ℝ) ^ α
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) hα
  let A := 1 + B / (R - 1)
  have hA : 1 ≤ A := by dsimp [A]; linarith [div_nonneg hB (sub_nonneg.mpr hR.le)]
  have hAR : B ≤ A * (R - 1) := by
    dsimp [A]
    rw [add_mul, div_mul_cancel₀ _ (by linarith : R - 1 ≠ 0)]
    linarith
  have hsum : ∀ k : ℕ, (∑ n ∈ Finset.range (2 ^ k), (if P n then 1 else 0 : ℝ)) ≤ A * R ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Finset.sum_range_one, mul_one]
      split <;> linarith
    | succ k ih =>
      rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; omega,
        Finset.sum_range_add, pow_succ]
      have hb := hblock k
      change _ ≤ B * R ^ k at hb
      have h := mul_le_mul_of_nonneg_right hAR (pow_nonneg (by linarith : 0 ≤ R) k)
      linarith only [add_le_add ih hb, show A * R ^ k + B * R ^ k ≤ A * (R ^ k * R) by linarith]
  refine ⟨A * R, mul_pos (by linarith) (by linarith), fun x => ?_⟩
  have hset : {n : ℕ | n < x ∧ P n} = ↑((Finset.range x).filter P) := by ext n; simp
  rw [hset, Set.ncard_coe_finset, ← Finset.sum_boole]
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hα.ne']
  let k := Nat.log 2 x
  have hupper : x ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by norm_num) x).le
  have hlower : (2 : ℝ) ^ k ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 hx
  have hpow : R ^ k ≤ (x : ℝ) ^ α := by
    calc R ^ k = ((2 : ℝ) ^ k) ^ α := by
          simp only [R, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hlower hα.le
  calc (∑ n ∈ Finset.range x, (if P n then 1 else 0 : ℝ))
      ≤ ∑ n ∈ Finset.range (2 ^ (k + 1)), (if P n then 1 else 0 : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hupper)
        intro n _ _; split <;> norm_num
    _ ≤ A * R ^ (k + 1) := hsum _
    _ = (A * R) * R ^ k := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) (by linarith))

private lemma weighted_count (P : ℕ → Prop) (t L z α : ℝ) (hz : 1 < z) (hα : 0 < α)
    (hweight : Real.log (1 + z) ≤ α * Real.log 2 + t * Real.log z)
    (hP : ∀ k a : ℕ, a < 2 ^ k → P (2 ^ k + a) → t * k ≤ ctOdds k a + L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, ({n : ℕ | n < x ∧ P n}.ncard : ℝ) ≤ C * (x : ℝ) ^ α := by
  classical
  let B := Real.exp (L * Real.log z)
  apply dyadic_count P α B hα (Real.exp_pos _).le
  intro k
  let M := Real.exp (t * k * Real.log z)
  have hM : 0 < M := Real.exp_pos _
  have hz' : 0 < z := by linarith
  have hterm (a : ℕ) (ha : a ∈ Finset.range (2 ^ k)) :
      (if P (2 ^ k + a) then 1 else 0 : ℝ) * M ≤ B * z ^ ctOdds k a := by
    split_ifs with hp
    · have hi := mul_le_mul_of_nonneg_right (hP k a (Finset.mem_range.mp ha) hp)
          (Real.log_pos hz).le
      rw [one_mul]
      change Real.exp _ ≤ Real.exp _ * z ^ _
      conv_rhs => rw [← Real.exp_log hz', ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Real.log_exp] at *
      linarith
    · simp only [zero_mul]; positivity
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, ← Finset.mul_sum, ck_weighted_sum] at hsum
  have hpow : (1 + z) ^ k ≤ ((2 : ℝ) ^ α) ^ k * M := by
    apply (Real.log_le_log_iff (by positivity) (mul_pos (by positivity) hM)).mp
    rw [Real.log_pow, Real.log_mul (by positivity) hM.ne', Real.log_pow,
      Real.log_rpow (by norm_num), show Real.log M = t * k * Real.log z by exact Real.log_exp _]
    nlinarith [mul_le_mul_of_nonneg_left hweight (Nat.cast_nonneg k)]
  apply le_of_mul_le_mul_right _ hM
  calc _ ≤ B * (1 + z) ^ k := hsum
    _ ≤ B * (((2 : ℝ) ^ α) ^ k * M) := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = _ := by ring

private lemma odds_le_steps (k n : ℕ) : ctOdds k n ≤ k := by
  calc ctOdds k n ≤ ∑ _i ∈ Finset.range k, 1 := by
         apply Finset.sum_le_sum
         intro i _; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
    _ = k := by simp

private lemma drop_threshold (D θ : ℝ) (hD : 0 < D) (hθ : 0 ≤ θ) (k a : ℕ)
    (ha : a < 2 ^ k)
    (hbad : ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 (2 ^ k + a) ∧
      D * (collatzStep^[m] (2 ^ k + a) : ℕ) < ((2 ^ k + a : ℕ) : ℝ) ^ θ) :
    θ * Real.log 2 / Real.log 3 * k ≤ ctOdds k a + Real.log (D * 5) / Real.log 3 := by
  let n := 2 ^ k + a
  have hk : 2 ^ k ≤ n := Nat.le_add_right _ _
  have hn : n < 2 ^ (k + 2) := by
    dsimp [n]
    rw [pow_add]
    have : 0 < 2 ^ k := by positivity
    omega
  have hm : k + ctOdds k n ≤ 2 * Nat.log 2 n := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
    have := odds_le_steps k n
    omega
  have hno : (n : ℝ) ^ θ ≤ D * (ctT^[k] n : ℕ) := by
    apply le_of_not_gt
    intro h
    exact hbad ⟨k + ctOdds k n, hm, by rw [collatz_iterate_ctT]; exact h⟩
  have ho : ctOdds k n = ctOdds k a := by
    have he := (ctT_iterate_shift k a 1).2
    simpa [n, add_comm] using he
  have hct : (ctT^[k] n : ℝ) < 5 * (3 : ℝ) ^ ctOdds k a := by
    rw [← ho]
    exact_mod_cast ck_iterate_lt k n hn
  have hleft : ((2 : ℝ) ^ k) ^ θ ≤ (n : ℝ) ^ θ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) hθ
  have hsize : ((2 : ℝ) ^ k) ^ θ ≤ (D * 5) * (3 : ℝ) ^ ctOdds k a := by
    calc _ ≤ D * (ctT^[k] n : ℕ) := hleft.trans hno
      _ ≤ D * (5 * (3 : ℝ) ^ ctOdds k a) := mul_le_mul_of_nonneg_left hct.le hD.le
      _ = _ := by ring
  have hlog := Real.log_le_log (by positivity) hsize
  rw [Real.log_rpow (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
  linarith

private lemma fast_count (D θ z α : ℝ) (hD : 0 < D) (hθ : 0 ≤ θ) (hz : 1 < z)
    (hα : 0 < α)
    (hweight : Real.log (1 + z) ≤ α * Real.log 2 + θ * Real.log 2 / Real.log 3 * Real.log z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        D * (collatzStep^[m] n : ℕ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤ C * (x : ℝ) ^ α :=
  weighted_count _ _ _ z α hz hα hweight (drop_threshold D θ hD hθ)

private lemma entropy_weight (t : ℝ) (ht : 1 / 2 < t) (ht' : t < 1) :
    1 < t / (1 - t) ∧
    Real.log (1 + t / (1 - t)) = Real.binEntropy t + t * Real.log (t / (1 - t)) := by
  have hp : 0 < t := by linarith
  have hq : 0 < 1 - t := by linarith
  refine ⟨(lt_div_iff₀ hq).mpr (by linarith), ?_⟩
  rw [show 1 + t / (1 - t) = (1 - t)⁻¹ by field_simp; ring,
    Real.binEntropy, Real.log_inv, Real.log_inv, Real.log_div hp.ne' hq.ne']
  ring

private lemma entropy_fast (D θ : ℝ) (hD : 0 < D) (hθ : 0 ≤ θ)
    (ht : 1 / 2 < θ * Real.log 2 / Real.log 3) (ht' : θ * Real.log 2 / Real.log 3 < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        D * (collatzStep^[m] n : ℕ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (θ * Real.log 2 / Real.log 3) / Real.log 2) := by
  let t := θ * Real.log 2 / Real.log 3
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.binEntropy t := Real.binEntropy_pos (by dsimp [t]; linarith) ht'
  obtain ⟨hz, hw⟩ := entropy_weight t ht ht'
  apply fast_count _ _ _ _ hD hθ hz (div_pos hpos h2)
  rw [div_mul_cancel₀ _ h2.ne']
  exact hw.le

private lemma count_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (x : ℕ) :
    ({n : ℕ | n < x ∧ P n}.ncard : ℝ) ≤ ({n : ℕ | n < x ∧ Q n}.ncard : ℝ) := by
  exact_mod_cast Set.ncard_le_ncard (show {n : ℕ | n < x ∧ P n} ⊆ {n : ℕ | n < x ∧ Q n}
    from fun n hn => ⟨hn.1, h n hn.2⟩) ((Set.finite_Iio x).subset (fun _ h => h.1))

private lemma slope_bounds {θ : ℝ} (hθ : Real.log 3 / Real.log 4 < θ) :
    0 < min θ 1 ∧ 1 / 2 < min θ 1 * Real.log 2 / Real.log 3 ∧
      min θ 1 * Real.log 2 / Real.log 3 < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hmin : Real.log 3 / Real.log 4 < min θ 1 :=
    lt_min hθ ((div_lt_one (Real.log_pos (by norm_num))).mpr h34)
  refine ⟨(div_pos h3 (Real.log_pos (by norm_num))).trans hmin, (lt_div_iff₀ h3).mpr ?_,
    (div_lt_one h3).mpr ?_⟩
  · rw [h4, div_lt_iff₀ (by positivity)] at hmin
    linarith
  · calc min θ 1 * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le
      _ < Real.log 3 := by linarith

/-- Entropy bound for reaching a power threshold, with a fixed factor and a step limit.
The density threshold is that of Korec (1994), Theorem 1. -/
theorem korec_entropy_log_time (θ D : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        D * (collatzStep^[m] n : ℕ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (min θ 1 * Real.log 2 / Real.log 3) / Real.log 2) := by
  obtain ⟨hp, ht, ht'⟩ := slope_bounds hθ
  obtain ⟨C, hC, hx⟩ := entropy_fast D (min θ 1) hD hp.le ht ht'
  refine ⟨C, hC, fun x => le_trans (count_mono (fun n hbad hgood => ?_) x) (hx x)⟩
  obtain ⟨m, hm, hd⟩ := hgood
  apply hbad
  refine ⟨m, hm, lt_of_lt_of_le hd ?_⟩
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans_le (min_le_left θ 1)).ne']
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      (min_le_left _ _)

/-- Power saving for every exponent above the Korec threshold (1994, Theorem 1). -/
theorem korec_power_saving (θ : ℝ) (hθ : Real.log 3 / Real.log 4 < θ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, ((collatzStep^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (1 - η) := by
  let t := min θ 1 * Real.log 2 / Real.log 3
  obtain ⟨_, ht, ht'⟩ := slope_bounds hθ
  change 1 / 2 < t at ht
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 < Real.binEntropy t / Real.log 2 :=
    div_pos (Real.binEntropy_pos (by linarith) ht') h2
  have hα' : Real.binEntropy t / Real.log 2 < 1 :=
    (div_lt_one h2).mpr (Real.binEntropy_lt_log_two.mpr (by intro h; rw [h] at ht; norm_num at ht))
  obtain ⟨C, hC, hx⟩ := korec_entropy_log_time θ 1 hθ (by norm_num)
  refine ⟨C, 1 - Real.binEntropy t / Real.log 2, hC, by linarith, by linarith, fun x => ?_⟩
  rw [sub_sub_cancel]
  refine le_trans (count_mono (fun n hbad hgood => ?_) x) (hx x)
  obtain ⟨m, _, hm⟩ := hgood
  exact hbad ⟨m, by simpa using hm⟩

private lemma one_above_threshold : Real.log 3 / Real.log 4 < 1 :=
  (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num))

/-- The Lagarias entropy exponent also covers a fixed drop factor in logarithmically many
ordinary Collatz steps. Taking the factor to be 1000 gives a thousandfold drop. -/
theorem fixed_factor_log_time (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, m ≤ 2 * Nat.log 2 n ∧
        d * collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) := by
  obtain ⟨C, hC, hx⟩ := korec_entropy_log_time 1 d one_above_threshold (by exact_mod_cast hd)
  simp only [min_self, one_mul, Real.rpow_one] at hx
  refine ⟨C, hC, fun x => le_trans (count_mono (fun n hbad hgood => ?_) x) (hx x)⟩
  obtain ⟨m, hm, hdrop⟩ := hgood
  exact hbad ⟨m, hm, by exact_mod_cast hdrop⟩

/-- Lagarias (1985), Theorem F, with its binary entropy exponent. -/
theorem terras_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2) := by
  obtain ⟨C, hC, hx⟩ := fixed_factor_log_time 1 (by decide)
  simp only [one_mul] at hx
  refine ⟨C, hC, fun x => le_trans (count_mono (fun n hbad hgood => ?_) x) (hx x)⟩
  obtain ⟨m, _, hm⟩ := hgood
  exact hbad ⟨m, hm⟩

/- For the numerical version, 1.70951 approximates the optimal weight. Reducing each logarithm
to a number near one makes fourteen terms of its power series sufficient. -/
private lemma numeric_weight :
    Real.log (1 + 1.70951) ≤ (1 - 0.05004447) * Real.log 2 +
      1 * Real.log 2 / Real.log 3 * Real.log 1.70951 := by
  have hz : 0.5362067794 ≤ Real.log 1.70951 := by
    have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
      (x := 0.145245) (by norm_num) 14)).1
    norm_num [Finset.sum_range_succ] at h
    rw [show (1.70951 : ℝ) = 2 * 0.854755 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9, h]
  have hu : Real.log (1 + 1.70951) ≤ 0.9967678069 := by
    have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
      (x := 0.09683) (by norm_num) 14)).2
    norm_num [Finset.sum_range_succ] at h
    rw [show (1 + 1.70951 : ℝ) = 3 * 0.90317 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_three_lt_d9, h]
  have ht : 0.6309297532 ≤ Real.log 2 / Real.log 3 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [one_mul]
  linarith only [hu, Real.log_two_gt_d9, mul_le_mul ht hz (by norm_num) (by positivity)]

/-- A rounded rational saving in the finite counting bound of Lagarias (1985), Theorem F. -/
theorem terras_numeric :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ,
      ({n : ℕ | n < x ∧ ¬ ∃ m : ℕ, collatzStep^[m] n < n}.ncard : ℝ) ≤
        C * (x : ℝ) ^ (1 - (0.05004447 : ℝ)) := by
  obtain ⟨C, hC, hx⟩ := fast_count 1 1 1.70951 (1 - 0.05004447) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) numeric_weight
  simp only [one_mul, Real.rpow_one] at hx
  refine ⟨C, hC, fun x => le_trans (count_mono (fun n hbad hgood => ?_) x) (hx x)⟩
  obtain ⟨m, _, hm⟩ := hgood
  exact hbad ⟨m, by exact_mod_cast hm⟩

end OpenProofs.Lib.CollatzPowerSaving
