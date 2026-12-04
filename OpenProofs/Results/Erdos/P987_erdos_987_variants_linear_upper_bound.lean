import FormalConjectures.ErdosProblems.«987»

/-!
# `Erdos987.erdos_987.variants.linear_upper_bound`

Upstream: `Erdos987.erdos_987.variants.linear_upper_bound` (category research solved), `FormalConjectures/ErdosProblems/987.lean` line 141.
Proof idea: Take the van der Corput sequence
`erdos987Vdc n = ∑ i ∈ range n, if (n / 2 ^ i) % 2 = 1 then (1 / 2) ^ (i + 1) else 0`, which lies
in `[0, 1)` for all `n` (and in `(0, 1)` for all `n > 0`). Given `k ≥ 1`, write
`k = 2 ^ v * (2 * m + 1)`. Inside every dyadic block `[q * 2 ^ (v + 1), (q + 1) * 2 ^ (v + 1))`,
pairing `j = q * 2 ^ (v + 1) + r` (`r < 2 ^ v`) with `j + 2 ^ v` flips only bit `v`, shifting
`erdos987Vdc` by `1 / 2 ^ (v + 1)` and `k * erdos987Vdc` by `m + 1 / 2`, which negates
`e (k * erdos987Vdc j)`. Thus every full block of length `2 ^ (v + 1)` sums to `0`. Any prefix
`range n` differs from a nearby multiple of `2 ^ (v + 1)` by at most `2 ^ v ≤ k` terms of norm `1`,
so `‖∑ j ∈ range n, e (k * erdos987Vdc j)‖ ≤ k` for every `n`, giving `A erdos987Vdc k ≤ k`.
-/

open Filter Finset Asymptotics
open scoped ExponentialSum
open Erdos987

namespace OpenProofs.Erdos987

/-- Non-recursive definition of the base-2 van der Corput sequence. -/
noncomputable def erdos987Vdc (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0

private lemma erdos987Vdc_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma erdos987Vdc_exists_two_pow_mul_odd :
    ∀ n : ℕ, 0 < n → ∃ v m : ℕ, n = 2 ^ v * (2 * m + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hmod : n % 2 = 0
    · have hk_pos : 0 < n / 2 := by omega
      have hk_lt : n / 2 < n := by omega
      obtain ⟨v, m, hvm⟩ := ih (n / 2) hk_lt hk_pos
      refine ⟨v + 1, m, ?_⟩
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, hvm, pow_succ]
      ring
    · refine ⟨0, n / 2, ?_⟩
      simp only [pow_zero, one_mul]
      omega

private lemma erdos987Vdc_div_add_mul (x y d : ℕ) (hd : 0 < d) :
    (x + d * y) / d = x / d + y :=
  Nat.add_mul_div_left x y hd

private lemma erdos987Vdc_eq_sum_range {n M : ℕ} (hM : n < 2 ^ M) :
    erdos987Vdc n = ∑ i ∈ range M, if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
  unfold erdos987Vdc
  have hzero : ∀ i : ℕ, n < 2 ^ i →
      (if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Nat.div_eq_of_lt hi]
    simp
  have hsub1 :
      ∑ i ∈ range n, (if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) =
        ∑ i ∈ range (max n M), (if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) := by
    refine Finset.sum_subset
      (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (le_max_left n M)))
      fun i _ hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    exact hzero i ((erdos987Vdc_lt_two_pow n).trans_le (pow_le_pow_right' (by norm_num) hi))
  have hsub2 :
      ∑ i ∈ range M, (if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) =
        ∑ i ∈ range (max n M), (if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) := by
    refine Finset.sum_subset
      (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (le_max_right n M)))
      fun i _ hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    exact hzero i (hM.trans_le (pow_le_pow_right' (by norm_num) hi))
  exact hsub1.trans hsub2.symm

private lemma erdos987Vdc_geom_sum (n : ℕ) :
    ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem erdos987Vdc_mem_Ico (n : ℕ) : erdos987Vdc n ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  · calc erdos987Vdc n
        ≤ ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) :=
          Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact le_rfl
            · positivity
      _ = 1 - (1 / 2 : ℝ) ^ n := erdos987Vdc_geom_sum n
      _ < 1 := by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]

theorem erdos987Vdc_mem_Ioo_of_pos {n : ℕ} (hn : 0 < n) :
    erdos987Vdc n ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, (erdos987Vdc_mem_Ico n).2⟩
  obtain ⟨v, m, hvm⟩ := erdos987Vdc_exists_two_pow_mul_odd n hn
  have hv_lt : v < n := by
    have h1 : v < 2 ^ v := erdos987Vdc_lt_two_pow v
    have h2 : 2 ^ v ≤ 2 ^ v * (2 * m + 1) := by
      calc 2 ^ v = 2 ^ v * 1 := (mul_one _).symm
        _ ≤ 2 ^ v * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hdiv : n / 2 ^ v = 2 * m + 1 := by
    rw [hvm]
    exact Nat.mul_div_cancel_left (2 * m + 1) (Nat.pow_pos (by omega))
  have hbit : (n / 2 ^ v) % 2 = 1 := by
    rw [hdiv]
    omega
  have hterm : (0 : ℝ) < (1 / 2 : ℝ) ^ (v + 1) := by positivity
  have hle : (if (n / 2 ^ v) % 2 = 1 then (1 / 2 : ℝ) ^ (v + 1) else 0) ≤ erdos987Vdc n :=
    Finset.single_le_sum
      (f := fun i => if (n / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0)
      (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hv_lt)
  rw [if_pos hbit] at hle
  exact hterm.trans_le hle

private lemma erdos987Vdc_add_two_pow (q v r : ℕ) (hr : r < 2 ^ v) :
    erdos987Vdc (q * 2 ^ (v + 1) + r + 2 ^ v) =
      erdos987Vdc (q * 2 ^ (v + 1) + r) + (1 / 2 : ℝ) ^ (v + 1) := by
  set j : ℕ := q * 2 ^ (v + 1) + r
  set M : ℕ := j + 2 ^ v + 1
  have hj_lt : j < 2 ^ M := by
    have h1 : M < 2 ^ M := erdos987Vdc_lt_two_pow M
    omega
  have hj2_lt : j + 2 ^ v < 2 ^ M := by
    have h1 : M < 2 ^ M := erdos987Vdc_lt_two_pow M
    omega
  have hv_mem : v ∈ range M := by
    rw [Finset.mem_range]
    have h1 : v < 2 ^ v := erdos987Vdc_lt_two_pow v
    omega
  rw [erdos987Vdc_eq_sum_range hj2_lt, erdos987Vdc_eq_sum_range hj_lt]
  rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
  have h2v_pos : 0 < 2 ^ v := Nat.pow_pos (by omega)
  have h2v1_pos : 0 < 2 ^ (v + 1) := Nat.pow_pos (by omega)
  have hj_div_v : j / 2 ^ v = 2 * q := by
    have hrewrite : j = r + 2 ^ v * (2 * q) := by
      dsimp only [j]
      rw [pow_succ]
      ring
    rw [hrewrite, erdos987Vdc_div_add_mul r (2 * q) (2 ^ v) h2v_pos, Nat.div_eq_of_lt hr, zero_add]
  have hj2_div_v : (j + 2 ^ v) / 2 ^ v = 2 * q + 1 := by
    have hrewrite : j + 2 ^ v = r + 2 ^ v * (2 * q + 1) := by
      dsimp only [j]
      rw [pow_succ]
      ring
    rw [hrewrite, erdos987Vdc_div_add_mul r (2 * q + 1) (2 ^ v) h2v_pos, Nat.div_eq_of_lt hr,
      zero_add]
  have hbit_j_v : (j / 2 ^ v) % 2 ≠ 1 := by rw [hj_div_v]; omega
  have hbit_j2_v : ((j + 2 ^ v) / 2 ^ v) % 2 = 1 := by rw [hj2_div_v]; omega
  rw [if_neg hbit_j_v, if_pos hbit_j2_v, zero_add]
  have hrest :
      ∑ i ∈ (range M).erase v,
          (if ((j + 2 ^ v) / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) =
        ∑ i ∈ (range M).erase v,
          (if (j / 2 ^ i) % 2 = 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hine : i ≠ v := (Finset.mem_erase.mp hi).1
    have hmod_eq : ((j + 2 ^ v) / 2 ^ i) % 2 = (j / 2 ^ i) % 2 := by
      rcases lt_or_gt_of_ne hine with hiv | hvi
      · have hpow : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
          have hexp : v = i + (v - i - 1 + 1) := by omega
          conv_lhs => rw [hexp, pow_add, pow_succ]
          ring
        have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by omega)
        rw [hpow, erdos987Vdc_div_add_mul j (2 * 2 ^ (v - i - 1)) (2 ^ i) h2i_pos]
        omega
      · have hpow : 2 ^ i = 2 ^ (v + 1) * 2 ^ (i - (v + 1)) := by
          have hexp : i = (v + 1) + (i - (v + 1)) := by omega
          conv_lhs => rw [hexp, pow_add]
        have hj_div_v1 : j / 2 ^ (v + 1) = q := by
          have hrewrite : j = r + 2 ^ (v + 1) * q := by dsimp only [j]; ring
          have hr1 : r < 2 ^ (v + 1) := by rw [pow_succ]; omega
          rw [hrewrite, erdos987Vdc_div_add_mul r q (2 ^ (v + 1)) h2v1_pos, Nat.div_eq_of_lt hr1,
            zero_add]
        have hj2_div_v1 : (j + 2 ^ v) / 2 ^ (v + 1) = q := by
          have hrewrite : j + 2 ^ v = (r + 2 ^ v) + 2 ^ (v + 1) * q := by dsimp only [j]; ring
          have hr2 : r + 2 ^ v < 2 ^ (v + 1) := by rw [pow_succ]; omega
          rw [hrewrite, erdos987Vdc_div_add_mul (r + 2 ^ v) q (2 ^ (v + 1)) h2v1_pos,
            Nat.div_eq_of_lt hr2, zero_add]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj_div_v1, hj2_div_v1]
    rw [hmod_eq]
  rw [hrest, add_comm]

private lemma erdos987Vdc_e_add (a b : ℝ) : e (a + b) = e a * e b := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma erdos987Vdc_e_nat_add_half (m : ℕ) : e ((m : ℝ) + 1 / 2) = -1 := by
  have harg : 2 * Real.pi * ((m : ℝ) + 1 / 2) = Real.pi + (m : ℝ) * (2 * Real.pi) := by ring
  simp only [additiveChar, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi, Real.sin_pi]
  simp

private lemma erdos987Vdc_e_add_two_pow {k v m : ℕ} (hk : k = 2 ^ v * (2 * m + 1))
    (q r : ℕ) (hr : r < 2 ^ v) :
    e ((k : ℝ) * erdos987Vdc (q * 2 ^ (v + 1) + r + 2 ^ v)) =
      -e ((k : ℝ) * erdos987Vdc (q * 2 ^ (v + 1) + r)) := by
  rw [erdos987Vdc_add_two_pow q v r hr, mul_add, erdos987Vdc_e_add]
  have hterm : (k : ℝ) * (1 / 2 : ℝ) ^ (v + 1) = (m : ℝ) + 1 / 2 := by
    rw [hk]
    push_cast
    have h2v : (2 : ℝ) ^ v ≠ 0 := by positivity
    calc (2 : ℝ) ^ v * (2 * (m : ℝ) + 1) * (1 / 2 : ℝ) ^ (v + 1)
        = ((2 : ℝ) ^ v * ((2 : ℝ) ^ v)⁻¹) * ((2 * (m : ℝ) + 1) / 2) := by
          rw [one_div, inv_pow, pow_succ, mul_inv]
          ring
      _ = 1 * ((2 * (m : ℝ) + 1) / 2) := by rw [mul_inv_cancel₀ h2v]
      _ = (m : ℝ) + 1 / 2 := by ring
  rw [hterm, erdos987Vdc_e_nat_add_half]
  ring

private lemma erdos987Vdc_block_sum_zero {k v m : ℕ} (hk : k = 2 ^ v * (2 * m + 1)) (q : ℕ) :
    ∑ j ∈ Ico (q * 2 ^ (v + 1)) ((q + 1) * 2 ^ (v + 1)), e ((k : ℝ) * erdos987Vdc j) = 0 := by
  let a : ℕ := q * 2 ^ (v + 1)
  let mid : ℕ := a + 2 ^ v
  let b : ℕ := (q + 1) * 2 ^ (v + 1)
  have hb : b = mid + 2 ^ v := by
    dsimp only [a, mid, b]
    rw [pow_succ]
    ring
  have ham : a ≤ mid := Nat.le_add_right a (2 ^ v)
  have hmb : mid ≤ b := by omega
  rw [← Finset.sum_Ico_consecutive (fun j => e ((k : ℝ) * erdos987Vdc j)) ham hmb]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have hsub1 : mid - a = 2 ^ v := by omega
  have hsub2 : b - mid = 2 ^ v := by omega
  rw [hsub1, hsub2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr_lt : r < 2 ^ v := Finset.mem_range.mp hr
  have hidx : mid + r = q * 2 ^ (v + 1) + r + 2 ^ v := by dsimp only [a, mid]; omega
  rw [hidx, erdos987Vdc_e_add_two_pow hk q r hr_lt]
  dsimp only [a]
  exact add_neg_cancel _

private lemma erdos987Vdc_prefix_blocks_zero {k v m : ℕ} (hk : k = 2 ^ v * (2 * m + 1)) (q : ℕ) :
    ∑ j ∈ range (q * 2 ^ (v + 1)), e ((k : ℝ) * erdos987Vdc j) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle : q * 2 ^ (v + 1) ≤ (q + 1) * 2 ^ (v + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ q)
    rw [← Finset.sum_range_add_sum_Ico (fun j => e ((k : ℝ) * erdos987Vdc j)) hle, ih, zero_add]
    exact erdos987Vdc_block_sum_zero hk q

theorem erdos987Vdc_norm_sum_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖∑ j ∈ range n, e ((k : ℝ) * erdos987Vdc j)‖ ≤ (k : ℝ) := by
  obtain ⟨v, m, hvm⟩ := erdos987Vdc_exists_two_pow_mul_odd k (by omega)
  have h2v_le_k : 2 ^ v ≤ k := by
    rw [hvm]
    calc 2 ^ v = 2 ^ v * 1 := (mul_one _).symm
      _ ≤ 2 ^ v * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
  let P : ℕ := 2 ^ (v + 1)
  have hP_pos : 0 < P := Nat.pow_pos (by omega)
  let q : ℕ := n / P
  let r : ℕ := n % P
  have hdiv : n = q * P + r := by
    dsimp only [q, r]
    rw [mul_comm]
    exact (Nat.div_add_mod n P).symm
  have hr_lt : r < P := Nat.mod_lt n hP_pos
  have hnorm_Ico : ∀ a b : ℕ,
      ‖∑ j ∈ Ico a b, e ((k : ℝ) * erdos987Vdc j)‖ ≤ ((b - a : ℕ) : ℝ) := by
    intro a b
    calc ‖∑ j ∈ Ico a b, e ((k : ℝ) * erdos987Vdc j)‖
        ≤ ∑ j ∈ Ico a b, ‖e ((k : ℝ) * erdos987Vdc j)‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Ico a b, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simpa [additiveChar] using
            Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((k : ℝ) * erdos987Vdc j))
      _ = ((b - a : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  by_cases hr_le : r ≤ 2 ^ v
  · have hqP_le : q * P ≤ n := by omega
    have hsplit := Finset.sum_range_add_sum_Ico (fun j => e ((k : ℝ) * erdos987Vdc j)) hqP_le
    have hpref : ∑ j ∈ range (q * P), e ((k : ℝ) * erdos987Vdc j) = 0 :=
      erdos987Vdc_prefix_blocks_zero hvm q
    rw [← hsplit, hpref, zero_add]
    have hsub : n - q * P ≤ k := by omega
    exact (hnorm_Ico (q * P) n).trans (Nat.cast_le.mpr hsub)
  · have hn_le : n ≤ (q + 1) * P := by
      have h1 : (q + 1) * P = q * P + P := by ring
      omega
    have hsplit := Finset.sum_range_add_sum_Ico (fun j => e ((k : ℝ) * erdos987Vdc j)) hn_le
    have hpref : ∑ j ∈ range ((q + 1) * P), e ((k : ℝ) * erdos987Vdc j) = 0 :=
      erdos987Vdc_prefix_blocks_zero hvm (q + 1)
    have hneg : ∑ j ∈ range n, e ((k : ℝ) * erdos987Vdc j) =
        -(∑ j ∈ Ico n ((q + 1) * P), e ((k : ℝ) * erdos987Vdc j)) := by
      rw [hpref] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit
    rw [hneg, norm_neg]
    have hsub : (q + 1) * P - n ≤ k := by
      have h1 : (q + 1) * P = q * P + P := by ring
      have h2 : P = 2 ^ v + 2 ^ v := by dsimp only [P]; rw [pow_succ]; ring
      omega
    exact (hnorm_Ico n ((q + 1) * P)).trans (Nat.cast_le.mpr hsub)

theorem erdos_987.variants.linear_upper_bound :
    ∃ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ico (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k → A x k ≤ ((k : ℝ) : EReal) := by
  refine ⟨erdos987Vdc, erdos987Vdc_mem_Ico, fun k hk => ?_⟩
  unfold A
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  exact Filter.Eventually.of_forall fun n =>
    EReal.coe_le_coe_iff.mpr (erdos987Vdc_norm_sum_le hk n)

end OpenProofs.Erdos987
