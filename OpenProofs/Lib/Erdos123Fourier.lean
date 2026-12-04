import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs

/-! Fourier counts of subset sums, with centred representatives of the frequencies. -/

namespace OpenProofs.Lib.Erdos123Snug
open Finset Complex
open scoped BigOperators

noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

theorem cos_decay (t : ℝ) : |Real.cos (Real.pi*t)| ≤ Real.exp (-2*(distInt t)^2) := by
  let y := t - round t
  have h : |y| ≤ 1/2 := abs_sub_round t
  have hp := Real.pi_pos
  have hy : |Real.pi*y| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left h hp.le]
  have hcos := Real.cos_nonneg_of_mem_Icc (abs_le.mp hy)
  have hr : |Real.cos (Real.pi*t)| = Real.cos (Real.pi*y) := by
    rw [← abs_of_nonneg hcos]
    rw [show Real.pi*t = Real.pi*y + (round t : ℝ)*Real.pi by dsimp [y]; ring,
      Real.cos_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  rw [hr]
  have hq := Real.cos_le_one_sub_mul_cos_sq (hy.trans (by linarith))
  have hc : 2 / Real.pi^2 * (Real.pi*y)^2 = 2*y^2 := by field_simp
  rw [hc] at hq
  dsimp [distInt]
  rw [sq_abs]
  exact hq.trans (by linarith [Real.add_one_le_exp (-2*y^2)])

theorem cos_product_decay (B : Finset ℕ) (α : ℝ) :
    |∏ x ∈ B, Real.cos (Real.pi*(α*x))| ≤
      Real.exp (-2 * ∑ x ∈ B, (distInt (α*x))^2) := by
  rw [Finset.abs_prod, Finset.mul_sum, Real.exp_sum]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => cos_decay _)

noncomputable def freq {M : ℕ} (k : ZMod M) : ℝ := (k.valMinAbs : ℝ)/M

noncomputable def twist {M : ℕ} [NeZero M] (B : Finset ℕ) (n : ℕ) (k : ZMod M) : ℂ :=
  ZMod.stdAddChar (k * (-(n : ZMod M))) * ∏ x ∈ B, (1 + ZMod.stdAddChar (k*(x : ZMod M)))

theorem character_product {M : ℕ} [NeZero M] (D : Finset ℕ) (k : ZMod M) :
    ∏ x ∈ D, ZMod.stdAddChar (k*(x : ZMod M)) = ZMod.stdAddChar (k*((D.sum id : ℕ) : ZMod M)) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [prod_insert ha,sum_insert ha,ih,Nat.cast_add,mul_add,AddChar.map_add_eq_mul]
    rfl

theorem fourier_count {M : ℕ} [NeZero M] (B : Finset ℕ) (n : ℕ)
    (hB : B.sum id < M) (hn : n < M) :
    ∑ k : ZMod M, twist B n k = (M:ℂ) * (B.powerset.filter (fun D => D.sum id = n)).card := by
  classical
  simp only [twist,prod_one_add,mul_sum,character_product,← AddChar.map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  have h (D : Finset ℕ) (hD : D ∈ B.powerset) :
      (-(n : ZMod M) + ((D.sum id : ℕ) : ZMod M) = 0) ↔ D.sum id = n := by
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    have hu : D.sum id < M := (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hD)
      (fun _ _ _ => Nat.zero_le _)).trans_lt hB
    rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hn]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  calc
    _ = ∑ D ∈ B.powerset, (if D.sum id = n then (M:ℂ) else 0) := by
      apply sum_congr rfl
      intro D hD
      by_cases he : D.sum id = n
      · simp only [if_pos ((h D hD).mpr he), if_pos he]
      · simp only [if_neg (mt (h D hD).mp he), if_neg he, Nat.cast_zero]
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

noncomputable def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_sum {ι : Type*} (B : Finset ι) (f : ι → ℝ) :
    ∏ x ∈ B, wave (f x) = wave (∑ x ∈ B, f x) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [wave]
  | @insert x B hx ih => rw [prod_insert hx,sum_insert hx,ih,wave_add]

theorem half_phase (t : ℝ) : 1 + wave (2*t) = ((2*Real.cos t : ℝ) : ℂ) * wave t := by
  push_cast
  rw [Complex.two_cos,add_mul]
  rw [← ofReal_neg]
  change 1 + wave (2*t) = wave t * wave t + wave (-t)*wave t
  rw [← wave_add,← wave_add,neg_add_cancel,show 2*t=t+t by ring]
  simp [wave,add_comm]

theorem char_phase {M : ℕ} [NeZero M] (k : ZMod M) (z : ℤ) :
    ZMod.stdAddChar (k*(z : ZMod M)) = wave (2 * Real.pi * freq k * z) := by
  rw [← ZMod.coe_valMinAbs k,← Int.cast_mul,ZMod.stdAddChar_coe]
  unfold wave freq
  simp only [ZMod.coe_valMinAbs,Int.cast_mul,ofReal_mul,ofReal_ofNat,ofReal_div,
    ofReal_intCast,ofReal_natCast]
  congr 1
  ring

noncomputable def term (B : Finset ℕ) (n : ℕ) (α : ℝ) : ℝ :=
  (∏ x ∈ B, Real.cos (Real.pi*(α*x))) *
    Real.cos (Real.pi*α*((B.sum id : ℕ) - 2*(n:ℝ)))

theorem twist_re {M : ℕ} [NeZero M] (B : Finset ℕ) (n : ℕ) (k : ZMod M) :
    (twist B n k).re = 2^B.card * term B n (freq k) := by
  let a := Real.pi * freq k
  have hx (x : ℕ) : 1 + ZMod.stdAddChar (k*(x:ZMod M)) =
      ((2*Real.cos (a*x) : ℝ) : ℂ) * wave (a*x) := by
    have ht := char_phase k (x:ℤ)
    simp only [Int.cast_natCast] at ht
    rw [ht,← half_phase]
    congr 2; dsimp [a]; ring
  have hn : ZMod.stdAddChar (k * (-(n:ZMod M))) = wave (-(2*a*n)) := by
    have ht := char_phase k (-(n:ℤ))
    simp only [Int.cast_neg, Int.cast_natCast] at ht
    rw [ht]
    congr 1; dsimp [a]; ring
  unfold twist
  simp_rw [hx]
  rw [hn,prod_mul_distrib,← Complex.ofReal_prod,prod_mul_distrib,prod_const,wave_sum,
    ← Finset.mul_sum,← Nat.cast_sum]
  rw [mul_left_comm,← wave_add]
  rw [Complex.re_ofReal_mul,wave,Complex.exp_ofReal_mul_I_re]
  unfold term
  simp only [id_eq] at *
  simp_rw [← mul_assoc Real.pi (freq k)]
  change (2^B.card * ∏ x ∈ B, Real.cos (a*x)) * _ = _
  rw [mul_assoc]
  congr 3
  dsimp [a]
  ring

end OpenProofs.Lib.Erdos123Snug
