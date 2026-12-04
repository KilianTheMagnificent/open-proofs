import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise
import OpenProofs.Lib.HadamardPanelData

/-! Exact rectangular Gram checks by integer multiplication of positional encodings. -/

namespace OpenProofs.Lib.Hadamard

def coord (w i : ℕ) : ℤ := if w.testBit (11*i) then 1 else -1

def evalAt {k : ℕ} (b : ℤ) (f : Fin k → ℤ) := ∑ i, f i * b ^ (i : ℕ)

theorem evalAt_succ {n : ℕ} (b : ℤ) (f : Fin (n+1) → ℤ) :
    evalAt b f = f 0 + b * evalAt b (fun i => f i.succ) := by
  simp [evalAt, Fin.sum_univ_succ, pow_succ, Finset.mul_sum, mul_comm, mul_left_comm]

theorem evalAt_unique {n : ℕ} {b : ℤ} (hb : 0 < b) (f : Fin n → ℤ)
    (hd : ∀ i, |f i| < b) (hz : evalAt b f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [evalAt_succ] at hz
    have hv : b ∣ f 0 := ⟨-evalAt b (fun i => f i.succ), by linear_combination hz⟩
    have hf : f 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by
      have h := hd 0
      rw [← abs_of_pos hb] at h
      exact_mod_cast (show ((f 0).natAbs : ℤ) < (b.natAbs : ℤ) by simpa using h))
    rw [hf, zero_add] at hz
    exact Fin.cases hf (ih _ (fun i => hd i.succ) ((mul_eq_zero.mp hz).resolve_left hb.ne'))

theorem evalAt_bound {n : ℕ} {b : ℤ} (hb : 0 < b) (f : Fin n → ℤ)
    (hd : ∀ i, |f i| < b) : |evalAt b f| < b ^ n := by
  induction n with
  | zero => simp [evalAt]
  | succ n ih =>
    have ht := ih _ (fun i => hd i.succ)
    rw [evalAt_succ]
    have h0 := hd 0
    have h1 := abs_add_le (f 0) (b*evalAt b (fun i => f i.succ))
    rw [abs_mul, abs_of_pos hb] at h1
    rw [pow_succ]
    have h2 : |evalAt b (fun i => f i.succ)| ≤ b ^ n - 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]

theorem pickMask_eq (w h : ℕ) (hw : 0 < w) :
    pickMask w h = ∑ i ∈ Finset.range h, (2^w)^i := by
  have hb : 1 < (2:ℕ)^w := Nat.one_lt_pow (by omega) (by decide)
  unfold pickMask
  rw [pow_mul, ← geom_sum_mul_of_one_le hb.le h, Nat.mul_div_cancel _ (by omega)]

theorem pickMask_succ (w h : ℕ) (hw : 0 < w) :
    pickMask w (h+1) = 1 + 2^w * pickMask w h := by
  rw [pickMask_eq _ _ hw, pickMask_eq _ _ hw, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

def wideCode (w h a : ℕ) : ℤ :=
  ((2 * (a &&& pickMask w h) : ℕ) : ℤ) - pickMask w h

theorem wideCode_eq (w h a : ℕ) (hw : 0 < w) :
    wideCode w h a = evalAt ((2^w : ℕ) : ℤ)
      (fun i : Fin h => if a.testBit (w*i) then 1 else -1) := by
  induction h generalizing a with
  | zero => simp [wideCode, pickMask, evalAt]
  | succ h ih =>
    rw [evalAt_succ]
    have hb : 1 < (2:ℕ)^w := Nat.one_lt_pow (by omega) (by decide)
    have shift (i : Fin h) : a.testBit (w*i.succ) = (a/2^w).testBit (w*i) := by
      rw [Nat.testBit_div_two_pow, Fin.val_succ, Nat.mul_succ]
    simp_rw [shift]
    rw [← ih]
    let v := a &&& pickMask w (h+1)
    have hi : v / 2^w = a/2^w &&& pickMask w h := by
      change (_ &&& _) / 2^w = _
      rw [Nat.and_div_two_pow, pickMask_succ _ _ hw]
      simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hb]
    have lo : v % 2^w = a%2 := by
      change (_ &&& _) % 2^w = _
      rw [Nat.and_mod_two_pow, pickMask_succ _ _ hw]
      simp [Nat.mod_eq_of_lt hb, Nat.and_one_is_mod,
        Nat.mod_mod_of_dvd _ (dvd_pow_self (2:ℕ) (by omega : w ≠ 0))]
    have hv := Nat.mod_add_div v (2^w)
    rw [hi,lo] at hv
    change ((2*v : ℕ) : ℤ) - pickMask w (h+1) = _
    rw [← hv, pickMask_succ _ _ hw]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      simp [wideCode, Nat.testBit_zero, h] <;> ring


theorem stamp_digit {k v : ℕ} (hk : 0 < k) (hv : v < 2^k) (h i : ℕ) (hi : i < h) :
    (v * pickMask k h / (2^k)^i) % (2^k) = v := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    rw [pickMask_succ _ _ hk, Nat.mul_add, Nat.mul_one,
      show v*(2^k*pickMask k h) = 2^k*(v*pickMask k h) by ac_rfl]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt hv]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hv, Nat.zero_add]
      exact ih i (by omega)

theorem panel_bit {n h s w : ℕ} (hh : h+1 ≤ n) (i : Fin h) :
    (panelWord n h s w).testBit (11*n*i) = w.testBit (11*(s+i)) := by
  let k := 11*n-11
  let v := (w >>> (11*s)) % 2^(11*h)
  have hil := i.isLt
  have hk : 0 < k := by dsimp [k]; omega
  have hv : v < 2^k :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
  have hbit := congrArg (fun x : ℕ => x.testBit (11*i)) (stamp_digit hk hv h i i.isLt)
  have hj : 11*(i:ℕ) < k := by dsimp [k]; omega
  have hj' : 11*(i:ℕ) < 11*h := by omega
  simp only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    ← Nat.pow_mul, Nat.testBit_div_two_pow] at hbit
  have hx : 11*(i:ℕ) + k*i = 11*n*i := by
    have : 11+k = 11*n := by dsimp [k]; omega
    rw [← this, Nat.add_mul]
  rw [hx] at hbit
  change (v * pickMask k h).testBit (11*n*i) = _
  rw [hbit]
  simp [v, hj', Nat.mul_add]

theorem panelSum_eq (n h s : ℕ) (ws : List ℕ) :
    panelSum (pickMask 11 n) (2^(11*h)) (pickMask (11*n-11) h)
      (pickMask (11*n) h) (11*s) ws =
      (ws.map fun w => wideCode 11 n w * wideCode (11*n) h (panelWord n h s w)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [panelSum, wideCode, panelWord] using ih

end OpenProofs.Lib.Hadamard
