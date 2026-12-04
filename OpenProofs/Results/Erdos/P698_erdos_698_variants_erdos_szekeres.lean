import FormalConjectures.ErdosProblems.«698»

/-!
# `Erdos698.erdos_698.variants.erdos_szekeres`

Upstream: `Erdos698.erdos_698.variants.erdos_szekeres` (category research solved), `FormalConjectures/ErdosProblems/698.lean` line 64.
Proof idea: From the binomial identity `n.choose j * j.choose i = n.choose i * (n - i).choose (j - i)`
we see `n.choose i` divides both `n.choose i * j.choose i` and `n.choose j * j.choose i`, hence
divides `Nat.gcd (n.choose i) (n.choose j) * j.choose i > 0`, giving the first inequality. For the
second, induction on `k` via `Nat.choose_succ_right_eq` and `2 * (j - k) ≤ n - k` (since `2 * j ≤ n`)
yields `2 ^ k * j.choose k ≤ n.choose k`. We expose both helpers for `erdos_698.variants.bergman`.
-/

open Filter
open Erdos698

namespace OpenProofs.Erdos698

lemma erdos698_choose_mul_eq {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ j) :
    n.choose j * j.choose i = n.choose i * (n - i).choose (j - i) := by
  have hpos : 0 < i.factorial * (j - i).factorial * (n - j).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : j.choose i * i.factorial * (j - i).factorial = j.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have h2 : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have h3 : (n - i).choose (j - i) * (j - i).factorial * (n - j).factorial =
      (n - i).factorial := by
    have hsub : n - i - (j - i) = n - j := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (show j - i ≤ n - i by omega)
    rwa [hsub] at h
  have h4 : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (hi.trans hj)
  calc n.choose j * j.choose i * (i.factorial * (j - i).factorial * (n - j).factorial)
      = n.choose j * (j.choose i * i.factorial * (j - i).factorial) * (n - j).factorial := by ring
    _ = n.choose j * j.factorial * (n - j).factorial := by rw [h1]
    _ = n.factorial := h2
    _ = n.choose i * i.factorial * (n - i).factorial := h4.symm
    _ = n.choose i * i.factorial *
        ((n - i).choose (j - i) * (j - i).factorial * (n - j).factorial) := by rw [h3]
    _ = n.choose i * (n - i).choose (j - i) *
        (i.factorial * (j - i).factorial * (n - j).factorial) := by ring

lemma erdos698_pow_two_mul_choose_le {n j : ℕ} (hj : 2 * j ≤ n) :
    ∀ k : ℕ, 2 ^ k * j.choose k ≤ n.choose k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : j.choose (k + 1) * (k + 1) = j.choose k * (j - k) := Nat.choose_succ_right_eq j k
    have h2 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
    have hlin : 2 * (j - k) ≤ n - k := by omega
    have hmul : (2 ^ (k + 1) * j.choose (k + 1)) * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
      calc (2 ^ (k + 1) * j.choose (k + 1)) * (k + 1)
          = 2 ^ (k + 1) * (j.choose (k + 1) * (k + 1)) := by ring
        _ = 2 ^ k * 2 * (j.choose k * (j - k)) := by rw [h1, pow_succ]
        _ = (2 ^ k * j.choose k) * (2 * (j - k)) := by ring
        _ ≤ n.choose k * (n - k) := Nat.mul_le_mul ih hlin
        _ = n.choose (k + 1) * (k + 1) := h2.symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

theorem erdos_698.variants.erdos_szekeres (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n / 2) :
    (n.choose i : ℝ) / (j.choose i : ℝ) ≤ (Nat.gcd (n.choose i) (n.choose j) : ℝ) ∧
      (2 : ℝ) ^ i ≤ (n.choose i : ℝ) / (j.choose i : ℝ) := by
  have hj_le_n : j ≤ n := by omega
  have hi_le_j : i ≤ j := by omega
  have h2j : 2 * j ≤ n := by omega
  have hji_pos : 0 < j.choose i := Nat.choose_pos hi_le_j
  have hni_pos : 0 < n.choose i := Nat.choose_pos (hi_le_j.trans hj_le_n)
  have hji_posR : (0 : ℝ) < (j.choose i : ℝ) := Nat.cast_pos.mpr hji_pos
  have hdvd : n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
    rw [← Nat.gcd_mul_right]
    refine Nat.dvd_gcd (dvd_mul_right _ _) ?_
    rw [erdos698_choose_mul_eq hj_le_n hi_le_j]
    exact dvd_mul_right _ _
  have hprod_pos : 0 < Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hni_pos) hji_pos
  have hnat1 : n.choose i ≤ Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
    Nat.le_of_dvd hprod_pos hdvd
  have hnat2 : 2 ^ i * j.choose i ≤ n.choose i := erdos698_pow_two_mul_choose_le h2j i
  constructor
  · rw [div_le_iff₀ hji_posR]
    exact_mod_cast hnat1
  · rw [le_div_iff₀ hji_posR]
    exact_mod_cast hnat2

end OpenProofs.Erdos698
