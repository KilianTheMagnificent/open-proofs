import FormalConjectures.ErdosProblems.«698»

/-!
# `Erdos698.erdos_698.variants.erdos_szekeres_sharp`

Upstream: `Erdos698.erdos_698.variants.erdos_szekeres_sharp` (category research solved), `FormalConjectures/ErdosProblems/698.lean` line 74.
Proof idea: By `Nat.choose_mul_right`, `(2 * p).choose p = 2 * (2 * p - 1).choose (p - 1)`, so
`2 ∣ Nat.gcd (2 * p) ((2 * p).choose p)`. Induction on `t < p` via `Nat.add_one_mul_choose_eq`
shows `p ∤ (p + t).choose t` (since `p < p + t + 1 < 2 * p`), so `p ∤ (2 * p - 1).choose (p - 1)`
and (as `p > 2`) `p ∤ (2 * p).choose p`. Since `p` is prime, the only divisor of `2 * p` divisible
by `2` and not by `p` is `2`.
-/

open Filter
open Erdos698

namespace OpenProofs.Erdos698

theorem erdos_698.variants.erdos_szekeres_sharp (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (Nat.gcd ((2 * p).choose 1) ((2 * p).choose p) : ℝ) =
        ((2 * p).choose 1 : ℝ) / (p.choose 1 : ℝ) ∧
      ((2 * p).choose 1 : ℝ) / (p.choose 1 : ℝ) = (2 : ℝ) ^ 1 := by
  have hcb : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) :=
    Nat.choose_mul_right hp.ne_zero
  have hndvd_choose : ∀ t < p, ¬ p ∣ (p + t).choose t := by
    intro t
    induction t with
    | zero =>
      intro _ h
      simp only [Nat.add_zero, Nat.choose_zero_right] at h
      exact hp.ne_one (Nat.eq_one_of_dvd_one h)
    | succ t ih =>
      intro ht hdvd
      have hrec : (p + t + 1) * (p + t).choose t = (p + t + 1).choose (t + 1) * (t + 1) :=
        Nat.add_one_mul_choose_eq (p + t) t
      have hdvd' : p ∣ (p + t + 1).choose (t + 1) := by
        rwa [show p + (t + 1) = p + t + 1 by omega] at hdvd
      have hdiv : p ∣ (p + t + 1) * (p + t).choose t := by
        rw [hrec]
        exact dvd_mul_of_dvd_left hdvd' (t + 1)
      rcases hp.dvd_mul.mp hdiv with h1 | h2
      · rcases h1 with ⟨m, hm⟩
        rcases m with _ | _ | m
        · simp at hm
        · omega
        · have : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
          omega
      · exact ih (by omega) h2
  have hndvd_mid : ¬ p ∣ (2 * p - 1).choose (p - 1) := by
    have h := hndvd_choose (p - 1) (by omega)
    rwa [show p + (p - 1) = 2 * p - 1 by omega] at h
  have hndvd_cb : ¬ p ∣ (2 * p).choose p := by
    rw [hcb]
    intro h
    rcases hp.dvd_mul.mp h with h2 | hc
    · have := Nat.le_of_dvd (by omega) h2
      omega
    · exact hndvd_mid hc
  have hgcd : Nat.gcd (2 * p) ((2 * p).choose p) = 2 := by
    have h2g : 2 ∣ Nat.gcd (2 * p) ((2 * p).choose p) :=
      Nat.dvd_gcd (dvd_mul_right 2 p) (by rw [hcb]; exact dvd_mul_right 2 _)
    rcases h2g with ⟨m, hm⟩
    have hmp : m ∣ p := by
      have h := Nat.gcd_dvd_left (2 * p) ((2 * p).choose p)
      rw [hm] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) h
    rcases hp.eq_one_or_self_of_dvd m hmp with hm1 | hmp_eq
    · rw [hm1] at hm; omega
    · rw [hmp_eq] at hm
      have h := Nat.gcd_dvd_right (2 * p) ((2 * p).choose p)
      rw [hm] at h
      exact absurd (dvd_trans (dvd_mul_left p 2) h) hndvd_cb
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [Nat.choose_one_right, hgcd, Nat.cast_mul, Nat.cast_ofNat, pow_one]
  constructor <;> field_simp

end OpenProofs.Erdos698
