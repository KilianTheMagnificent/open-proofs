import FormalConjectures.OEIS.«112521»

/-!
# `OeisA112521.conjecture`

Upstream: `OeisA112521.conjecture` (category research solved), `FormalConjectures/OEIS/112521.lean` line 84.
Proof idea: Define the degree-`d` polynomial
`polyP d = ∑ j ≤ d, C (choose (d - j) j) * (1 + X)^(d - 2*j) * (1 - X)^(2*j)` in `ℤ[X]`.
Pascal's identity gives the three-term recurrence `polyP (d + 2) = (1 + X) * polyP (d + 1) + (1 - X)^2 * polyP d`
with `natDegree (polyP d) ≤ d`, from which strong induction on `n + k` yields
`T n k = (polyP (n + k - 2)).coeff (k - 1)` for all `n, k ≥ 1`.
On the diagonal `n = k = m + 1`, the identity `(1 + X)^2 - (1 - X)^2 = 4 * X` gives a one-line
induction proving `choose (a + b) a * coeff ((1 + X)^(2*a) * (1 - X)^(2*b)) (a + b) = (-1)^b * choose (2*a) a * choose (2*b) b`,
which simplifies `(polyP (2*m)).coeff m` to the signed sum `signedSum m`.
Finally, an explicit integer telescoping certificate proves the positive-coefficient recurrence
`5 * (k + 3) * (k + 2) * signedSum (k + 3) = 2 * (2 * k + 5) * (k + 2) * signedSum (k + 2) + 4 * (4 * k + 9) * (4 * k + 7) * signedSum (k + 1)`,
showing `0 ≤ signedSum m` for all `m` so `Int.toNat` leaves the sum unchanged.
-/

open Nat Int Finset
open OeisA112521

namespace OpenProofs.OeisA112521

private def signedSum (m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1),
    (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) * ((2 * m - j).choose (m - j) : ℤ)

private lemma neg_one_pow_eq_ite (j : ℕ) :
    (-1 : ℤ) ^ j = if j % 2 = 0 then 1 else -1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    split_ifs <;> omega

private lemma a_succ_eq_toNat_signedSum (m : ℕ) :
    a (m + 1) = (signedSum m).toNat := by
  change (∑ j ∈ range (m + 1),
    let c1 : ℕ := (2 * j).choose j
    let c2Top : ℕ := 2 * (m + 1) - (j + 2)
    let c2Bot : ℕ := m + 1 - (j + 1)
    let c2 : ℕ := c2Top.choose c2Bot
    let termMagnitude : ℤ := (c1 : ℤ) * (c2 : ℤ)
    if j % 2 = 0 then termMagnitude else -termMagnitude).toNat = (signedSum m).toNat
  congr 1
  unfold signedSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have htop : 2 * (m + 1) - (j + 2) = 2 * m - j := by omega
  have hbot : m + 1 - (j + 1) = m - j := by omega
  dsimp only
  rw [htop, hbot, neg_one_pow_eq_ite]
  split_ifs <;> ring

/- ### Binomial identities -/

private lemma centralBinom_succ (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h1 : (2 * n + 2) * (2 * n + 1).choose n = (2 * n + 2).choose (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq (2 * n + 1) n
  have h2 : (2 * n).choose n * (2 * n + 1) = (2 * n + 1).choose n * (2 * n + 1 - n) :=
    Nat.choose_mul_succ_eq (2 * n) n
  have hsub : 2 * n + 1 - n = n + 1 := by omega
  rw [hsub] at h2
  have h3 : (n + 1) * ((n + 1) * (2 * (n + 1)).choose (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * (2 * n).choose n) := by
    have heq : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [heq]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h3

private lemma choose_step_right (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  linarith [Nat.choose_succ_right_eq n k]

private lemma choose_step_top (n k : ℕ) :
    (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
  linarith [Nat.choose_mul_succ_eq n k]

private lemma choose_step_both (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  linarith [Nat.add_one_mul_choose_eq n k]

private lemma two_mul_choose_two (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    linarith

private lemma choose_diag_mul (m j : ℕ) (hj : j ≤ m) :
    (2 * m - j).choose j * (2 * m - 2 * j).choose (m - j) =
      m.choose j * (2 * m - j).choose (m - j) := by
  have h1 : (2 * m - j).choose m * m.choose j =
      (2 * m - j).choose j * (2 * m - j - j).choose (m - j) :=
    Nat.choose_mul hj
  have hsymm : (2 * m - j).choose m = (2 * m - j).choose (m - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hsub : 2 * m - j - j = 2 * m - 2 * j := by omega
  rw [hsymm, hsub] at h1
  linarith

/- ### Part A: Non-negativity of `signedSum m` via telescoping recurrence -/

private def termF (m j : ℕ) : ℤ :=
  if j ≤ m then
    (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) * ((2 * m - j).choose (m - j) : ℤ)
  else 0

private def certH (k j : ℕ) : ℤ :=
  if j ≤ k + 3 then
    (-1 : ℤ) ^ (j + 1) * (j : ℤ) * ((j : ℤ) - 2) * (6 * (k : ℤ) + 13 - (j : ℤ)) *
      ((2 * j).choose j : ℤ) * ((2 * k + 3 - j).choose (k + 3 - j) : ℤ)
  else 0

private lemma telescope_pt (k j : ℕ) (hj : j ≤ k + 3) :
    ((k : ℤ) + 1) * (
      5 * ((k : ℤ) + 3) * ((k : ℤ) + 2) * termF (k + 3) j -
      2 * (2 * (k : ℤ) + 5) * ((k : ℤ) + 2) * termF (k + 2) j -
      4 * (4 * (k : ℤ) + 9) * (4 * (k : ℤ) + 7) * termF (k + 1) j) =
    certH k (j + 1) - certH k j := by
  by_cases h3 : j = k + 3
  · subst h3
    simp only [termF, certH, le_refl, ↓reduceIte,
      show ¬ (k + 3 ≤ k + 2) by omega,
      show ¬ (k + 3 ≤ k + 1) by omega,
      show ¬ (k + 3 + 1 ≤ k + 3) by omega,
      show k + 3 - (k + 3) = 0 by omega,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    push_cast
    rw [pow_succ]
    ring
  · by_cases h2 : j = k + 2
    · subst h2
      simp only [termF, certH,
        show k + 2 ≤ k + 3 by omega,
        show k + 2 ≤ k + 2 by omega,
        show ¬ (k + 2 ≤ k + 1) by omega,
        show k + 2 + 1 ≤ k + 3 by omega,
        ↓reduceIte]
      have hc1 : (2 * (k + 3) - (k + 2)).choose (k + 3 - (k + 2)) = k + 4 := by
        rw [show 2 * (k + 3) - (k + 2) = k + 4 by omega,
            show k + 3 - (k + 2) = 1 by omega, Nat.choose_one_right]
      have hc2 : (2 * (k + 2) - (k + 2)).choose (k + 2 - (k + 2)) = 1 := by
        rw [show k + 2 - (k + 2) = 0 by omega, Nat.choose_zero_right]
      have hc3 : (2 * k + 3 - (k + 2 + 1)).choose (k + 3 - (k + 2 + 1)) = 1 := by
        rw [show k + 3 - (k + 2 + 1) = 0 by omega, Nat.choose_zero_right]
      have hc4 : (2 * k + 3 - (k + 2)).choose (k + 3 - (k + 2)) = k + 1 := by
        rw [show 2 * k + 3 - (k + 2) = k + 1 by omega,
            show k + 3 - (k + 2) = 1 by omega, Nat.choose_one_right]
      rw [hc1, hc2, hc3, hc4]
      have hcb : (((k + 2) + 1 : ℕ) : ℤ) * ((2 * (k + 2 + 1)).choose (k + 2 + 1) : ℤ) =
          (2 * (2 * (k + 2) + 1) : ℤ) * ((2 * (k + 2)).choose (k + 2) : ℤ) := by
        exact_mod_cast centralBinom_succ (k + 2)
      have hM : ((k : ℤ) + 3) ≠ 0 := by positivity
      apply mul_left_cancel₀ hM
      have hcb' : ((k : ℤ) + 3) * ((2 * (k + 2 + 1)).choose (k + 2 + 1) : ℤ) =
          (2 * (2 * (k : ℤ) + 5)) * ((2 * (k + 2)).choose (k + 2) : ℤ) := by
        push_cast at hcb ⊢
        linarith
      push_cast
      rw [show (-1 : ℤ) ^ (k + 2 + 1 + 1) = (-1 : ℤ) ^ (k + 2) * (-1) * (-1) by
            rw [pow_succ, pow_succ],
          show (-1 : ℤ) ^ (k + 2 + 1) = (-1 : ℤ) ^ (k + 2) * (-1) by rw [pow_succ]]
      linear_combination
        -(((-1 : ℤ) ^ (k + 2)) * ((k : ℤ) + 3) * ((k : ℤ) + 1) * (5 * (k : ℤ) + 10)) * hcb'
    · by_cases h1 : j = k + 1
      · subst h1
        simp only [termF, certH,
          show k + 1 ≤ k + 3 by omega,
          show k + 1 ≤ k + 2 by omega,
          show k + 1 ≤ k + 1 by omega,
          show k + 1 + 1 ≤ k + 3 by omega,
          ↓reduceIte]
        rw [show 2 * (k + 3) - (k + 1) = k + 5 by omega,
            show k + 3 - (k + 1) = 2 by omega,
            show 2 * (k + 2) - (k + 1) = k + 3 by omega,
            show k + 2 - (k + 1) = 1 by omega,
            show k + 1 - (k + 1) = 0 by omega,
            show 2 * k + 3 - (k + 1 + 1) = k + 1 by omega,
            show k + 3 - (k + 1 + 1) = 1 by omega,
            show 2 * k + 3 - (k + 1) = k + 2 by omega]
        simp only [Nat.choose_one_right, Nat.choose_zero_right]
        have hc1 : 2 * ((k + 5).choose 2 : ℤ) = ((k : ℤ) + 5) * ((k : ℤ) + 4) := by
          have := two_mul_choose_two (k + 5)
          rw [show k + 5 - 1 = k + 4 by omega] at this
          exact_mod_cast this
        have hc5 : 2 * ((k + 2).choose 2 : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
          have := two_mul_choose_two (k + 2)
          rw [show k + 2 - 1 = k + 1 by omega] at this
          exact_mod_cast this
        have hcb : (((k + 1) + 1 : ℕ) : ℤ) * ((2 * (k + 1 + 1)).choose (k + 1 + 1) : ℤ) =
            (2 * (2 * (k + 1) + 1) : ℤ) * ((2 * (k + 1)).choose (k + 1) : ℤ) := by
          exact_mod_cast centralBinom_succ (k + 1)
        have hcb' : ((k : ℤ) + 2) * ((2 * (k + 1 + 1)).choose (k + 1 + 1) : ℤ) =
            (2 * (2 * (k : ℤ) + 3)) * ((2 * (k + 1)).choose (k + 1) : ℤ) := by
          push_cast at hcb ⊢
          linarith
        have hM : (2 : ℤ) * ((k : ℤ) + 2) ≠ 0 := by positivity
        apply mul_left_cancel₀ hM
        push_cast
        rw [show (-1 : ℤ) ^ (k + 1 + 1 + 1) = (-1 : ℤ) ^ (k + 1) * (-1) * (-1) by
              rw [pow_succ, pow_succ],
            show (-1 : ℤ) ^ (k + 1 + 1) = (-1 : ℤ) ^ (k + 1) * (-1) by rw [pow_succ]]
        linear_combination
          (((k : ℤ) + 2) * ((k : ℤ) + 1) * 5 * ((k : ℤ) + 3) * ((k : ℤ) + 2) *
            (-1 : ℤ) ^ (k + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ)) * hc1
          - (2 * (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 2) * (k : ℤ) *
              (5 * (k : ℤ) + 11) * ((k : ℤ) + 1)) * hcb'
          - (((k : ℤ) + 2) * (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 1) * ((k : ℤ) - 1) *
              (5 * (k : ℤ) + 12) * ((2 * (k + 1)).choose (k + 1) : ℤ)) * hc5
      · have hjk : j ≤ k := by omega
        obtain ⟨r, rfl⟩ : ∃ r, k = j + r := ⟨k - j, by omega⟩
        simp only [termF, certH,
          show j ≤ j + r + 3 by omega,
          show j ≤ j + r + 2 by omega,
          show j ≤ j + r + 1 by omega,
          show j + 1 ≤ j + r + 3 by omega,
          ↓reduceIte]
        rw [show 2 * (j + r + 3) - j = j + 2 * r + 6 by omega,
            show j + r + 3 - j = r + 3 by omega,
            show 2 * (j + r + 2) - j = j + 2 * r + 4 by omega,
            show j + r + 2 - j = r + 2 by omega,
            show 2 * (j + r + 1) - j = j + 2 * r + 2 by omega,
            show j + r + 1 - j = r + 1 by omega,
            show 2 * (j + r) + 3 - (j + 1) = j + 2 * r + 2 by omega,
            show j + r + 3 - (j + 1) = r + 2 by omega,
            show 2 * (j + r) + 3 - j = j + 2 * r + 3 by omega]
        set B1 : ℤ := ((2 * j).choose j : ℤ)
        set B2 : ℤ := ((j + 2 * r + 2).choose (r + 1) : ℤ)
        have hB1 : ((j : ℤ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℤ) =
            (2 * (2 * (j : ℤ) + 1)) * B1 := by
          dsimp only [B1]
          exact_mod_cast centralBinom_succ j
        have hC_r2 : ((r : ℤ) + 2) * ((j + 2 * r + 2).choose (r + 2) : ℤ) =
            ((j : ℤ) + (r : ℤ) + 1) * B2 := by
          have h := choose_step_right (j + 2 * r + 2) (r + 1)
          rw [show j + 2 * r + 2 - (r + 1) = j + r + 1 by omega] at h
          dsimp only [B2]
          exact_mod_cast h
        have hC_r3 : ((r : ℤ) + 3) * ((r : ℤ) + 2) * ((j + 2 * r + 3).choose (r + 3) : ℤ) =
            ((j : ℤ) + 2 * (r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 1) * B2 := by
          have h1 := choose_step_both (j + 2 * r + 2) (r + 2)
          have h1' : ((r : ℤ) + 3) * ((j + 2 * r + 3).choose (r + 3) : ℤ) =
              ((j : ℤ) + 2 * (r : ℤ) + 3) * ((j + 2 * r + 2).choose (r + 2) : ℤ) := by
            exact_mod_cast h1
          linear_combination ((r : ℤ) + 2) * h1' + ((j : ℤ) + 2 * (r : ℤ) + 3) * hC_r2
        have hC_42 : ((r : ℤ) + 2) * ((j : ℤ) + (r : ℤ) + 2) *
            ((j + 2 * r + 4).choose (r + 2) : ℤ) =
            ((j : ℤ) + 2 * (r : ℤ) + 4) * ((j : ℤ) + 2 * (r : ℤ) + 3) * B2 := by
          have h1 := choose_step_top (j + 2 * r + 3) (r + 2)
          rw [show j + 2 * r + 3 + 1 - (r + 2) = j + r + 2 by omega] at h1
          have h2 := choose_step_both (j + 2 * r + 2) (r + 1)
          have h1' : ((j : ℤ) + (r : ℤ) + 2) * ((j + 2 * r + 4).choose (r + 2) : ℤ) =
              ((j : ℤ) + 2 * (r : ℤ) + 4) * ((j + 2 * r + 3).choose (r + 2) : ℤ) := by
            exact_mod_cast h1
          have h2' : ((r : ℤ) + 2) * ((j + 2 * r + 3).choose (r + 2) : ℤ) =
              ((j : ℤ) + 2 * (r : ℤ) + 3) * B2 := by
            dsimp only [B2]
            exact_mod_cast h2
          linear_combination ((r : ℤ) + 2) * h1' + ((j : ℤ) + 2 * (r : ℤ) + 4) * h2'
        have hC_63 : ((r : ℤ) + 3) * ((r : ℤ) + 2) * ((j : ℤ) + (r : ℤ) + 3) *
            ((j : ℤ) + (r : ℤ) + 2) * ((j + 2 * r + 6).choose (r + 3) : ℤ) =
            ((j : ℤ) + 2 * (r : ℤ) + 6) * ((j : ℤ) + 2 * (r : ℤ) + 5) *
              ((j : ℤ) + 2 * (r : ℤ) + 4) * ((j : ℤ) + 2 * (r : ℤ) + 3) * B2 := by
          have h1 := choose_step_top (j + 2 * r + 5) (r + 3)
          rw [show j + 2 * r + 5 + 1 - (r + 3) = j + r + 3 by omega] at h1
          have h2 := choose_step_both (j + 2 * r + 4) (r + 2)
          have h1' : ((j : ℤ) + (r : ℤ) + 3) * ((j + 2 * r + 6).choose (r + 3) : ℤ) =
              ((j : ℤ) + 2 * (r : ℤ) + 6) * ((j + 2 * r + 5).choose (r + 3) : ℤ) := by
            exact_mod_cast h1
          have h2' : ((r : ℤ) + 3) * ((j + 2 * r + 5).choose (r + 3) : ℤ) =
              ((j : ℤ) + 2 * (r : ℤ) + 5) * ((j + 2 * r + 4).choose (r + 2) : ℤ) := by
            exact_mod_cast h2
          linear_combination
            ((r : ℤ) + 3) * ((r : ℤ) + 2) * ((j : ℤ) + (r : ℤ) + 2) * h1'
            + ((j : ℤ) + 2 * (r : ℤ) + 6) * ((r : ℤ) + 2) * ((j : ℤ) + (r : ℤ) + 2) * h2'
            + ((j : ℤ) + 2 * (r : ℤ) + 6) * ((j : ℤ) + 2 * (r : ℤ) + 5) * hC_42
        have hM : ((j : ℤ) + 1) * ((r : ℤ) + 3) * ((r : ℤ) + 2) *
            ((j : ℤ) + (r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 2) ≠ 0 := by positivity
        apply mul_left_cancel₀ hM
        push_cast
        rw [show (-1 : ℤ) ^ (j + 1 + 1) = (-1 : ℤ) ^ j * (-1) * (-1) by
              rw [pow_succ, pow_succ],
            show (-1 : ℤ) ^ (j + 1) = (-1 : ℤ) ^ j * (-1) by rw [pow_succ]]
        set s : ℤ := (-1 : ℤ) ^ j
        linear_combination
          (((j : ℤ) + (r : ℤ) + 1) * 5 * ((j : ℤ) + (r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 2) *
            ((j : ℤ) + 1) * s * B1) * hC_63
          - (((j : ℤ) + (r : ℤ) + 1) * 2 * (2 * ((j : ℤ) + (r : ℤ)) + 5) *
              ((j : ℤ) + (r : ℤ) + 2) * ((j : ℤ) + 1) * ((r : ℤ) + 3) *
              ((j : ℤ) + (r : ℤ) + 3) * s * B1) * hC_42
          - (s * ((j : ℤ) + 1) * ((j : ℤ) - 1) * (6 * ((j : ℤ) + (r : ℤ)) + 12 - (j : ℤ)) *
              ((r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 2) *
              ((r : ℤ) + 2) * ((j + 2 * r + 2).choose (r + 2) : ℤ)) * hB1
          - (s * ((j : ℤ) + 1) * ((j : ℤ) - 1) * (6 * ((j : ℤ) + (r : ℤ)) + 12 - (j : ℤ)) *
              ((r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 2) *
              (2 * (2 * (j : ℤ) + 1)) * B1) * hC_r2
          - (s * (j : ℤ) * ((j : ℤ) - 2) * (6 * ((j : ℤ) + (r : ℤ)) + 13 - (j : ℤ)) *
              ((j : ℤ) + 1) * ((j : ℤ) + (r : ℤ) + 3) * ((j : ℤ) + (r : ℤ) + 2) * B1) * hC_r3

private lemma sum_termF_eq_signedSum {m N : ℕ} (h : m + 1 ≤ N) :
    ∑ j ∈ range N, termF m j = signedSum m := by
  unfold signedSum
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp [termF, show j ≤ m by omega]
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [termF, show ¬ (j ≤ m) by omega]

private lemma signedSum_rec (k : ℕ) :
    5 * ((k : ℤ) + 3) * ((k : ℤ) + 2) * signedSum (k + 3) =
      2 * (2 * (k : ℤ) + 5) * ((k : ℤ) + 2) * signedSum (k + 2) +
      4 * (4 * (k : ℤ) + 9) * (4 * (k : ℤ) + 7) * signedSum (k + 1) := by
  have hsum :
      ∑ j ∈ range (k + 4),
        ((k : ℤ) + 1) * (
          5 * ((k : ℤ) + 3) * ((k : ℤ) + 2) * termF (k + 3) j -
          2 * (2 * (k : ℤ) + 5) * ((k : ℤ) + 2) * termF (k + 2) j -
          4 * (4 * (k : ℤ) + 9) * (4 * (k : ℤ) + 7) * termF (k + 1) j) =
      ∑ j ∈ range (k + 4), (certH k (j + 1) - certH k j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact telescope_pt k j (by omega)
  have hrhs : ∑ j ∈ range (k + 4), (certH k (j + 1) - certH k j) = 0 := by
    rw [Finset.sum_range_sub (certH k) (k + 4)]
    have h0 : certH k 0 = 0 := by simp [certH]
    have h1 : certH k (k + 4) = 0 := by
      simp [certH, show ¬ (k + 4 ≤ k + 3) by omega]
    rw [h0, h1, sub_self]
  rw [hrhs] at hsum
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  rw [sum_termF_eq_signedSum (show k + 3 + 1 ≤ k + 4 by omega),
      sum_termF_eq_signedSum (show k + 2 + 1 ≤ k + 4 by omega),
      sum_termF_eq_signedSum (show k + 1 + 1 ≤ k + 4 by omega)] at hsum
  have hk : ((k : ℤ) + 1) ≠ 0 := by positivity
  have hzero :
      5 * ((k : ℤ) + 3) * ((k : ℤ) + 2) * signedSum (k + 3) -
      2 * (2 * (k : ℤ) + 5) * ((k : ℤ) + 2) * signedSum (k + 2) -
      4 * (4 * (k : ℤ) + 9) * (4 * (k : ℤ) + 7) * signedSum (k + 1) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hk
  linarith

private lemma signedSum_nonneg (m : ℕ) : 0 ≤ signedSum m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have hrec := signedSum_rec k
      have h1 : 0 ≤ signedSum (k + 1) := ih (k + 1) (by omega)
      have h2 : 0 ≤ signedSum (k + 2) := ih (k + 2) (by omega)
      have hc1 : (0 : ℤ) ≤ 2 * (2 * (k : ℤ) + 5) * ((k : ℤ) + 2) := by positivity
      have hc2 : (0 : ℤ) ≤ 4 * (4 * (k : ℤ) + 9) * (4 * (k : ℤ) + 7) := by positivity
      have hl : (0 : ℤ) < 5 * ((k : ℤ) + 3) * ((k : ℤ) + 2) := by positivity
      nlinarith

/- ### Part B: `T (m + 1) (m + 1) = signedSum m` via polynomial recurrence -/

private noncomputable def polyP (d : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range (d + 1),
    Polynomial.C (((d - j).choose j : ℕ) : ℤ) *
      (1 + Polynomial.X) ^ (d - 2 * j) * (1 - Polynomial.X) ^ (2 * j)

private lemma polyP_zero : polyP 0 = 1 := by
  simp [polyP]

private lemma polyP_one : polyP 1 = 1 + Polynomial.X := by
  simp [polyP, Finset.sum_range_succ]

private lemma natDegree_one_add_X : (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
  rw [add_comm]
  exact le_of_eq (Polynomial.natDegree_X_add_C 1)

private lemma natDegree_one_sub_X : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
  have h : (1 - Polynomial.X : Polynomial ℤ) = -(Polynomial.X + Polynomial.C (-1)) := by
    simp [sub_eq_add_neg]
  rw [h, Polynomial.natDegree_neg]
  exact le_of_eq (Polynomial.natDegree_X_add_C (-1))

private lemma polyP_natDegree_le (d : ℕ) : (polyP d).natDegree ≤ d := by
  unfold polyP
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases h : 2 * j ≤ d
  · calc
      (Polynomial.C (((d - j).choose j : ℕ) : ℤ) *
          (1 + Polynomial.X) ^ (d - 2 * j) * (1 - Polynomial.X) ^ (2 * j)).natDegree
        ≤ (Polynomial.C (((d - j).choose j : ℕ) : ℤ) *
            (1 + Polynomial.X) ^ (d - 2 * j)).natDegree +
          ((1 - Polynomial.X : Polynomial ℤ) ^ (2 * j)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (((d - j).choose j : ℕ) : ℤ)).natDegree +
            ((1 + Polynomial.X : Polynomial ℤ) ^ (d - 2 * j)).natDegree) +
          ((1 - Polynomial.X : Polynomial ℤ) ^ (2 * j)).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (0 + (d - 2 * j) * 1) + (2 * j) * 1 := by
            have h0 : (Polynomial.C (((d - j).choose j : ℕ) : ℤ)).natDegree = 0 :=
              Polynomial.natDegree_C _
            have h1 := Polynomial.natDegree_pow_le_of_le (d - 2 * j) natDegree_one_add_X
            have h2 := Polynomial.natDegree_pow_le_of_le (2 * j) natDegree_one_sub_X
            omega
      _ = d := by omega
  · have hlt : d - j < j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma polyP_coeff_eq_zero {d r : ℕ} (h : d < r) : (polyP d).coeff r = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyP_natDegree_le d) h)

private lemma polyP_rec (d : ℕ) :
    polyP (d + 2) =
      (1 + Polynomial.X) * polyP (d + 1) + (1 - Polynomial.X) ^ 2 * polyP d := by
  unfold polyP
  rw [Finset.sum_range_succ' _ (d + 2)]
  rw [Finset.sum_range_succ _ (d + 1)]
  have htop :
      Polynomial.C (((d + 2 - (d + 1 + 1)).choose (d + 1 + 1) : ℕ) : ℤ) *
        (1 + Polynomial.X) ^ (d + 2 - 2 * (d + 1 + 1)) *
        (1 - Polynomial.X) ^ (2 * (d + 1 + 1)) = 0 := by
    have hlt : d + 2 - (d + 1 + 1) < d + 1 + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [htop, add_zero]
  rw [Finset.sum_range_succ' _ (d + 1)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have h0 :
      Polynomial.C (((d + 2 - 0).choose 0 : ℕ) : ℤ) *
        (1 + Polynomial.X) ^ (d + 2 - 2 * 0) * (1 - Polynomial.X) ^ (2 * 0) =
      (1 + Polynomial.X) *
        (Polynomial.C (((d + 1 - 0).choose 0 : ℕ) : ℤ) *
          (1 + Polynomial.X) ^ (d + 1 - 2 * 0) * (1 - Polynomial.X) ^ (2 * 0)) := by
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul,
      mul_zero, pow_zero, mul_one]
    rw [_root_.pow_succ']
  rw [h0]
  have hsum :
      ∑ j ∈ range (d + 1),
        Polynomial.C (((d + 2 - (j + 1)).choose (j + 1) : ℕ) : ℤ) *
          (1 + Polynomial.X) ^ (d + 2 - 2 * (j + 1)) *
          (1 - Polynomial.X) ^ (2 * (j + 1)) =
      (∑ j ∈ range (d + 1),
        (1 + Polynomial.X) *
          (Polynomial.C (((d + 1 - (j + 1)).choose (j + 1) : ℕ) : ℤ) *
            (1 + Polynomial.X) ^ (d + 1 - 2 * (j + 1)) *
            (1 - Polynomial.X) ^ (2 * (j + 1)))) +
      (∑ j ∈ range (d + 1),
        (1 - Polynomial.X) ^ 2 *
          (Polynomial.C (((d - j).choose j : ℕ) : ℤ) *
            (1 + Polynomial.X) ^ (d - 2 * j) *
            (1 - Polynomial.X) ^ (2 * j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    by_cases h1 : 2 * j + 1 ≤ d
    · have hc : (d + 2 - (j + 1)).choose (j + 1) =
          (d - j).choose j + (d - j).choose (j + 1) := by
        rw [show d + 2 - (j + 1) = (d - j) + 1 by omega]
        exact Nat.choose_succ_succ' (d - j) j
      rw [hc, show d + 1 - (j + 1) = d - j by omega]
      push_cast
      rw [map_add]
      have he1 : d + 2 - 2 * (j + 1) = d - 2 * j := by omega
      have he2 : d + 2 - 2 * (j + 1) = (d + 1 - 2 * (j + 1)) + 1 := by omega
      have he3 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [add_mul, add_mul, add_comm]
      congr 1
      · rw [he2, _root_.pow_succ']; ring
      · rw [he1, he3, pow_add]; ring
    · by_cases h2 : 2 * j = d
      · rw [show d + 2 - (j + 1) = j + 1 by omega,
            show d + 1 - (j + 1) = j by omega,
            show d - j = j by omega,
            show d + 2 - 2 * (j + 1) = 0 by omega,
            show d - 2 * j = 0 by omega,
            Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
        simp only [Nat.choose_self, Nat.cast_one, Nat.cast_zero, map_one, map_zero, zero_mul,
          mul_zero, zero_add, one_mul, pow_zero, show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      · have hlt1 : d + 2 - (j + 1) < j + 1 := by omega
        have hlt2 : d + 1 - (j + 1) < j + 1 := by omega
        have hlt3 : d - j < j := by omega
        rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2,
            Nat.choose_eq_zero_of_lt hlt3]
        simp
  rw [hsum]
  ring

private lemma T_eq_polyP_coeff (n k : ℕ) :
    T n k = if n = 0 ∨ k = 0 then 0 else (polyP (n + k - 2)).coeff (k - 1) := by
  induction hs : n + k using Nat.strong_induction_on generalizing n k with
  | h s ih =>
    subst hs
    by_cases h0 : n = 0 ∨ k = 0
    · rw [T]
      simp [h0]
    · push Not at h0
      obtain ⟨hn, hk⟩ := h0
      by_cases h11 : n = 1 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := h11
        rw [T]
        simp [polyP_zero]
      · by_cases h12 : n = 1 ∧ k = 2
        · obtain ⟨rfl, rfl⟩ := h12
          rw [T]
          have hT11 : T 1 1 = 1 := by rw [T]; simp
          have hT10 : T 1 0 = 0 := by rw [T]; simp
          have hT01 : T 0 1 = 0 := by rw [T]; simp
          have hT02 : T 0 2 = 0 := by rw [T]; simp
          simp [hT11, hT10, hT01, hT02, polyP_one, Polynomial.coeff_one]
        · by_cases h21 : n = 2 ∧ k = 1
          · obtain ⟨rfl, rfl⟩ := h21
            rw [T]
            have hT11 : T 1 1 = 1 := by rw [T]; simp
            have hT20 : T 2 0 = 0 := by rw [T]; simp
            have hT10 : T 1 0 = 0 := by rw [T]; simp
            have hT01 : T 0 1 = 0 := by rw [T]; simp
            simp [hT11, hT20, hT10, hT01, polyP_one]
          · have hge4 : 4 ≤ n + k := by omega
            rw [T]
            have hnot0 : ¬ (n = 0 ∨ k = 0) := by omega
            simp only [hnot0, h11, ↓reduceIte]
            rw [ih (n + (k - 2)) (by omega) n (k - 2) rfl,
                ih (n + (k - 1)) (by omega) n (k - 1) rfl,
                ih ((n - 1) + (k - 1)) (by omega) (n - 1) (k - 1) rfl,
                ih ((n - 1) + k) (by omega) (n - 1) k rfl,
                ih ((n - 2) + k) (by omega) (n - 2) k rfl]
            set d : ℕ := n + k - 4
            have hd2 : n + k - 2 = d + 2 := by omega
            have hd1 : n + k - 3 = d + 1 := by omega
            rw [hd2, polyP_rec d]
            have hexp :
                (1 + Polynomial.X) * polyP (d + 1) + (1 - Polynomial.X) ^ 2 * polyP d =
                  Polynomial.X ^ 2 * polyP d + Polynomial.X * polyP (d + 1) -
                  Polynomial.C 2 * (Polynomial.X * polyP d) +
                  polyP (d + 1) + polyP d := by
              have hC2 : (Polynomial.C 2 : Polynomial ℤ) = 2 := rfl
              rw [hC2]; ring
            rw [hexp]
            simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have t1 : (if n = 0 ∨ k - 2 = 0 then (0 : ℤ)
                else (polyP (n + (k - 2) - 2)).coeff (k - 2 - 1)) =
                (Polynomial.X ^ 2 * polyP d).coeff (k - 1) := by
              rw [Polynomial.coeff_X_pow_mul']
              by_cases hk2 : k ≤ 2
              · simp [show k - 2 = 0 by omega, show ¬ (2 ≤ k - 1) by omega]
              · have h1 : ¬ (n = 0 ∨ k - 2 = 0) := by omega
                have h2 : 2 ≤ k - 1 := by omega
                simp only [h1, h2, ↓reduceIte]
                rw [show n + (k - 2) - 2 = d by omega, show k - 2 - 1 = k - 1 - 2 by omega]
            have t2 : (if n = 0 ∨ k - 1 = 0 then (0 : ℤ)
                else (polyP (n + (k - 1) - 2)).coeff (k - 1 - 1)) =
                (Polynomial.X * polyP (d + 1)).coeff (k - 1) := by
              by_cases hk1 : k = 1
              · subst hk1; simp
              · have h1 : ¬ (n = 0 ∨ k - 1 = 0) := by omega
                simp only [h1, ↓reduceIte]
                rw [show k - 1 = (k - 2) + 1 by omega, Polynomial.coeff_X_mul,
                    show n + (k - 2 + 1) - 2 = d + 1 by omega,
                    show k - 2 + 1 - 1 = k - 2 by omega]
            have t3 : (if n - 1 = 0 ∨ k - 1 = 0 then (0 : ℤ)
                else (polyP (n - 1 + (k - 1) - 2)).coeff (k - 1 - 1)) =
                (Polynomial.X * polyP d).coeff (k - 1) := by
              by_cases hk1 : k = 1
              · subst hk1; simp
              · by_cases hn1 : n = 1
                · subst hn1
                  simp only [Nat.sub_self, true_or, ↓reduceIte]
                  rw [show k - 1 = (k - 2) + 1 by omega, Polynomial.coeff_X_mul]
                  exact (polyP_coeff_eq_zero (by omega)).symm
                · have h1 : ¬ (n - 1 = 0 ∨ k - 1 = 0) := by omega
                  simp only [h1, ↓reduceIte]
                  rw [show k - 1 = (k - 2) + 1 by omega, Polynomial.coeff_X_mul,
                      show n - 1 + (k - 2 + 1) - 2 = d by omega,
                      show k - 2 + 1 - 1 = k - 2 by omega]
            have t4 : (if n - 1 = 0 ∨ k = 0 then (0 : ℤ)
                else (polyP (n - 1 + k - 2)).coeff (k - 1)) =
                (polyP (d + 1)).coeff (k - 1) := by
              by_cases hn1 : n = 1
              · subst hn1
                simp only [Nat.sub_self, true_or, ↓reduceIte]
                exact (polyP_coeff_eq_zero (by omega)).symm
              · have h1 : ¬ (n - 1 = 0 ∨ k = 0) := by omega
                simp only [h1, ↓reduceIte]
                rw [show n - 1 + k - 2 = d + 1 by omega]
            have t5 : (if n - 2 = 0 ∨ k = 0 then (0 : ℤ)
                else (polyP (n - 2 + k - 2)).coeff (k - 1)) =
                (polyP d).coeff (k - 1) := by
              by_cases hn2 : n ≤ 2
              · simp only [show n - 2 = 0 by omega, true_or, ↓reduceIte]
                exact (polyP_coeff_eq_zero (by omega)).symm
              · have h1 : ¬ (n - 2 = 0 ∨ k = 0) := by omega
                simp only [h1, ↓reduceIte]
                rw [show n - 2 + k - 2 = d by omega]
            rw [t1, t2, t3, t4, t5]

private lemma coeff_pair_identity (a b : ℕ) :
    ((a + b).choose a : ℤ) *
      (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) * (1 - Polynomial.X) ^ (2 * b)).coeff (a + b)) =
    (-1 : ℤ) ^ b * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ) := by
  induction a generalizing b with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero, pow_zero]
    have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ (2 * b) =
        (Polynomial.X + Polynomial.C (-1)) ^ (2 * b) := by
      have h1 : (1 - Polynomial.X : Polynomial ℤ) = -(Polynomial.X + Polynomial.C (-1)) := by
        simp [sub_eq_add_neg]
      rw [h1, pow_mul, neg_sq, ← pow_mul]
    rw [hpow, Polynomial.coeff_X_add_C_pow, show 2 * b - b = b by omega]
    ring
  | succ a ih =>
    have hpoly :
        (1 + Polynomial.X : Polynomial ℤ) ^ (2 * (a + 1)) * (1 - Polynomial.X) ^ (2 * b) -
        (1 + Polynomial.X) ^ (2 * a) * (1 - Polynomial.X) ^ (2 * (b + 1)) =
        Polynomial.C 4 * (Polynomial.X *
          ((1 + Polynomial.X) ^ (2 * a) * (1 - Polynomial.X) ^ (2 * b))) := by
      have hC4 : (Polynomial.C 4 : Polynomial ℤ) = 4 := rfl
      rw [hC4, show 2 * (a + 1) = 2 * a + 2 by omega,
          show 2 * (b + 1) = 2 * b + 2 by omega, pow_add, pow_add]
      ring
    have hcoeff :
        (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (a + 1)) *
            (1 - Polynomial.X) ^ (2 * b)).coeff (a + 1 + b)) =
        (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
            (1 - Polynomial.X) ^ (2 * (b + 1))).coeff (a + (b + 1))) +
        4 * (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
            (1 - Polynomial.X) ^ (2 * b)).coeff (a + b)) := by
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff (a + b + 1)) hpoly
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at hc
      rw [show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega]
      linarith
    have ha_pos : ((a : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ ha_pos
    have hch1 : ((a : ℤ) + 1) * ((a + 1 + b).choose (a + 1) : ℤ) =
        ((a : ℤ) + (b : ℤ) + 1) * ((a + b).choose a : ℤ) := by
      have := choose_step_both (a + b) a
      rw [show a + 1 + b = a + b + 1 by omega]
      exact_mod_cast this
    have hch2 : ((b : ℤ) + 1) * ((a + (b + 1)).choose a : ℤ) =
        ((a : ℤ) + (b : ℤ) + 1) * ((a + b).choose a : ℤ) := by
      have := choose_step_top (a + b) a
      rw [show a + b + 1 - a = b + 1 by omega] at this
      rw [show a + (b + 1) = a + b + 1 by omega]
      exact_mod_cast this
    have hcb_a : ((a : ℤ) + 1) * ((2 * (a + 1)).choose (a + 1) : ℤ) =
        2 * (2 * (a : ℤ) + 1) * ((2 * a).choose a : ℤ) := by
      exact_mod_cast centralBinom_succ a
    have hcb_b : ((b : ℤ) + 1) * ((2 * (b + 1)).choose (b + 1) : ℤ) =
        2 * (2 * (b : ℤ) + 1) * ((2 * b).choose b : ℤ) := by
      exact_mod_cast centralBinom_succ b
    have ih1 := ih (b + 1)
    have ih0 := ih b
    rw [pow_succ] at ih1
    calc
      ((a : ℤ) + 1) * (((a + 1 + b).choose (a + 1) : ℤ) *
          (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (a + 1)) *
            (1 - Polynomial.X) ^ (2 * b)).coeff (a + 1 + b)))
        = (((a : ℤ) + 1) * ((a + 1 + b).choose (a + 1) : ℤ)) *
          (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * (a + 1)) *
            (1 - Polynomial.X) ^ (2 * b)).coeff (a + 1 + b)) := by
            ring
      _ = ((a : ℤ) + (b : ℤ) + 1) * ((a + b).choose a : ℤ) *
          ((((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
              (1 - Polynomial.X) ^ (2 * (b + 1))).coeff (a + (b + 1))) +
          4 * (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
              (1 - Polynomial.X) ^ (2 * b)).coeff (a + b))) := by
            rw [hch1, hcoeff]
      _ = ((b : ℤ) + 1) * (((a + (b + 1)).choose a : ℤ) *
            (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
              (1 - Polynomial.X) ^ (2 * (b + 1))).coeff (a + (b + 1)))) +
          4 * ((a : ℤ) + (b : ℤ) + 1) * (((a + b).choose a : ℤ) *
            (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
              (1 - Polynomial.X) ^ (2 * b)).coeff (a + b))) := by
            linear_combination
              (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * a) *
                (1 - Polynomial.X) ^ (2 * (b + 1))).coeff (a + (b + 1))) *
                (-hch2)
      _ = ((b : ℤ) + 1) * (((-1 : ℤ) ^ b * (-1)) * ((2 * a).choose a : ℤ) *
            ((2 * (b + 1)).choose (b + 1) : ℤ)) +
          4 * ((a : ℤ) + (b : ℤ) + 1) * ((-1 : ℤ) ^ b * ((2 * a).choose a : ℤ) *
            ((2 * b).choose b : ℤ)) := by
            rw [ih1, ih0]
      _ = (-1 : ℤ) ^ b * ((2 * a).choose a : ℤ) *
            (-(((b : ℤ) + 1) * ((2 * (b + 1)).choose (b + 1) : ℤ)) +
              4 * ((a : ℤ) + (b : ℤ) + 1) * ((2 * b).choose b : ℤ)) := by ring
      _ = (-1 : ℤ) ^ b * ((2 * a).choose a : ℤ) *
            (-(2 * (2 * (b : ℤ) + 1) * ((2 * b).choose b : ℤ)) +
              4 * ((a : ℤ) + (b : ℤ) + 1) * ((2 * b).choose b : ℤ)) := by rw [hcb_b]
      _ = (-1 : ℤ) ^ b * (2 * (2 * (a : ℤ) + 1) * ((2 * a).choose a : ℤ)) *
            ((2 * b).choose b : ℤ) := by ring
      _ = (-1 : ℤ) ^ b * (((a : ℤ) + 1) * ((2 * (a + 1)).choose (a + 1) : ℤ)) *
            ((2 * b).choose b : ℤ) := by rw [← hcb_a]
      _ = ((a : ℤ) + 1) * ((-1 : ℤ) ^ b * ((2 * (a + 1)).choose (a + 1) : ℤ) *
            ((2 * b).choose b : ℤ)) := by ring

private lemma T_diag_eq_signedSum (m : ℕ) : T (m + 1) (m + 1) = signedSum m := by
  rw [T_eq_polyP_coeff (m + 1) (m + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
    show m + 1 + (m + 1) - 2 = 2 * m by omega,
    show m + 1 - 1 = m by omega]
  unfold polyP signedSum
  rw [← Polynomial.lcoeff_apply (R := ℤ), map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [← Finset.sum_subset (Finset.range_mono (show m + 1 ≤ 2 * m + 1 by omega))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hjm : j ≤ m := by omega
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have hch_pos : (m.choose j : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjm).ne'
    apply mul_left_cancel₀ hch_pos
    have hid := coeff_pair_identity (m - j) j
    rw [show m - j + j = m by omega,
        show 2 * (m - j) = 2 * m - 2 * j by omega] at hid
    have hsymm : m.choose (m - j) = m.choose j := Nat.choose_symm hjm
    rw [hsymm] at hid
    have hmul : ((2 * m - j).choose j : ℤ) * ((2 * m - 2 * j).choose (m - j) : ℤ) =
        (m.choose j : ℤ) * ((2 * m - j).choose (m - j) : ℤ) := by
      exact_mod_cast choose_diag_mul m j hjm
    set f : ℤ :=
      (((1 + Polynomial.X : Polynomial ℤ) ^ (2 * m - 2 * j) * (1 - Polynomial.X) ^ (2 * j)).coeff m)
    calc
      (m.choose j : ℤ) * (((2 * m - j).choose j : ℤ) * f)
        = ((2 * m - j).choose j : ℤ) * ((m.choose j : ℤ) * f) := by ring
      _ = ((2 * m - j).choose j : ℤ) *
          ((-1 : ℤ) ^ j * ((2 * m - 2 * j).choose (m - j) : ℤ) * ((2 * j).choose j : ℤ)) := by
            rw [hid]
      _ = (-1 : ℤ) ^ j * (((2 * m - j).choose j : ℤ) * ((2 * m - 2 * j).choose (m - j) : ℤ)) *
          ((2 * j).choose j : ℤ) := by ring
      _ = (-1 : ℤ) ^ j * ((m.choose j : ℤ) * ((2 * m - j).choose (m - j) : ℤ)) *
          ((2 * j).choose j : ℤ) := by rw [hmul]
      _ = (m.choose j : ℤ) * ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) *
          ((2 * m - j).choose (m - j) : ℤ)) := by ring
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    have hlt : 2 * m - j < j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem conjecture : ∀ (n : ℕ), n ≥ 1 → (a n : ℤ) = T n n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [a_succ_eq_toNat_signedSum, Int.toNat_of_nonneg (signedSum_nonneg m), T_diag_eq_signedSum]

end OpenProofs.OeisA112521
