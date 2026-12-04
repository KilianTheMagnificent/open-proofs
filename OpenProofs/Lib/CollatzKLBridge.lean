import OpenProofs.Lib.CollatzReachPow
import OpenProofs.Lib.CollatzKLCheck

/-!
# From block certificates to a lower bound for the numbers that reach `1`

Combines the kernel-checked blocks of `OpenProofs.Lib.CollatzKLCheck` with the general
Krasikov–Lagarias theorem `crp_krasikov_lagarias_nat` of `OpenProofs.Lib.CollatzReachPow`.
-/

namespace OpenProofs.Lib.CollatzKLCheck

open CollatzConjecture
open OpenProofs.Lib.CollatzReachPow

lemma kl_checkBelow_of_forall (P : ℕ → Bool) : ∀ n : ℕ, (∀ r < n, P r = true) →
    crpCheckBelow P n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show (crpCheckBelow P n && P n) = true
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]
    rfl

/-- A weight certificate modulo `3 * M3`, checked in `nb` blocks of `B` residues, gives
`C * x ^ (p / q)` numbers up to `x` that reach `1`. -/
theorem kl_bound_of_blocks (M3 D A2 A32 Wmax p q B nb : ℕ) (w : ℕ → ℕ)
    (hM3 : 3 ≤ M3) (hodd : M3 % 2 = 1) (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (hWmax : 0 < Wmax)
    (hA2 : A2 ^ q * 2 ^ p ≤ D ^ q) (hA32 : A32 ^ q * 2 ^ p ≤ 3 ^ p * D ^ q)
    (hB : 0 < B) (hcover : B * nb = 3 * M3)
    (hblocks : ∀ b < nb, klRange (klChk M3 D A2 A32 Wmax w) (B * b) B = true)
    (hstrict : D * w 1 < A2 * w 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
  have hall : ∀ r < 3 * M3, klChk M3 D A2 A32 Wmax w r = true := by
    intro r hr
    exact kl_all_of_blocks _ B nb hB hblocks r (by rw [hcover]; exact hr)
  have hforall : ∀ r < 3 * M3,
      w r ≤ Wmax ∧ D * w r ≤ A2 * w ((2 * r) % (3 * M3)) + A32 * crpD M3 w r := by
    intro r hr
    have hs := klChk_sound M3 D A2 A32 Wmax w r (hall r hr)
    unfold crpD crpLam
    exact hs
  have hcheck := kl_checkBelow_of_forall
    (fun r => decide (w r ≤ Wmax ∧ D * w r ≤ A2 * w ((2 * r) % (3 * M3)) + A32 * crpD M3 w r))
    (3 * M3) (fun r hr => decide_eq_true (hforall r hr))
  have hstrict1 : D * w 1 < A2 * w 2 + A32 * crpD M3 w 1 := by
    have h0 : crpD M3 w 1 = 0 := by
      unfold crpD
      rw [if_neg (by decide)]
    rw [h0, Nat.mul_zero, Nat.add_zero]
    exact hstrict
  exact crp_krasikov_lagarias_nat M3 hM3 hodd p q hp hq A2 A32 D Wmax hD hWmax hA2 hA32 w
    hcheck hstrict1

end OpenProofs.Lib.CollatzKLCheck
