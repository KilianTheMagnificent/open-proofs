import FormalConjectures.ErdosProblems.«690»
import OpenProofs.Results.Erdos.P690_erdos_690_variants_hasDensity

/-!
# `Erdos690.erdos_690`

Upstream: `Erdos690.erdos_690` (category research solved), `FormalConjectures/ErdosProblems/690.lean` line 62.
Proof idea: Take `k = 4` and the explicit density function
`d p = (1 / p) * erdos690_prob (erdos690_primesLt p) 3`, which satisfies
`(kthPrimeFactorSet 4 p).HasDensity (d p)` for every prime `p` by
`OpenProofs.Erdos690.erdos690_hasDensity_formula`. Evaluating `erdos690_prob` step by step over
the first seven primes `2, 3, 5, 7, 11, 13, 17` via the insertion recurrences gives
`d 13 = 31 / 5005`, `d 17 = 206 / 36465`, and `d 19 = 1308 / 230945`. Since
`d 17 < d 13` and `d 17 < d 19` with `13 ≤ 17 ≤ 19` all prime, `d` cannot be unimodal on the
primes.
-/

open Filter
open Erdos690

namespace OpenProofs.Erdos690

theorem erdos690_not_unimodal_of_dip {d : ℕ → ℝ} {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≤ p₂) (h23 : p₂ ≤ p₃)
    (hd1 : d p₂ < d p₁) (hd2 : d p₂ < d p₃) :
    ¬ IsUnimodalOnPrimes d := by
  rintro ⟨m, hm, hinc, hdec⟩
  rcases le_total m p₂ with hle | hle
  · have := hdec p₂ p₃ hp₂ hp₃ hle h23
    linarith
  · have := hinc p₁ p₂ hp₁ hp₂ h12 hle
    linarith

theorem erdos_690 :
    ¬ ∀ k ≥ 1, ∀ d : ℕ → ℝ,
      (∀ p, p.Prime → (kthPrimeFactorSet k p).HasDensity (d p)) → IsUnimodalOnPrimes d := by
  intro hall
  let d : ℕ → ℝ := fun p => (1 / (p : ℝ)) * erdos690_prob (erdos690_primesLt p) 3
  have hd : ∀ p, p.Prime → (kthPrimeFactorSet 4 p).HasDensity (d p) :=
    fun p hp => OpenProofs.Erdos690.erdos690_hasDensity_formula 4 p hp
  have huni : IsUnimodalOnPrimes d := hall 4 (by decide) d hd
  let F0 : Finset ℕ := ∅
  let F1 : Finset ℕ := insert 2 F0
  let F2 : Finset ℕ := insert 3 F1
  let F3 : Finset ℕ := insert 5 F2
  let F4 : Finset ℕ := insert 7 F3
  let F5 : Finset ℕ := insert 11 F4
  let F6 : Finset ℕ := insert 13 F5
  let F7 : Finset ℕ := insert 17 F6
  have hF5 : erdos690_primesLt 13 = F5 := by decide
  have hF6 : erdos690_primesLt 17 = F6 := by decide
  have hF7 : erdos690_primesLt 19 = F7 := by decide
  have h00 : erdos690_prob F0 0 = 1 := erdos690_prob_empty_zero
  have h01 : erdos690_prob F0 1 = 0 := erdos690_prob_empty_succ 0
  have h02 : erdos690_prob F0 2 = 0 := erdos690_prob_empty_succ 1
  have h03 : erdos690_prob F0 3 = 0 := erdos690_prob_empty_succ 2
  have h10 : erdos690_prob F1 0 = 1 / 2 :=
    (erdos690_prob_insert_zero (q := 2) (F := F0) (by decide)).trans (by norm_num [h00])
  have h11 : erdos690_prob F1 1 = 1 / 2 :=
    (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 0).trans (by norm_num [h00, h01])
  have h12 : erdos690_prob F1 2 = 0 :=
    (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 1).trans (by norm_num [h01, h02])
  have h13 : erdos690_prob F1 3 = 0 :=
    (erdos690_prob_insert_succ (q := 2) (F := F0) (by decide) 2).trans (by norm_num [h02, h03])
  have h20 : erdos690_prob F2 0 = 1 / 3 :=
    (erdos690_prob_insert_zero (q := 3) (F := F1) (by decide)).trans (by norm_num [h10])
  have h21 : erdos690_prob F2 1 = 1 / 2 :=
    (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 0).trans (by norm_num [h10, h11])
  have h22 : erdos690_prob F2 2 = 1 / 6 :=
    (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 1).trans (by norm_num [h11, h12])
  have h23 : erdos690_prob F2 3 = 0 :=
    (erdos690_prob_insert_succ (q := 3) (F := F1) (by decide) 2).trans (by norm_num [h12, h13])
  have h30 : erdos690_prob F3 0 = 4 / 15 :=
    (erdos690_prob_insert_zero (q := 5) (F := F2) (by decide)).trans (by norm_num [h20])
  have h31 : erdos690_prob F3 1 = 7 / 15 :=
    (erdos690_prob_insert_succ (q := 5) (F := F2) (by decide) 0).trans (by norm_num [h20, h21])
  have h32 : erdos690_prob F3 2 = 7 / 30 :=
    (erdos690_prob_insert_succ (q := 5) (F := F2) (by decide) 1).trans (by norm_num [h21, h22])
  have h33 : erdos690_prob F3 3 = 1 / 30 :=
    (erdos690_prob_insert_succ (q := 5) (F := F2) (by decide) 2).trans (by norm_num [h22, h23])
  have h40 : erdos690_prob F4 0 = 8 / 35 :=
    (erdos690_prob_insert_zero (q := 7) (F := F3) (by decide)).trans (by norm_num [h30])
  have h41 : erdos690_prob F4 1 = 46 / 105 :=
    (erdos690_prob_insert_succ (q := 7) (F := F3) (by decide) 0).trans (by norm_num [h30, h31])
  have h42 : erdos690_prob F4 2 = 4 / 15 :=
    (erdos690_prob_insert_succ (q := 7) (F := F3) (by decide) 1).trans (by norm_num [h31, h32])
  have h43 : erdos690_prob F4 3 = 13 / 210 :=
    (erdos690_prob_insert_succ (q := 7) (F := F3) (by decide) 2).trans (by norm_num [h32, h33])
  have h51 : erdos690_prob F5 1 = 44 / 105 :=
    (erdos690_prob_insert_succ (q := 11) (F := F4) (by decide) 0).trans (by norm_num [h40, h41])
  have h52 : erdos690_prob F5 2 = 326 / 1155 :=
    (erdos690_prob_insert_succ (q := 11) (F := F4) (by decide) 1).trans (by norm_num [h41, h42])
  have h53 : erdos690_prob F5 3 = 31 / 385 :=
    (erdos690_prob_insert_succ (q := 11) (F := F4) (by decide) 2).trans (by norm_num [h42, h43])
  have h62 : erdos690_prob F6 2 = 628 / 2145 :=
    (erdos690_prob_insert_succ (q := 13) (F := F5) (by decide) 1).trans (by norm_num [h51, h52])
  have h63 : erdos690_prob F6 3 = 206 / 2145 :=
    (erdos690_prob_insert_succ (q := 13) (F := F5) (by decide) 2).trans (by norm_num [h52, h53])
  have h73 : erdos690_prob F7 3 = 1308 / 12155 :=
    (erdos690_prob_insert_succ (q := 17) (F := F6) (by decide) 2).trans (by norm_num [h62, h63])
  have hd13 : d 13 = 31 / 5005 := by
    dsimp only [d]; rw [hF5, h53]; norm_num
  have hd17 : d 17 = 206 / 36465 := by
    dsimp only [d]; rw [hF6, h63]; norm_num
  have hd19 : d 19 = 1308 / 230945 := by
    dsimp only [d]; rw [hF7, h73]; norm_num
  exact erdos690_not_unimodal_of_dip (by decide : Nat.Prime 13) (by decide : Nat.Prime 17)
    (by decide : Nat.Prime 19) (by decide) (by decide)
    (by rw [hd17, hd13]; norm_num) (by rw [hd17, hd19]; norm_num) huni

end OpenProofs.Erdos690
