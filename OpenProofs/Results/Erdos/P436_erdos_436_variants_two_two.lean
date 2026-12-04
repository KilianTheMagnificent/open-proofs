import FormalConjectures.ErdosProblems.«436»
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# `Erdos436.erdos_436.variants.two_two`

Upstream: `Erdos436.erdos_436.variants.two_two` (category research solved), `FormalConjectures/ErdosProblems/436.lean` line 92.
Proof idea: Following Lehmer and Lehmer (1962), we show `runLimsup 2 2 = 9` via matching upper and
lower bounds. For every prime `p ≥ 11`, `1`, `4`, and `9` are always quadratic residues modulo `p`;
if `2` is a square then `(1, 2)` works, else if `5` is a square then `(4, 5)` works, else `10 = 2 * 5`
is a product of two quadratic nonresidues and hence a square, so `(9, 10)` works, giving
`r 2 2 p ≤ 9`. Conversely, by Dirichlet's theorem there are arbitrarily large primes
`p ≡ 173 (mod 840)`, for which quadratic reciprocity and the second supplement show that none of
`2, 3, 5, 7, 8` is a square modulo `p`, forcing `9 ≤ r 2 2 p`.
-/

open Filter
open Erdos436

namespace OpenProofs.Erdos436

private lemma erdos436_natCast_ne_zero {p a : ℕ} (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  exact Nat.not_dvd_of_pos_of_lt ha0 hap ((ZMod.natCast_eq_zero_iff a p).mp h)

private lemma erdos436_isPowerResidue_two_of_isSquare {p a : ℕ}
    (ha0 : (a : ZMod p) ≠ 0) (hs : IsSquare (a : ZMod p)) :
    IsPowerResidue 2 p a := by
  rcases hs with ⟨x, hx⟩
  exact ⟨ha0, x, by rw [sq, ← hx]⟩

private lemma erdos436_isSquare_of_isPowerResidue_two {p a : ℕ}
    (h : IsPowerResidue 2 p a) : IsSquare (a : ZMod p) := by
  rcases h.2 with ⟨x, hx⟩
  exact ⟨x, by rw [← hx, sq]⟩

private lemma erdos436_r_le_of_pair {p n : ℕ} (hn : 1 ≤ n)
    (h0 : IsPowerResidue 2 p n) (h1 : IsPowerResidue 2 p (n + 1)) :
    r 2 2 p ≤ n := by
  refine iInf₂_le n ⟨hn, ?_⟩
  intro i hi
  interval_cases i
  · simpa using h0
  · simpa using h1

private lemma erdos436_r_two_two_le_nine {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    r 2 2 p ≤ 9 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : IsSquare ((2 : ℕ) : ZMod p)
  · have hr : r 2 2 p ≤ (1 : ℕ) :=
      erdos436_r_le_of_pair (by norm_num)
        (erdos436_isPowerResidue_two_of_isSquare
          (erdos436_natCast_ne_zero (by norm_num) (by omega))
          ⟨1, by norm_num⟩)
        (erdos436_isPowerResidue_two_of_isSquare
          (erdos436_natCast_ne_zero (by norm_num) (by omega)) h2)
    exact hr.trans (by norm_num)
  · by_cases h5 : IsSquare ((5 : ℕ) : ZMod p)
    · have hr : r 2 2 p ≤ (4 : ℕ) :=
        erdos436_r_le_of_pair (by norm_num)
          (erdos436_isPowerResidue_two_of_isSquare
            (erdos436_natCast_ne_zero (by norm_num) (by omega))
            ⟨2, by norm_num⟩)
          (erdos436_isPowerResidue_two_of_isSquare
            (erdos436_natCast_ne_zero (by norm_num) (by omega)) h5)
      exact hr.trans (by norm_num)
    · have h2' : legendreSym p (2 : ℕ) = -1 := (legendreSym.eq_neg_one_iff' p).mpr h2
      have h5' : legendreSym p (5 : ℕ) = -1 := (legendreSym.eq_neg_one_iff' p).mpr h5
      have h10' : legendreSym p (10 : ℕ) = 1 := by
        have heq : ((10 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * ((5 : ℕ) : ℤ) := by norm_num
        rw [heq, legendreSym.mul, h2', h5']
        norm_num
      have h10 : IsSquare ((10 : ℕ) : ZMod p) :=
        (legendreSym.eq_one_iff' p (erdos436_natCast_ne_zero (by norm_num) (by omega))).mp h10'
      have hr : r 2 2 p ≤ (9 : ℕ) :=
        erdos436_r_le_of_pair (n := 9) (by norm_num)
          (erdos436_isPowerResidue_two_of_isSquare
            (erdos436_natCast_ne_zero (by norm_num) (by omega))
            ⟨3, by norm_num⟩)
          (erdos436_isPowerResidue_two_of_isSquare
            (erdos436_natCast_ne_zero (by norm_num) (by omega)) h10)
      simpa using hr

private lemma erdos436_not_isSquare_2_mod_3 : ¬ IsSquare (2 : ZMod 3) := by decide
private lemma erdos436_not_isSquare_3_mod_5 : ¬ IsSquare (3 : ZMod 5) := by decide
private lemma erdos436_not_isSquare_5_mod_7 : ¬ IsSquare (5 : ZMod 7) := by decide

private lemma erdos436_nine_le_r_two_two_of_mod_840 {p : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hmod : p ≡ 173 [MOD 840]) :
    9 ≤ r 2 2 p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod' : p % 840 = 173 := hmod
  have h2 : ¬ IsSquare ((2 : ℕ) : ZMod p) := by
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  have h3 : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1) (by decide : 3 ≠ 2)]
    have hp3 : (p : ZMod 3) = (2 : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff p 2 3).mpr (show p % 3 = 2 % 3 by omega)
    rw [hp3]
    exact erdos436_not_isSquare_2_mod_3
  have h5 : ¬ IsSquare ((5 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1) (by decide : 5 ≠ 2)]
    have hp5 : (p : ZMod 5) = (3 : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff p 3 5).mpr (show p % 5 = 3 % 5 by omega)
    rw [hp5]
    exact erdos436_not_isSquare_3_mod_5
  have h7 : ¬ IsSquare ((7 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1) (by decide : 7 ≠ 2)]
    have hp7 : (p : ZMod 7) = (5 : ZMod 7) :=
      (ZMod.natCast_eq_natCast_iff p 5 7).mpr (show p % 7 = 5 % 7 by omega)
    rw [hp7]
    exact erdos436_not_isSquare_5_mod_7
  have h8 : ¬ IsSquare ((8 : ℕ) : ZMod p) := by
    intro ⟨x, hx⟩
    apply h2
    have h2ne : (2 : ZMod p) ≠ 0 := by
      simpa using erdos436_natCast_ne_zero (p := p) (a := 2) (by norm_num) (by omega)
    have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have h8eq : ((8 : ℕ) : ZMod p) = 2 * (2 * 2) := by norm_num
    rw [h8eq] at hx
    refine ⟨x * (2 : ZMod p)⁻¹, ?_⟩
    rw [Nat.cast_ofNat]
    calc (2 : ZMod p)
        = 2 * ((2 * (2 : ZMod p)⁻¹) * (2 * (2 : ZMod p)⁻¹)) := by rw [hinv]; ring
      _ = (2 * (2 * 2)) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
      _ = (x * x) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by rw [hx]
      _ = (x * (2 : ZMod p)⁻¹) * (x * (2 : ZMod p)⁻¹) := by ring
  refine le_iInf₂ ?_
  rintro n ⟨hn, h⟩
  have h9le : 9 ≤ n := by
    by_contra hlt
    interval_cases n
    · exact h2 (erdos436_isSquare_of_isPowerResidue_two (h 1 (by norm_num)))
    · exact h2 (erdos436_isSquare_of_isPowerResidue_two (h 0 (by norm_num)))
    · exact h3 (erdos436_isSquare_of_isPowerResidue_two (h 0 (by norm_num)))
    · exact h5 (erdos436_isSquare_of_isPowerResidue_two (h 1 (by norm_num)))
    · exact h5 (erdos436_isSquare_of_isPowerResidue_two (h 0 (by norm_num)))
    · exact h7 (erdos436_isSquare_of_isPowerResidue_two (h 1 (by norm_num)))
    · exact h7 (erdos436_isSquare_of_isPowerResidue_two (h 0 (by norm_num)))
    · exact h8 (erdos436_isSquare_of_isPowerResidue_two (h 0 (by norm_num)))
  exact_mod_cast h9le

theorem erdos_436.variants.two_two : runLimsup 2 2 = 9 := by
  apply le_antisymm
  · refine Filter.limsup_le_of_le ?_ ?_
    · isBoundedDefault
    · rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
      exact ⟨11, fun p hp hprime => erdos436_r_two_two_le_nine hprime hp⟩
  · refine Filter.le_limsup_of_le ?_ ?_
    · isBoundedDefault
    · intro b hb
      rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hb
      rcases hb with ⟨B, hB⟩
      obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (max B 10) (by decide : (840 : ℕ) ≠ 0)
          (by decide : Nat.Coprime 173 840)
      have hpB : B ≤ p := le_trans (le_max_left B 10) (le_of_lt hp_gt)
      have hp11 : 11 ≤ p := by omega
      exact le_trans (erdos436_nine_le_r_two_two_of_mod_840 hp_prime hp11 hp_mod)
        (hB p hpB hp_prime)

end OpenProofs.Erdos436
