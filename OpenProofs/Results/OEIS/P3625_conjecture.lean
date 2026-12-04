import FormalConjectures.OEIS.«3625»

/-!
# `OeisA3625.conjecture`

Upstream: `OeisA3625.conjecture` (category research solved), `FormalConjectures/OEIS/3625.lean` line 79.
Proof idea: Over the field `ZMod p`, the monic quadratic `f = X ^ 2 + X + 2` is irreducible if and
only if it has no root in `ZMod p`. For `p = 2` (`0` is a root, `2 % 7 = 2`) and `p = 7` (`3` is a
root, `7 % 7 = 0`), both sides are false. For odd primes `p ≠ 7`, completing the square gives
`4 * (x ^ 2 + x + 2) = (2 * x + 1) ^ 2 + 7`, so `f` has a root in `ZMod p` if and only if `-7` is a
square in `ZMod p`, i.e., `legendreSym p (-7) ≠ -1`. By quadratic reciprocity,
`legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 = legendreSym 7 p`, which equals `-1`
if and only if `p % 7 ∈ {3, 5, 6}`.
-/

open Polynomial
open OeisA3625

namespace OpenProofs.OeisA3625

private lemma o3625_irred_iff_no_root (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ 2 + X + 2 : (ZMod p)[X]) ↔ ∀ x : ZMod p, x ^ 2 + x + 2 ≠ 0 := by
  set f : (ZMod p)[X] := X ^ 2 + X + 2
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hne0 : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  constructor
  · intro hirr x hx
    have hroot : f.IsRoot x := by simpa [f, Polynomial.IsRoot] using hx
    have hdvd : (X - C x) ∣ f := Polynomial.dvd_iff_isRoot.mpr hroot
    obtain ⟨g, hg⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hg with hu | hu
    · have h1 : (X - C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
      have h0 : (X - C x).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hne_g : g ≠ 0 := hu.ne_zero
      have hsum : f.natDegree = (X - C x).natDegree + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hne_g]
      rw [Polynomial.natDegree_X_sub_C, hg0] at hsum
      omega
  · intro hnoroot
    refine ⟨hnu, fun g h hgh => ?_⟩
    have hgn : g ≠ 0 := fun h0 => hne0 (by rw [hgh, h0, zero_mul])
    have hhn : h ≠ 0 := fun h0 => hne0 (by rw [hgh, h0, mul_zero])
    have hsum : g.natDegree + h.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hgn hhn, ← hgh, hdeg]
    by_cases hg0 : g.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact Polynomial.degree_eq_iff_natDegree_eq hgn |>.mpr hg0
    · by_cases hh0 : h.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact Polynomial.degree_eq_iff_natDegree_eq hhn |>.mpr hh0
      · have hg1 : g.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          ((Polynomial.degree_eq_iff_natDegree_eq hgn).mpr hg1)
        have hf0 : f.eval r = 0 := by rw [hgh, Polynomial.eval_mul, hr, zero_mul]
        exact absurd (by simpa [f] using hf0) (hnoroot r)

private lemma o3625_root2 : (0 : ZMod 2) ^ 2 + 0 + 2 = 0 := by decide

private lemma o3625_root7 : (3 : ZMod 7) ^ 2 + 3 + 2 = 0 := by decide

private lemma o3625_zmod7_ne0_1 : ((1 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma o3625_zmod7_ne0_2 : ((2 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma o3625_zmod7_ne0_3 : ((3 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma o3625_zmod7_ne0_4 : ((4 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma o3625_zmod7_ne0_5 : ((5 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma o3625_zmod7_ne0_6 : ((6 : ℤ) : ZMod 7) ≠ 0 := by decide

private lemma o3625_zmod7_sq_1 : IsSquare ((1 : ℤ) : ZMod 7) := ⟨1, by decide⟩
private lemma o3625_zmod7_sq_2 : IsSquare ((2 : ℤ) : ZMod 7) := ⟨3, by decide⟩
private lemma o3625_zmod7_sq_4 : IsSquare ((4 : ℤ) : ZMod 7) := ⟨2, by decide⟩
private lemma o3625_zmod7_nsq_3 : ¬ IsSquare ((3 : ℤ) : ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide)
private lemma o3625_zmod7_nsq_5 : ¬ IsSquare ((5 : ℤ) : ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide)
private lemma o3625_zmod7_nsq_6 : ¬ IsSquare ((6 : ℤ) : ZMod 7) := by
  rintro ⟨x, hx⟩; fin_cases x <;> exact absurd hx (by decide)

private lemma o3625_leg7_cases [Fact (Nat.Prime 7)] (r : ℕ) (hr1 : 1 ≤ r) (hr7 : r < 7) :
    legendreSym 7 (r : ℤ) = -1 ↔ r = 3 ∨ r = 5 ∨ r = 6 := by
  have hsq7 : ∀ (a : ℤ), (a : ZMod 7) ≠ 0 → (legendreSym 7 a = -1 ↔ ¬ IsSquare (a : ZMod 7)) := by
    intro a ha
    rw [← legendreSym.eq_one_iff 7 ha]
    rcases legendreSym.eq_one_or_neg_one 7 ha with h | h <;> simp [h]
  interval_cases r
  · rw [show ((1 : ℕ) : ℤ) = 1 by rfl, hsq7 1 o3625_zmod7_ne0_1]
    exact ⟨fun h => absurd o3625_zmod7_sq_1 h, by omega⟩
  · rw [show ((2 : ℕ) : ℤ) = 2 by rfl, hsq7 2 o3625_zmod7_ne0_2]
    exact ⟨fun h => absurd o3625_zmod7_sq_2 h, by omega⟩
  · rw [show ((3 : ℕ) : ℤ) = 3 by rfl, hsq7 3 o3625_zmod7_ne0_3]
    exact ⟨fun _ => Or.inl rfl, fun _ => o3625_zmod7_nsq_3⟩
  · rw [show ((4 : ℕ) : ℤ) = 4 by rfl, hsq7 4 o3625_zmod7_ne0_4]
    exact ⟨fun h => absurd o3625_zmod7_sq_4 h, by omega⟩
  · rw [show ((5 : ℕ) : ℤ) = 5 by rfl, hsq7 5 o3625_zmod7_ne0_5]
    exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => o3625_zmod7_nsq_5⟩
  · rw [show ((6 : ℕ) : ℤ) = 6 by rfl, hsq7 6 o3625_zmod7_ne0_6]
    exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => o3625_zmod7_nsq_6⟩

theorem conjecture (p : ℕ) (hp : p.Prime) :
    A p ↔ Irreducible (X ^ 2 + X + 2 : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  change (p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ↔
    Irreducible (X ^ 2 + X + 2 : (ZMod p)[X])
  rw [o3625_irred_iff_no_root p]
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · rintro ⟨_, h⟩; omega
    · intro h
      exact absurd o3625_root2 (h 0)
  · by_cases hp7 : p = 7
    · subst hp7
      constructor
      · rintro ⟨_, h⟩; omega
      · intro h
        exact absurd o3625_root7 (h 3)
    · have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hp2
        · exact hodd
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        have hge := hp.two_le
        omega
      have hroot_iff : (∃ x : ZMod p, x ^ 2 + x + 2 = 0) ↔ IsSquare (-7 : ZMod p) := by
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨2 * x + 1, ?_⟩
          linear_combination -4 * hx
        · rintro ⟨y, hy⟩
          refine ⟨(y - 1) * (2 : ZMod p)⁻¹, ?_⟩
          have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          have hsq : (2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1) ^ 2 = y ^ 2 := by
            have : 2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1 = y := by
              calc 2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1
                  = (2 * (2 : ZMod p)⁻¹) * (y - 1) + 1 := by ring
                _ = 1 * (y - 1) + 1 := by rw [h2inv]
                _ = y := by ring
            rw [this]
          have h4 : (4 : ZMod p) * (((y - 1) * (2 : ZMod p)⁻¹) ^ 2 +
              ((y - 1) * (2 : ZMod p)⁻¹) + 2) = 0 := by
            have hlin : (4 : ZMod p) * (((y - 1) * (2 : ZMod p)⁻¹) ^ 2 +
                ((y - 1) * (2 : ZMod p)⁻¹) + 2) =
                (2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1) ^ 2 + 7 := by ring
            rw [hlin, hsq, sq, ← hy]
            ring
          have h4ne : (4 : ZMod p) ≠ 0 := by
            rw [show (4 : ZMod p) = 2 * 2 by norm_num]
            exact mul_ne_zero h2ne h2ne
          exact (mul_eq_zero.mp h4).resolve_left h4ne
      have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      have hleg_eq : legendreSym p (-7) = legendreSym 7 p := by
        have h1 : legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 := by
          rw [show (-7 : ℤ) = (-1) * 7 by norm_num, legendreSym.mul]
        have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : 7 ≠ 2) hp7
        have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
          rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
          have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hmod4 with h4 | h4
          · rw [if_neg (by omega), if_pos h4]
            have hev : Even (p / 2) := ⟨p / 4, by omega⟩
            exact (Even.neg_one_pow hev).symm
          · rw [if_neg (by omega), if_neg (by omega)]
            have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
            exact (Odd.neg_one_pow hodd).symm
        have h7div : (7 : ℕ) / 2 = 3 := by decide
        rw [h7div] at hqr
        have hpow : (-1 : ℤ) ^ (p / 2 * 3) = (-1 : ℤ) ^ (p / 2) := by
          rw [show p / 2 * 3 = 2 * (p / 2) + p / 2 by ring, pow_add, pow_mul]
          norm_num
        rw [hpow] at hqr
        have hp_ne7_zmod : ((p : ℤ) : ZMod 7) ≠ 0 := by
          intro h0
          have hdvd : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp (by simpa using h0)
          rcases hp.eq_one_or_self_of_dvd 7 hdvd with h1 | h7
          · norm_num at h1
          · exact hp7 h7.symm
        have h7sq : legendreSym 7 p * legendreSym 7 p = 1 := by
          rcases legendreSym.eq_one_or_neg_one 7 hp_ne7_zmod with h | h <;> rw [h] <;> norm_num
        have hqr' : legendreSym 7 p * legendreSym p 7 = (-1 : ℤ) ^ (p / 2) := by
          simpa using hqr
        have hleg7 : legendreSym p 7 = (-1 : ℤ) ^ (p / 2) * legendreSym 7 p := by
          calc legendreSym p 7
              = 1 * legendreSym p 7 := (one_mul _).symm
            _ = (legendreSym 7 p * legendreSym 7 p) * legendreSym p 7 := by rw [h7sq]
            _ = legendreSym 7 p * (legendreSym 7 p * legendreSym p 7) := by ring
            _ = legendreSym 7 p * (-1 : ℤ) ^ (p / 2) := by rw [hqr']
            _ = (-1 : ℤ) ^ (p / 2) * legendreSym 7 p := mul_comm _ _
        rw [h1, hneg1, hleg7, ← mul_assoc, ← sq]
        have hsq1 : ((-1 : ℤ) ^ (p / 2)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsq1, one_mul]
      have h7ne : ((-7 : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have h7z : ((7 : ℕ) : ZMod p) = 0 := by
          have : -((-7 : ℤ) : ZMod p) = 0 := by rw [h0, neg_zero]
          simpa using this
        have hdvd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h7z
        rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd p hdvd with h1 | h7
        · exact hp.ne_one h1
        · exact hp7 h7
      have hsq_iff : IsSquare (-7 : ZMod p) ↔ legendreSym p (-7) ≠ -1 := by
        have hcast : ((-7 : ℤ) : ZMod p) = (-7 : ZMod p) := by norm_num
        rw [← hcast, ← legendreSym.eq_one_iff p h7ne]
        rcases legendreSym.eq_one_or_neg_one p h7ne with h | h <;> simp [h]
      have h7mod : legendreSym 7 p = -1 ↔ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
        have hleg_mod : legendreSym 7 p = legendreSym 7 (p % 7 : ℕ) := by
          rw [legendreSym.mod 7 ((p : ℕ) : ℤ)]
          have hmodz : ((p : ℕ) : ℤ) % ((7 : ℕ) : ℤ) = ((p % 7 : ℕ) : ℤ) := by omega
          rw [hmodz]
        rw [hleg_mod]
        have hp7_ne : p % 7 ≠ 0 := by
          intro h0
          have hdvd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 7 hdvd with h1 | h7
          · norm_num at h1
          · exact hp7 h7.symm
        have hlt : p % 7 < 7 := Nat.mod_lt p (by norm_num)
        exact o3625_leg7_cases (p % 7) (by omega) hlt
      have hno_root : (∀ x : ZMod p, x ^ 2 + x + 2 ≠ 0) ↔ ¬ IsSquare (-7 : ZMod p) := by
        rw [← hroot_iff]; push Not; rfl
      rw [hno_root, hsq_iff, not_not, hleg_eq, h7mod]
      exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

end OpenProofs.OeisA3625
