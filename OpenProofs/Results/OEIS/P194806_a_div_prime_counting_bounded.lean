import FormalConjectures.OEIS.«194806»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `OeisA194806.a_div_prime_counting_bounded`

Upstream: `OeisA194806.a_div_prime_counting_bounded` (category research solved), `FormalConjectures/OEIS/194806.lean` line 114.
Proof idea: For any `n ≥ 1` and `r ≥ 1` with `n ≤ r ^ 3`, the subset `S = Icc 1 (min n (r ^ 2)) ∪ primesLE n`
of `Icc 1 n` satisfies `Icc 1 n ⊆ setProd S`: an integer `m ∈ Icc 1 n` with a prime factor `p ≥ r` factors as
`(m / p) * p` with `m / p ≤ r ^ 2` and `p ∈ primesLE n`, while an `r`-smooth `m` can be greedily split into
a product `u * v` with `u, v ≤ r ^ 2` by strong induction on the remaining factor. Taking `r = ⌊n ^ (1 / 3)⌋₊ + 1`
gives `a n ≤ 4 * n ^ (2 / 3) + π(n)`. For `n ≥ 72 ^ 6`, Chebyshev's lower bound `Chebyshev.pi_ge` implies
`4 * n ^ (2 / 3) ≤ π(n)` so `a n / π(n) ≤ 2`, while for `2 ≤ n < 72 ^ 6` we have `a n ≤ n < 72 ^ 6` and
`π(n) ≥ 1`, yielding the uniform bound `C = 72 ^ 6`.
-/

open Finset Nat
open OeisA194806

namespace OpenProofs.OeisA194806

private lemma mul_mem_setProd {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    x * y ∈ OeisA194806.setProd S :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

private lemma a_le_card_of_valid {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (hcov : Finset.Icc 1 n ⊆ OeisA194806.setProd S) :
    OeisA194806.a n ≤ S.card := by
  dsimp only [OeisA194806.a]
  rw [dif_neg hn]
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcov⟩))

private lemma a_le_self {n : ℕ} (hn : 1 ≤ n) : OeisA194806.a n ≤ n := by
  have hcov : Finset.Icc 1 n ⊆ OeisA194806.setProd (Finset.Icc 1 n) := by
    intro m hm
    have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    simpa [Nat.mul_one] using mul_mem_setProd hm h1
  have hle := a_le_card_of_valid (by omega : n ≠ 0) (Finset.Subset.refl _) hcov
  simpa [Nat.card_Icc] using hle

private lemma smooth_split_aux {r : ℕ} :
    ∀ b : ℕ, ∀ a : ℕ, 1 ≤ a → 1 ≤ b → a ≤ r ^ 2 → a * b ≤ r ^ 3 →
      (∀ p : ℕ, p.Prime → p ∣ b → p ≤ r) →
      ∃ u v : ℕ, 1 ≤ u ∧ u ≤ r ^ 2 ∧ 1 ≤ v ∧ v ≤ r ^ 2 ∧ u * v = a * b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a ha hb har hab hsmooth
    by_cases hbr : b ≤ r ^ 2
    · exact ⟨a, b, ha, har, hb, hbr, rfl⟩
    · have hb_gt : r ^ 2 < b := lt_of_not_ge hbr
      have hr2_pos : 1 ≤ r ^ 2 := by nlinarith
      have hb_ne1 : b ≠ 1 := by omega
      let p : ℕ := b.minFac
      have hp : p.Prime := Nat.minFac_prime hb_ne1
      have hpdvd : p ∣ b := Nat.minFac_dvd b
      have hpr : p ≤ r := hsmooth p hp hpdvd
      let b' : ℕ := b / p
      have hpb' : p * b' = b := Nat.mul_div_cancel' hpdvd
      have hb'_lt : b' < b := Nat.div_lt_self (by omega) hp.one_lt
      have hb'_pos : 1 ≤ b' := by
        by_contra h0
        have hb'0 : b' = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
        rw [hb'0, Nat.mul_zero] at hpb'
        omega
      have ha_lt_r : a < r := by
        have h1 : a * r ^ 2 < a * b := Nat.mul_lt_mul_of_pos_left hb_gt (by omega)
        have h2 : a * r ^ 2 < r * r ^ 2 := by
          calc a * r ^ 2 < a * b := h1
            _ ≤ r ^ 3 := hab
            _ = r * r ^ 2 := by ring
        exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
      have hap_le : a * p ≤ r ^ 2 := by
        calc a * p ≤ r * r := Nat.mul_le_mul ha_lt_r.le hpr
          _ = r ^ 2 := by ring
      have hap_pos : 1 ≤ a * p := by nlinarith [hp.two_le]
      have hapb' : a * p * b' = a * b := by
        calc a * p * b' = a * (p * b') := by ring
          _ = a * b := by rw [hpb']
      have hsmooth' : ∀ q : ℕ, q.Prime → q ∣ b' → q ≤ r := by
        intro q hq hqdvd
        exact hsmooth q hq (dvd_trans hqdvd (by rw [← hpb']; exact dvd_mul_left b' p))
      obtain ⟨u, v, hu1, hu2, hv1, hv2, huv⟩ :=
        ih b' hb'_lt (a * p) hap_pos hb'_pos hap_le (by rw [hapb']; exact hab) hsmooth'
      exact ⟨u, v, hu1, hu2, hv1, hv2, huv.trans hapb'⟩

private lemma a_le_sq_add_primeCounting {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hnr : n ≤ r ^ 3) :
    OeisA194806.a n ≤ r ^ 2 + Nat.primeCounting n := by
  let B : ℕ := min n (r ^ 2)
  let S : Finset ℕ := Finset.Icc 1 B ∪ Nat.primesLE n
  have hsub : S ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_Icc] at hx1 ⊢
      exact ⟨hx1.1, hx1.2.trans (Nat.min_le_left n (r ^ 2))⟩
    · rw [Nat.mem_primesLE] at hx2
      exact Finset.mem_Icc.mpr ⟨by linarith [hx2.2.two_le], hx2.1⟩
  have hcov : Finset.Icc 1 n ⊆ OeisA194806.setProd S := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rcases hm with ⟨hm1, hmn⟩
    by_cases hbig : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ r ≤ p
    · obtain ⟨p, hp, hpdvd, hrp⟩ := hbig
      have hpn : p ≤ n := (Nat.le_of_dvd (by omega) hpdvd).trans hmn
      have hpS : p ∈ S := Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨hpn, hp⟩)
      let q : ℕ := m / p
      have hqp : q * p = m := Nat.div_mul_cancel hpdvd
      have hq1 : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
        rw [hq0, Nat.zero_mul] at hqp
        omega
      have hqn : q ≤ n := (Nat.div_le_self m p).trans hmn
      have hqr2 : q ≤ r ^ 2 := by
        have h1 : q * r ≤ r ^ 2 * r := by
          calc q * r ≤ q * p := Nat.mul_le_mul_left q hrp
            _ = m := hqp
            _ ≤ n := hmn
            _ ≤ r ^ 3 := hnr
            _ = r ^ 2 * r := by ring
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have hqS : q ∈ S :=
        Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq1, le_min hqn hqr2⟩)
      rw [← hqp]
      exact mul_mem_setProd hqS hpS
    · have hsmooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ r := by
        intro p hp hpdvd
        by_contra hgt
        exact hbig ⟨p, hp, hpdvd, le_of_not_ge hgt⟩
      have hr2_pos : 1 ≤ r ^ 2 := by nlinarith
      obtain ⟨u, v, hu1, hu2, hv1, hv2, huv⟩ :=
        smooth_split_aux m 1 le_rfl hm1 hr2_pos (by simpa using hmn.trans hnr) hsmooth
      rw [Nat.one_mul] at huv
      have hun : u ≤ n := by
        calc u = u * 1 := (Nat.mul_one u).symm
          _ ≤ u * v := Nat.mul_le_mul_left u hv1
          _ = m := huv
          _ ≤ n := hmn
      have hvn : v ≤ n := by
        calc v = 1 * v := (Nat.one_mul v).symm
          _ ≤ u * v := Nat.mul_le_mul_right v hu1
          _ = m := huv
          _ ≤ n := hmn
      have huS : u ∈ S := Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hu1, le_min hun hu2⟩)
      have hvS : v ∈ S := Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hv1, le_min hvn hv2⟩)
      rw [← huv]
      exact mul_mem_setProd huS hvS
  have ha_le : OeisA194806.a n ≤ S.card := a_le_card_of_valid (by omega) hsub hcov
  calc OeisA194806.a n
      ≤ S.card := ha_le
    _ ≤ (Finset.Icc 1 B).card + (Nat.primesLE n).card := Finset.card_union_le _ _
    _ = B + Nat.primeCounting n := by rw [Nat.card_Icc, Nat.primesLE_card_eq_primeCounting]; omega
    _ ≤ r ^ 2 + Nat.primeCounting n := Nat.add_le_add_right (Nat.min_le_right n (r ^ 2)) _

theorem a_div_prime_counting_bounded : ∃ C : ℝ,
    ∀ n : ℕ, 2 ≤ n → (a n : ℝ) / (Nat.primeCounting n : ℝ) ≤ C := by
  refine ⟨(72 ^ 6 : ℝ), fun n hn => ?_⟩
  have hpi_pos_nat : 1 ≤ Nat.primeCounting n := by
    have hne : Nat.primeCounting n ≠ 0 := by
      rw [ne_eq, Nat.primeCounting_eq_zero_iff]
      omega
    omega
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting n : ℝ) := by exact_mod_cast hpi_pos_nat
  have hpi_ge_one : (1 : ℝ) ≤ (Nat.primeCounting n : ℝ) := by exact_mod_cast hpi_pos_nat
  by_cases hbig : 72 ^ 6 ≤ n
  · let y : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
    have hy_nonneg : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hy6 : y ^ 6 = (n : ℝ) := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num [Real.rpow_one]
    have hy72 : (72 : ℝ) ≤ y := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hy_nonneg ?_
      rw [hy6]
      exact_mod_cast hbig
    have hy1 : (1 : ℝ) ≤ y := by linarith
    have hy_pos : 0 < y := by linarith
    let r : ℕ := Nat.floor (y ^ 2) + 1
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hy2_lt_r : y ^ 2 < (r : ℝ) := by
      dsimp only [r]
      push_cast
      exact Nat.lt_floor_add_one (y ^ 2)
    have hnr3 : n ≤ r ^ 3 := by
      have hreal : (n : ℝ) < (r : ℝ) ^ 3 := by
        calc (n : ℝ) = y ^ 6 := hy6.symm
          _ = (y ^ 2) ^ 3 := by ring
          _ < (r : ℝ) ^ 3 := pow_lt_pow_left₀ hy2_lt_r (by positivity) (by norm_num)
      have hnat : n < r ^ 3 := by exact_mod_cast hreal
      exact hnat.le
    have hr_le : (r : ℝ) ≤ 2 * y ^ 2 := by
      dsimp only [r]
      push_cast
      have hfl : (Nat.floor (y ^ 2) : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
      have hy2_ge1 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
      linarith
    have hr2_le : (r : ℝ) ^ 2 ≤ 4 * y ^ 4 := by
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
      calc (r : ℝ) ^ 2 ≤ (2 * y ^ 2) ^ 2 := by nlinarith
        _ = 4 * y ^ 4 := by ring
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_le : Real.log (n : ℝ) ≤ 6 * y := by
      rw [← hy6, Real.log_pow]
      have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      push_cast
      linarith
    have hlogn1_le : Real.log ((n : ℝ) + 1) ≤ 12 * y := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1_le_sq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      calc Real.log ((n : ℝ) + 1)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1_pos hn1_le_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (6 * y) := by linarith
        _ = 12 * y := by ring
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hr2_mul_log :
        (r : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
      have h1 : (r : ℝ) ^ 2 * Real.log (n : ℝ) ≤ 24 * y ^ 5 := by
        calc (r : ℝ) ^ 2 * Real.log (n : ℝ)
            ≤ (4 * y ^ 4) * (6 * y) := mul_le_mul hr2_le hlogn_le hlogn_pos.le (by positivity)
          _ = 24 * y ^ 5 := by ring
      have hy_le_y5 : y ≤ y ^ 5 := by
        have hy4 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy1
        nlinarith
      have h72y5 : 72 * y ^ 5 ≤ y ^ 6 := by
        have hy5_nonneg : (0 : ℝ) ≤ y ^ 5 := by positivity
        have hmul : 72 * y ^ 5 ≤ y * y ^ 5 := mul_le_mul_of_nonneg_right hy72 hy5_nonneg
        linarith [show y * y ^ 5 = y ^ 6 by ring]
      have hn_log2 : (1 / 2 : ℝ) * y ^ 6 ≤ (n : ℝ) * Real.log 2 := by
        rw [← hy6]
        have hmul : y ^ 6 * (1 / 2 : ℝ) ≤ y ^ 6 * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
        linarith
      linarith
    have hr2_le_pi : (r : ℝ) ^ 2 ≤ (Nat.primeCounting n : ℝ) := by
      have hcheb : ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) ≤
          (Nat.primeCounting n : ℝ) := by
        simpa using Chebyshev.pi_ge n
      exact ((le_div_iff₀ hlogn_pos).mpr hr2_mul_log).trans hcheb
    have ha_le : (a n : ℝ) ≤ 2 * (Nat.primeCounting n : ℝ) := by
      have ha_nat : a n ≤ r ^ 2 + Nat.primeCounting n :=
        a_le_sq_add_primeCounting (by omega) hr1 hnr3
      have ha_real : (a n : ℝ) ≤ (r : ℝ) ^ 2 + (Nat.primeCounting n : ℝ) := by
        exact_mod_cast ha_nat
      linarith
    have hdiv_le2 : (a n : ℝ) / (Nat.primeCounting n : ℝ) ≤ 2 :=
      (div_le_iff₀ hpi_pos).mpr ha_le
    linarith [show (2 : ℝ) ≤ (72 ^ 6 : ℝ) by norm_num]
  · have hsmall : n ≤ 72 ^ 6 := by omega
    have ha_le_n : (a n : ℝ) ≤ (n : ℝ) := by exact_mod_cast a_le_self (by omega)
    have hn_le_C : (n : ℝ) ≤ (72 ^ 6 : ℝ) := by exact_mod_cast hsmall
    calc (a n : ℝ) / (Nat.primeCounting n : ℝ)
        ≤ (a n : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hpi_ge_one
      _ = (a n : ℝ) := div_one _
      _ ≤ (n : ℝ) := ha_le_n
      _ ≤ (72 ^ 6 : ℝ) := hn_le_C

end OpenProofs.OeisA194806
