import FormalConjectures.OEIS.«368692»

/-!
# `OeisA368692.a_is_int`

Upstream: `OeisA368692.a_is_int` (category research solved), `FormalConjectures/OEIS/368692.lean` line 76.
Proof idea: By Legendre's formula (`padicValNat_factorial`), comparing the `p`-adic valuations of
`num = (12n+6)! * (6n+9)!` and `den = 108 * (4n+2)! * (2n+3)! * ((6n+5)!)^2` reduces to the step
inequality `δ(n, q) := (12n+6)/q + (6n+9)/q - (4n+2)/q - (2n+3)/q - 2 * ((6n+5)/q) ≥ 0` for all
`q = p ^ r ≥ 2`, plus extra surpluses `≥ 2` at `p = 2` and `≥ 3` at `p = 3` (since `108 = 2^2 * 3^3`).
Writing `x = 2n + 1`, the five numerators are `6x, 3x+6, 2x, x+2, 3x+2`, whose step inequality
`δ(n, q) ≥ 0` holds for every `q ≥ 1` by splitting on `q < 7` and `⌊(3r + 2) / q⌋ ∈ {0, 1, 2}` where
`r = x % q`. At `p = 2`, both `q = 2` and `q = 4` contribute `1` each (`1 + 1 = 2`). At `p = 3`,
`q = 3` contributes `2`, while for `e = (2n + 1).factorization 3`, `q = 9` contributes `≥ 1` when
`e < 2` and `q = 3 ^ (e + 1)` contributes `1` when `e ≥ 2`, giving total surplus `≥ 3`.
-/

open Nat
open OeisA368692

namespace OpenProofs.OeisA368692

private lemma o368692_step_rem (q r : ℕ) (hq : 0 < q) (hr : r < q) :
    (2 * r) / q + (r + 2) / q + 2 * ((3 * r + 2) / q) ≤
      (6 * r) / q + (3 * r + 6) / q := by
  by_cases hq7 : q < 7
  · interval_cases q <;> interval_cases r <;> decide
  · have hq7' : 7 ≤ q := by omega
    by_cases hc0 : 3 * r + 2 < q
    · have a1 : (2 * r) / q = 0 := Nat.div_eq_of_lt (by omega)
      have a2 : (r + 2) / q = 0 := Nat.div_eq_of_lt (by omega)
      have a3 : (3 * r + 2) / q = 0 := Nat.div_eq_of_lt hc0
      rw [a1, a2, a3]
      exact Nat.zero_le _
    · by_cases hc1 : 3 * r + 2 < 2 * q
      · have a3 : (3 * r + 2) / q = 1 := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
        have a2 : (r + 2) / q = 0 := Nat.div_eq_of_lt (by omega)
        have b2 : 1 ≤ (3 * r + 6) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
        by_cases h2r : 2 * r < q
        · have a1 : (2 * r) / q = 0 := Nat.div_eq_of_lt h2r
          have b1 : 1 ≤ (6 * r) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
          rw [a1, a2, a3]; omega
        · have a1 : (2 * r) / q = 1 := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
            · exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
          have b1 : 3 ≤ (6 * r) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
          rw [a1, a2, a3]; omega
      · have a3 : (3 * r + 2) / q = 2 := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
        have a1 : (2 * r) / q = 1 := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
        by_cases hr2 : r + 2 < q
        · have a2 : (r + 2) / q = 0 := Nat.div_eq_of_lt hr2
          have b1 : 3 ≤ (6 * r) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
          have b2 : 2 ≤ (3 * r + 6) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
          rw [a1, a2, a3]; omega
        · have a2 : (r + 2) / q = 1 := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
            · exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
          have b1 : 4 ≤ (6 * r) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
          have b2 : 3 ≤ (3 * r + 6) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
          rw [a1, a2, a3]; omega

private lemma o368692_step_nonneg (n q : ℕ) (hq : 0 < q) :
    (4 * n + 2) / q + (2 * n + 3) / q + 2 * ((6 * n + 5) / q) ≤
      (12 * n + 6) / q + (6 * n + 9) / q := by
  set x := 2 * n + 1
  have h12 : 12 * n + 6 = 6 * x := by omega
  have h69 : 6 * n + 9 = 3 * x + 6 := by omega
  have h42 : 4 * n + 2 = 2 * x := by omega
  have h23 : 2 * n + 3 = x + 2 := by omega
  have h65 : 6 * n + 5 = 3 * x + 2 := by omega
  rw [h12, h69, h42, h23, h65]
  set u := x / q
  set r := x % q
  have hxr : x = q * u + r := (Nat.div_add_mod x q).symm
  have hr : r < q := Nat.mod_lt x hq
  have hd6 : (6 * x) / q = 6 * u + (6 * r) / q := by
    rw [hxr, mul_add, show 6 * (q * u) = q * (6 * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq, add_comm]
  have hd36 : (3 * x + 6) / q = 3 * u + (3 * r + 6) / q := by
    rw [hxr, mul_add, add_assoc, show 3 * (q * u) = q * (3 * u) by ring, add_comm (q * (3 * u)),
      Nat.add_mul_div_left _ _ hq, add_comm]
  have hd2 : (2 * x) / q = 2 * u + (2 * r) / q := by
    rw [hxr, mul_add, show 2 * (q * u) = q * (2 * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq, add_comm]
  have hd12 : (x + 2) / q = u + (r + 2) / q := by
    rw [hxr, add_assoc, add_comm (q * u), Nat.add_mul_div_left _ _ hq, add_comm]
  have hd32 : (3 * x + 2) / q = 3 * u + (3 * r + 2) / q := by
    rw [hxr, mul_add, add_assoc, show 3 * (q * u) = q * (3 * u) by ring, add_comm (q * (3 * u)),
      Nat.add_mul_div_left _ _ hq, add_comm]
  rw [hd6, hd36, hd2, hd12, hd32]
  have hred := o368692_step_rem q r hq hr
  omega

private lemma o368692_step_two (n : ℕ) :
    (4 * n + 2) / 2 + (2 * n + 3) / 2 + 2 * ((6 * n + 5) / 2) + 1 ≤
      (12 * n + 6) / 2 + (6 * n + 9) / 2 := by omega

private lemma o368692_step_four (n : ℕ) :
    (4 * n + 2) / 4 + (2 * n + 3) / 4 + 2 * ((6 * n + 5) / 4) + 1 ≤
      (12 * n + 6) / 4 + (6 * n + 9) / 4 := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h | h <;> omega

private lemma o368692_step_three (n : ℕ) :
    (4 * n + 2) / 3 + (2 * n + 3) / 3 + 2 * ((6 * n + 5) / 3) + 2 ≤
      (12 * n + 6) / 3 + (6 * n + 9) / 3 := by omega

private lemma o368692_step_three_extra (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℕ, 2 ≤ r ∧ 3 ^ r ≤ 12 * n + 6 ∧
      (4 * n + 2) / 3 ^ r + (2 * n + 3) / 3 ^ r + 2 * ((6 * n + 5) / 3 ^ r) + 1 ≤
        (12 * n + 6) / 3 ^ r + (6 * n + 9) / 3 ^ r := by
  set x := 2 * n + 1
  by_cases h9 : 9 ∣ x
  · set e := x.factorization 3
    have hx0 : x ≠ 0 := by omega
    have hp3 : Nat.Prime 3 := by norm_num
    have he2 : 2 ≤ e := (hp3.pow_dvd_iff_le_factorization hx0).mp (by simpa using h9)
    refine ⟨e + 1, by omega, ?_, ?_⟩
    · have h3e : 3 ^ e ≤ x := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x 3)
      have h3e1 : 3 ^ (e + 1) = 3 * 3 ^ e := by rw [pow_succ']
      omega
    · set q := 3 ^ (e + 1)
      have hq : 0 < q := pow_pos (by norm_num) _
      have h3e_dvd : 3 ^ e ∣ x := Nat.ordProj_dvd x 3
      obtain ⟨u, hu⟩ := h3e_dvd
      have hndvd : ¬ 3 ∣ u := by
        intro h3u
        have h1 : 3 ^ (e + 1) ∣ x := by
          rw [hu, pow_succ]; exact mul_dvd_mul_left (3 ^ e) h3u
        have hle := (hp3.pow_dvd_iff_le_factorization hx0).mp h1
        omega
      set w := u / 3
      set c := u % 3
      have hc : c = 1 ∨ c = 2 := by omega
      have huw : u = 3 * w + c := (Nat.div_add_mod u 3).symm
      have hq_eq : q = 3 * 3 ^ e := by dsimp only [q]; rw [pow_succ']
      have h3e_ge : 9 ≤ 3 ^ e := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he2
      have hxr : x = q * w + c * 3 ^ e := by
        rw [hu, huw, mul_add, hq_eq]; ring
      have h12 : 12 * n + 6 = 6 * x := by omega
      have h69 : 6 * n + 9 = 3 * x + 6 := by omega
      have h42 : 4 * n + 2 = 2 * x := by omega
      have h23 : 2 * n + 3 = x + 2 := by omega
      have h65 : 6 * n + 5 = 3 * x + 2 := by omega
      rw [h12, h69, h42, h23, h65]
      have hd6 : (6 * x) / q = 6 * w + 2 * c := by
        rw [hxr, show 6 * (q * w + c * 3 ^ e) = q * (6 * w + 2 * c) by rw [hq_eq]; ring,
          Nat.mul_div_cancel_left _ hq]
      have hd36 : (3 * x + 6) / q = 3 * w + c := by
        rw [hxr, show 3 * (q * w + c * 3 ^ e) + 6 = 6 + q * (3 * w + c) by rw [hq_eq]; ring,
          Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
      have hd32 : (3 * x + 2) / q = 3 * w + c := by
        rw [hxr, show 3 * (q * w + c * 3 ^ e) + 2 = 2 + q * (3 * w + c) by rw [hq_eq]; ring,
          Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
      have hd12 : (x + 2) / q = w := by
        have hlt_c : c * 3 ^ e + 2 < q := by
          rcases hc with h | h
          · rw [h, hq_eq]; omega
          · rw [h, hq_eq]; omega
        rw [hxr, show q * w + c * 3 ^ e + 2 = (c * 3 ^ e + 2) + q * w by ring,
          Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt_c, zero_add]
      have hd2 : (2 * x) / q = 2 * w + (if c = 1 then 0 else 1) := by
        rcases hc with hc1 | hc2
        · rw [if_pos hc1, add_zero, hxr, hc1,
            show 2 * (q * w + 1 * 3 ^ e) = 2 * 3 ^ e + q * (2 * w) by ring,
            Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
        · rw [if_neg (by omega), hxr, hc2,
            show 2 * (q * w + 2 * 3 ^ e) = 3 ^ e + q * (2 * w + 1) by rw [hq_eq]; ring,
            Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hd6, hd36, hd32, hd12, hd2]
      rcases hc with hc1 | hc2
      · simp [hc1]; omega
      · simp [hc2]; omega
  · refine ⟨2, le_rfl, by omega, ?_⟩
    norm_num
    set k := n / 9
    set r := n % 9
    have hn_eq : n = 9 * k + r := (Nat.div_add_mod n 9).symm
    have hr : r < 9 := Nat.mod_lt n (by norm_num)
    have hx_eq : x = 2 * (9 * k + r) + 1 := by omega
    rw [hx_eq] at h9
    rw [hn_eq]
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact absurd ⟨2 * k + 1, by omega⟩ h9
    · omega
    · omega
    · omega
    · omega

private lemma o368692_val_fact (p b m : ℕ) (hp : p.Prime) (hb0 : 0 < b) (hb : m < p ^ b) :
    m.factorial.factorization p = ∑ r ∈ Finset.Ico 1 b, m / p ^ r := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial (b := b) (by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa only [Nat.log_zero_right] using hb0
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm.ne').mpr hb)]

theorem a_is_int (n : ℕ) : 108 * ((4 * n + 2)! * (2 * n + 3)! * ((6 * n + 5)!) ^ 2) ∣
    (12 * n + 6)! * (6 * n + 9)! := by
  set num := (12 * n + 6)! * (6 * n + 9)!
  set den := 108 * ((4 * n + 2)! * (2 * n + 3)! * ((6 * n + 5)!) ^ 2)
  have hnum_ne : num ≠ 0 := by positivity
  have hden_ne : den ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
  intro p
  by_cases hp : p.Prime
  · set b := 12 * n + 10
    have hb0 : 0 < b := by omega
    have hlt_b : ∀ m : ℕ, m ≤ 12 * n + 9 → m < p ^ b := by
      intro m hm
      have h1 : b < 2 ^ b := Nat.lt_two_pow_self
      have h2 : 2 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp.two_le b
      omega
    have hv_num : num.factorization p =
        ∑ r ∈ Finset.Ico 1 b, ((12 * n + 6) / p ^ r + (6 * n + 9) / p ^ r) := by
      dsimp only [num]
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [o368692_val_fact p b (12 * n + 6) hp hb0 (hlt_b _ (by omega)),
        o368692_val_fact p b (6 * n + 9) hp hb0 (hlt_b _ (by omega)),
        ← Finset.sum_add_distrib]
    have hv_den : den.factorization p = (108 : ℕ).factorization p +
        ∑ r ∈ Finset.Ico 1 b,
          ((4 * n + 2) / p ^ r + (2 * n + 3) / p ^ r + 2 * ((6 * n + 5) / p ^ r)) := by
      dsimp only [den]
      rw [Nat.factorization_mul (by norm_num) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [o368692_val_fact p b (4 * n + 2) hp hb0 (hlt_b _ (by omega)),
        o368692_val_fact p b (2 * n + 3) hp hb0 (hlt_b _ (by omega)),
        o368692_val_fact p b (6 * n + 5) hp hb0 (hlt_b _ (by omega)),
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hv_num, hv_den]
    by_cases hp2 : p = 2
    · subst hp2
      have h108_2 : (108 : ℕ).factorization 2 = 2 := by
        rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.Prime.factorization_pow (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
        simp
      rw [h108_2]
      have hmem1 : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hmem2 : 2 ∈ (Finset.Ico 1 b).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
        ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
      have h1 := o368692_step_two n
      have h2 := o368692_step_four n
      have hrest : ∑ r ∈ ((Finset.Ico 1 b).erase 1).erase 2,
            ((4 * n + 2) / 2 ^ r + (2 * n + 3) / 2 ^ r + 2 * ((6 * n + 5) / 2 ^ r)) ≤
          ∑ r ∈ ((Finset.Ico 1 b).erase 1).erase 2,
            ((12 * n + 6) / 2 ^ r + (6 * n + 9) / 2 ^ r) :=
        Finset.sum_le_sum fun r _ => o368692_step_nonneg n (2 ^ r) (pow_pos (by norm_num) r)
      simp only [pow_one, show (2 : ℕ) ^ 2 = 4 by norm_num] at *
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have h108_3 : (108 : ℕ).factorization 3 = 3 := by
          rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num,
            Nat.factorization_mul (by norm_num) (by norm_num),
            Nat.Prime.factorization_pow (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
          simp
        rw [h108_3]
        by_cases hn0 : n = 0
        · subst hn0
          have hmem1 : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          have hmem2 : 2 ∈ (Finset.Ico 1 b).erase 1 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
          rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
            ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
          have hrest : ∑ r ∈ ((Finset.Ico 1 b).erase 1).erase 2,
                ((4 * 0 + 2) / 3 ^ r + (2 * 0 + 3) / 3 ^ r + 2 * ((6 * 0 + 5) / 3 ^ r)) ≤
              ∑ r ∈ ((Finset.Ico 1 b).erase 1).erase 2,
                ((12 * 0 + 6) / 3 ^ r + (6 * 0 + 9) / 3 ^ r) :=
            Finset.sum_le_sum fun r _ => o368692_step_nonneg 0 (3 ^ r) (pow_pos (by norm_num) r)
          norm_num at *
          omega
        · obtain ⟨r₀, hr0_ge, hr0_le, hr0_step⟩ := o368692_step_three_extra n (by omega)
          have hr0_lt : r₀ < b := by
            have h1 : r₀ < 3 ^ r₀ := lt_of_lt_of_le Nat.lt_two_pow_self
              (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) r₀)
            omega
          have hmem1 : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          have hmemr : r₀ ∈ (Finset.Ico 1 b).erase 1 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, hr0_lt⟩⟩
          rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmemr,
            ← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmemr]
          have h1 := o368692_step_three n
          have hrest : ∑ r ∈ ((Finset.Ico 1 b).erase 1).erase r₀,
                ((4 * n + 2) / 3 ^ r + (2 * n + 3) / 3 ^ r + 2 * ((6 * n + 5) / 3 ^ r)) ≤
              ∑ r ∈ ((Finset.Ico 1 b).erase 1).erase r₀,
                ((12 * n + 6) / 3 ^ r + (6 * n + 9) / 3 ^ r) :=
            Finset.sum_le_sum fun r _ => o368692_step_nonneg n (3 ^ r) (pow_pos (by norm_num) r)
          simp only [pow_one] at *
          omega
      · have h108_p : (108 : ℕ).factorization p = 0 := by
          refine Nat.factorization_eq_zero_of_not_dvd ?_
          intro hdvd
          have hfac : 108 = 2 ^ 2 * 3 ^ 3 := by norm_num
          rw [hfac] at hdvd
          rcases hp.dvd_mul.mp hdvd with h2 | h3
          · rcases (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h2) with
              h1 | h2'
            · exact hp.ne_one h1
            · exact hp2 h2'
          · rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h3) with
              h1 | h3'
            · exact hp.ne_one h1
            · exact hp3 h3'
        rw [h108_p, zero_add]
        exact Finset.sum_le_sum fun r _ => o368692_step_nonneg n (p ^ r) (pow_pos hp.pos r)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OpenProofs.OeisA368692
