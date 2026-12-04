import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Mod-4 Character Divisor Sum `R(m) = ∑_{d ≤ m} χ₄(d) ⌊m / d⌋`

We define the non-principal character `χ₄` mod 4, its divisor sum `r(m) = ∑_{d ∣ m} χ₄(d)`,
and partial sum `R(m) = ∑_{k=1}^m r(k)`, and establish:
1. Exact arithmetic identity:
   `∑_{m=1}^n r(m) log m = ∑_{q=1}^n Λ(q) (1 + χ₄(q)) R(⌊n / q⌋)`.
2. Non-negativity `0 ≤ R(m)`.
3. Explicit Dirichlet hyperbola bounds on `|R(m) - (π / 4) * m|` (and a sharper lower bound
   for `m ≥ 101`).
4. Explicit summation-by-parts upper bound on `∑_{m=1}^n r(m) log m - (π / 4) * log (n !)`.
-/

open Finset Real ArithmeticFunction Filter Topology
open scoped Nat

namespace OpenProofs.Lib.Chi4DivisorSum

/-! ## Section 1: Character `χ₄`, `r(m)`, `R(m)`, and exact identity -/

/-- Non-principal character mod 4 as an integer. -/
def chi4Int (m : ℕ) : ℤ :=
  if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

/-- Non-principal character mod 4 as a real number. -/
def chi4 (m : ℕ) : ℝ := (chi4Int m : ℝ)

lemma chi4Int_mul (a b : ℕ) : chi4Int (a * b) = chi4Int a * chi4Int b := by
  unfold chi4Int
  have hmod : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rw [hmod]
  have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  exact_mod_cast chi4Int_mul a b

lemma chi4Int_bounds (m : ℕ) : -1 ≤ chi4Int m ∧ chi4Int m ≤ 1 := by
  unfold chi4Int
  split_ifs <;> norm_num

lemma one_add_chi4_nonneg (m : ℕ) : 0 ≤ 1 + chi4 m := by
  unfold chi4
  have h : (-1 : ℝ) ≤ (chi4Int m : ℝ) := by exact_mod_cast (chi4Int_bounds m).1
  linarith

lemma one_add_chi4_le_two (m : ℕ) : 1 + chi4 m ≤ 2 := by
  unfold chi4
  have h : (chi4Int m : ℝ) ≤ 1 := by exact_mod_cast (chi4Int_bounds m).2
  linarith

lemma chi4_eq_one_of_mod_four_eq_one {m : ℕ} (hm : m % 4 = 1) : chi4 m = 1 := by
  simp [chi4, chi4Int, hm]

lemma chi4_eq_zero_of_even {m : ℕ} (hm : 2 ∣ m) : chi4 m = 0 := by
  unfold chi4 chi4Int
  have h1 : m % 4 ≠ 1 := by omega
  have h3 : m % 4 ≠ 3 := by omega
  simp [h1, h3]

/-- `r(m) = ∑_{d ∣ m} χ₄(d)`. -/
def r (m : ℕ) : ℝ := ∑ d ∈ m.divisors, chi4 d

/-- `R(m) = ∑_{k=1}^m r(k)`. -/
def R (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, r k

/-- Computable integer form `RInt(m) = ∑_{d=1}^m χ₄(d) * (m / d)`. -/
def RInt (m : ℕ) : ℤ := ∑ d ∈ Icc 1 m, chi4Int d * ((m / d : ℕ) : ℤ)

lemma R_zero : R 0 = 0 := by simp [R]

/-- Double-sum identity: `R(m) = ∑_{d=1}^m χ₄(d) * ⌊m / d⌋`. -/
lemma R_eq_sum_div (m : ℕ) : R m = ∑ d ∈ Icc 1 m, chi4 d * ((m / d : ℕ) : ℝ) := by
  let S : Finset (ℕ × ℕ) := (Icc 1 m ×ˢ Icc 1 m).filter (fun p => p.1 * p.2 ≤ m)
  have hL : R m = ∑ p ∈ S, chi4 p.1 := by
    unfold R r
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.2, a.1 / a.2)) ?_ ?_ ?_ ?_
    · intro ⟨k, d⟩ ha
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha
      obtain ⟨⟨hk1, hkm⟩, ⟨hd_dvd, hk0⟩⟩ := ha
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hdm : d ≤ m := (Nat.le_of_dvd (by omega) hd_dvd).trans hkm
      have hkd1 : 1 ≤ k / d := by
        obtain ⟨q, rfl⟩ := hd_dvd
        have hq : 1 ≤ q := by
          rcases q with _ | q
          · simp at hk0
          · omega
        rwa [Nat.mul_div_cancel_left _ (by omega)]
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
      have hkdm : k / d ≤ m := (Nat.div_le_self k d).trans hkm
      simp only [S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hd1, hdm⟩, ⟨hkd1, hkdm⟩⟩, by omega⟩
    · intro ⟨k₁, d₁⟩ ha₁ ⟨k₂, d₂⟩ ha₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hd, hdiv⟩
      subst hd
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha₁ ha₂
      have hk1 : d₁ * (k₁ / d₁) = k₁ := Nat.mul_div_cancel' ha₁.2.1
      have hk2 : d₁ * (k₂ / d₁) = k₂ := Nat.mul_div_cancel' ha₂.2.1
      have : k₁ = k₂ := by rw [← hk1, ← hk2, hdiv]
      subst this; rfl
    · intro ⟨d, q⟩ hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨hd1, _⟩, ⟨hq1, _⟩⟩, hdq⟩ := hp
      refine ⟨⟨d * q, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith, hdq⟩, ⟨dvd_mul_right d q, by positivity⟩⟩
      · exact Prod.ext rfl (Nat.mul_div_cancel_left q (by omega))
    · intro ⟨_, _⟩ _; rfl
  have hR : ∑ d ∈ Icc 1 m, chi4 d * ((m / d : ℕ) : ℝ) = ∑ p ∈ S, chi4 p.1 := by
    have hcard : ∀ d ∈ Icc 1 m,
        chi4 d * ((m / d : ℕ) : ℝ) = ∑ _q ∈ Icc 1 (m / d), chi4 d := by
      intro d _
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hcard, Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
    · intro ⟨d, q⟩ ha
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hd1, hdm⟩, ⟨hq1, hqm⟩⟩ := ha
      have hdq : d * q ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hqm
        linarith [Nat.mul_comm q d]
      have hqm' : q ≤ m := (Nat.le_mul_of_pos_left q (by omega : 0 < d)).trans hdq
      simp only [S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hd1, hdm⟩, ⟨hq1, hqm'⟩⟩, hdq⟩
    · intro ⟨d₁, q₁⟩ _ ⟨d₂, q₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      cases heq.1; cases heq.2; rfl
    · intro ⟨d, q⟩ hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨hd1, hdm⟩, ⟨hq1, _⟩⟩, hdq⟩ := hp
      refine ⟨⟨d, q⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨hd1, hdm⟩, ⟨hq1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
        (by rw [Nat.mul_comm]; exact hdq)⟩⟩
    · intro ⟨_, _⟩ _; rfl
  rw [hL, hR]

lemma R_eq_RInt (m : ℕ) : R m = (RInt m : ℝ) := by
  rw [R_eq_sum_div]
  unfold RInt chi4
  push_cast
  rfl

/-- Elementary non-negativity: `0 ≤ R(m)` for all `m`. -/
lemma R_nonneg (m : ℕ) : 0 ≤ R m := by
  rw [R_eq_sum_div]
  -- Extend sum to `4 * (m + 1)` where terms `d > m` have `m / d = 0`, then group in blocks of 4.
  have hext : ∑ d ∈ Icc 1 m, chi4 d * ((m / d : ℕ) : ℝ) =
      ∑ d ∈ Icc 1 (4 * (m + 1)), chi4 d * ((m / d : ℕ) : ℝ) := by
    refine Finset.sum_subset (Icc_subset_Icc_right (by omega)) fun d hd hd' => ?_
    simp only [mem_Icc] at hd hd'
    have hgt : m < d := by omega
    rw [Nat.div_eq_of_lt hgt]
    simp
  rw [hext]
  have hblocks : ∀ K : ℕ,
      ∑ d ∈ Icc 1 (4 * K), chi4 d * ((m / d : ℕ) : ℝ) =
        ∑ j ∈ range K, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsplit : Icc 1 (4 * (k + 1)) =
          Icc 1 (4 * k) ∪ {4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4} := by
        ext x
        simp only [mem_Icc, mem_union, mem_insert, mem_singleton]
        omega
      have hdisj : Disjoint (Icc 1 (4 * k)) {4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4} := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Icc, mem_insert, mem_singleton] at hx1 hx2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hne1 : 4 * k + 1 ≠ 4 * k + 2 ∧ 4 * k + 1 ≠ 4 * k + 3 ∧ 4 * k + 1 ≠ 4 * k + 4 := by omega
      have hne2 : 4 * k + 2 ≠ 4 * k + 3 ∧ 4 * k + 2 ≠ 4 * k + 4 := by omega
      have hne3 : 4 * k + 3 ≠ 4 * k + 4 := by omega
      simp only [hne1.1, hne1.2.1, hne1.2.2, hne2.1, hne2.2, hne3, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
      have hc1 : chi4 (4 * k + 1) = 1 := by unfold chi4 chi4Int; simp [show (4 * k + 1) % 4 = 1 by omega]
      have hc2 : chi4 (4 * k + 2) = 0 := chi4_eq_zero_of_even (by omega)
      have hc3 : chi4 (4 * k + 3) = -1 := by
        unfold chi4 chi4Int
        rw [if_neg (by omega), if_pos (by omega)]
        norm_num
      have hc4 : chi4 (4 * k + 4) = 0 := chi4_eq_zero_of_even (by omega)
      rw [hc1, hc2, hc3, hc4]
      ring
  rw [hblocks (m + 1)]
  refine Finset.sum_nonneg fun j _ => ?_
  have hle : m / (4 * j + 3) ≤ m / (4 * j + 1) :=
    Nat.div_le_div_left (by omega : 4 * j + 1 ≤ 4 * j + 3) (by omega : 0 < 4 * j + 1)
  have hleR : ((m / (4 * j + 3) : ℕ) : ℝ) ≤ ((m / (4 * j + 1) : ℕ) : ℝ) := by exact_mod_cast hle
  linarith

/-- Pointwise Dirichlet-convolution identity:
`r(m) * log m = ∑_{q ∣ m} Λ(q) * (1 + χ₄(q)) * r(m / q)` for `m ≥ 1`. -/
lemma r_mul_log_eq {m : ℕ} (hm : 1 ≤ m) :
    r m * Real.log (m : ℝ) = ∑ q ∈ m.divisors, Λ q * (1 + chi4 q) * r (m / q) := by
  have hm0 : m ≠ 0 := by omega
  -- Split `log m = log d + log (m / d)` for each `d ∣ m`.
  have hsplit : r m * Real.log (m : ℝ) =
      (∑ d ∈ m.divisors, chi4 d * Real.log (d : ℝ)) +
        (∑ d ∈ m.divisors, chi4 d * Real.log ((m / d : ℕ) : ℝ)) := by
    unfold r
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have hmul : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hsplit]
  -- Term 1: `∑_{d ∣ m} χ₄(d) log d = ∑_{q ∣ m} Λ(q) χ₄(q) r(m / q)`.
  have hT1 : ∑ d ∈ m.divisors, chi4 d * Real.log (d : ℝ) =
      ∑ q ∈ m.divisors, Λ q * chi4 q * r (m / q) := by
    have h1 : ∑ d ∈ m.divisors, chi4 d * Real.log (d : ℝ) =
        ∑ d ∈ m.divisors, ∑ q ∈ d.divisors, chi4 d * Λ q := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    have h2 : ∑ q ∈ m.divisors, Λ q * chi4 q * r (m / q) =
        ∑ q ∈ m.divisors, ∑ u ∈ (m / q).divisors, Λ q * chi4 q * chi4 u := by
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold r
      rw [Finset.mul_sum]
    rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => ⟨a.2, a.1 / a.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, q⟩ ha
      simp only [mem_sigma, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨hdm, _⟩, ⟨hqd, hd0⟩⟩ := ha
      have hqm : q ∣ m := dvd_trans hqd hdm
      have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqd (by omega)
      have hmq0 : m / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq_pos).ne'
      have hdq_dvd : d / q ∣ m / q := by
        obtain ⟨k, rfl⟩ := hdm
        obtain ⟨u, rfl⟩ := hqd
        have h1 : q * u / q = u := Nat.mul_div_cancel_left u hq_pos
        have h2 : q * u * k / q = u * k := by
          rw [Nat.mul_assoc, Nat.mul_div_cancel_left (u * k) hq_pos]
        rw [h1, h2]
        exact dvd_mul_right u k
      exact ⟨⟨hqm, hm0⟩, ⟨hdq_dvd, hmq0⟩⟩
    · intro ⟨d₁, q₁⟩ ha₁ ⟨d₂, q₂⟩ ha₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hq, hdiv⟩ := heq
      subst hq
      simp only [mem_sigma, Nat.mem_divisors] at ha₁ ha₂
      have hd1 : q₁ * (d₁ / q₁) = d₁ := Nat.mul_div_cancel' ha₁.2.1
      have hd2 : q₁ * (d₂ / q₁) = d₂ := Nat.mul_div_cancel' ha₂.2.1
      have hd : d₁ = d₂ := by rw [← hd1, ← hd2, hdiv]
      subst hd
      rfl
    · intro ⟨q, u⟩ hb
      simp only [mem_sigma, Nat.mem_divisors] at hb
      obtain ⟨⟨hqm, _⟩, ⟨hu, _⟩⟩ := hb
      have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqm (by omega)
      have hqu_dvd : q * u ∣ m := by
        obtain ⟨k, hk⟩ := hu
        refine ⟨k, ?_⟩
        rw [Nat.mul_assoc, ← hk, Nat.mul_div_cancel' hqm]
      have hqu0 : q * u ≠ 0 := by
        have : 0 < u := Nat.pos_of_dvd_of_pos hu (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq_pos)
        positivity
      refine ⟨⟨q * u, q⟩, ?_, ?_⟩
      · simp only [mem_sigma, Nat.mem_divisors]
        exact ⟨⟨hqu_dvd, hm0⟩, ⟨dvd_mul_right q u, hqu0⟩⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left u hq_pos
    · intro ⟨d, q⟩ ha
      simp only [mem_sigma, Nat.mem_divisors] at ha
      have hd_eq : d = q * (d / q) := (Nat.mul_div_cancel' ha.2.1).symm
      conv_lhs => rw [hd_eq, chi4_mul]
      ring
  -- Term 2: `∑_{d ∣ m} χ₄(d) log (m / d) = ∑_{q ∣ m} Λ(q) r(m / q)`.
  have hT2 : ∑ d ∈ m.divisors, chi4 d * Real.log ((m / d : ℕ) : ℝ) =
      ∑ q ∈ m.divisors, Λ q * r (m / q) := by
    have h1 : ∑ d ∈ m.divisors, chi4 d * Real.log ((m / d : ℕ) : ℝ) =
        ∑ d ∈ m.divisors, ∑ q ∈ (m / d).divisors, chi4 d * Λ q := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    have h2 : ∑ q ∈ m.divisors, Λ q * r (m / q) =
        ∑ q ∈ m.divisors, ∑ d ∈ (m / q).divisors, Λ q * chi4 d := by
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold r
      rw [Finset.mul_sum]
    rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, q⟩ ha
      simp only [mem_sigma, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨hdm, _⟩, ⟨hqmd, hmd0⟩⟩ := ha
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
      have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqmd (Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos)
      obtain ⟨k, hk⟩ := hqmd
      have hmul : d * q * k = m := by
        rw [Nat.mul_assoc, ← hk, Nat.mul_div_cancel' hdm]
      have hqm : q ∣ m := ⟨d * k, by linarith⟩
      have hdmq : d ∣ m / q := by
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq_pos
        rw [Nat.mul_div_cancel' hqm]
        linarith
      exact ⟨⟨hqm, hm0⟩, ⟨hdmq, (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq_pos).ne'⟩⟩
    · intro ⟨d₁, q₁⟩ _ ⟨d₂, q₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      cases heq.1; cases heq.2; rfl
    · intro ⟨q, d⟩ hb
      simp only [mem_sigma, Nat.mem_divisors] at hb
      obtain ⟨⟨hqm, _⟩, ⟨hdmq, hmq0⟩⟩ := hb
      have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqm (by omega)
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdmq (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq_pos)
      obtain ⟨k, hk⟩ := hdmq
      have hmul : q * d * k = m := by
        rw [Nat.mul_assoc, ← hk, Nat.mul_div_cancel' hqm]
      have hdm : d ∣ m := ⟨q * k, by linarith⟩
      have hqmd : q ∣ m / d := by
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        rw [Nat.mul_div_cancel' hdm]
        linarith
      refine ⟨⟨d, q⟩, ?_, rfl⟩
      simp only [mem_sigma, Nat.mem_divisors]
      exact ⟨⟨hdm, hm0⟩, ⟨hqmd, (Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos).ne'⟩⟩
    · intro ⟨d, q⟩ _; ring
  rw [hT1, hT2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Global arithmetic identity:
`∑_{m=1}^n r(m) log m = ∑_{q=1}^n Λ(q) (1 + χ₄(q)) R(⌊n / q⌋)`. -/
theorem sum_r_mul_log (n : ℕ) :
    ∑ m ∈ Icc 1 n, r m * Real.log (m : ℝ) =
      ∑ q ∈ Icc 1 n, Λ q * (1 + chi4 q) * R (n / q) := by
  have h1 : ∑ m ∈ Icc 1 n, r m * Real.log (m : ℝ) =
      ∑ m ∈ Icc 1 n, ∑ q ∈ m.divisors, Λ q * (1 + chi4 q) * r (m / q) :=
    Finset.sum_congr rfl fun m hm => r_mul_log_eq (mem_Icc.mp hm).1
  have h2 : ∑ q ∈ Icc 1 n, Λ q * (1 + chi4 q) * R (n / q) =
      ∑ q ∈ Icc 1 n, ∑ t ∈ Icc 1 (n / q), Λ q * (1 + chi4 q) * r t := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold R
    rw [Finset.mul_sum]
  rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.2, a.1 / a.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, q⟩ ha
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha ⊢
    obtain ⟨⟨hm1, hmn⟩, ⟨hqm, hm0⟩⟩ := ha
    have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hqm (by omega)
    have hqn : q ≤ n := (Nat.le_of_dvd (by omega) hqm).trans hmn
    have hmq1 : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) (by omega)
    have hmqn : m / q ≤ n / q := Nat.div_le_div_right hmn
    exact ⟨⟨hq1, hqn⟩, ⟨hmq1, hmqn⟩⟩
  · intro ⟨m₁, q₁⟩ ha₁ ⟨m₂, q₂⟩ ha₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hq, hdiv⟩ := heq
    subst hq
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha₁ ha₂
    have hm1 : q₁ * (m₁ / q₁) = m₁ := Nat.mul_div_cancel' ha₁.2.1
    have hm2 : q₁ * (m₂ / q₁) = m₂ := Nat.mul_div_cancel' ha₂.2.1
    have hm : m₁ = m₂ := by rw [← hm1, ← hm2, hdiv]
    subst hm
    rfl
  · intro ⟨q, t⟩ hb
    simp only [mem_sigma, mem_Icc] at hb
    obtain ⟨⟨hq1, hqn⟩, ⟨ht1, htn⟩⟩ := hb
    have hqt_le : q * t ≤ n := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp htn
      linarith [Nat.mul_comm t q]
    refine ⟨⟨q * t, q⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨by nlinarith, hqt_le⟩, ⟨dvd_mul_right q t, by positivity⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_cancel_left t (by omega)
  · intro ⟨_, _⟩ _; rfl

/-! ## Section 2: Leibniz tail bounds and Dirichlet hyperbola bounds on `R(m)` -/

/-- Paired Leibniz term `1 / (4j + 1) - 1 / (4j + 3)`. -/
noncomputable def leibnizPair (j : ℕ) : ℝ :=
  1 / (4 * (j : ℝ) + 1) - 1 / (4 * (j : ℝ) + 3)

lemma sum_leibnizPair_eq_even_leibniz (k : ℕ) :
    ∑ j ∈ range k, leibnizPair j = ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [heven, hodd]
    unfold leibnizPair
    push_cast
    ring

lemma tendsto_sum_leibnizPair :
    Tendsto (fun k : ℕ => ∑ j ∈ range k, leibnizPair j) atTop (𝓝 (π / 4)) := by
  have h1 := Real.tendsto_sum_pi_div_four
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hcomp := h1.comp h2
  refine hcomp.congr fun k => ?_
  exact (sum_leibnizPair_eq_even_leibniz k).symm

lemma leibnizPair_tail_bounds {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    1 / (2 * (4 * (k : ℝ) + 1)) - 1 / (2 * (4 * (N : ℝ) + 1)) ≤
      ∑ j ∈ Ico k N, leibnizPair j ∧
    ∑ j ∈ Ico k N, leibnizPair j ≤
      1 / (2 * (4 * (k : ℝ) - 1)) - 1 / (2 * (4 * (N : ℝ) - 1)) := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm]
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (hk.trans hkm)
    have h1 : (0 : ℝ) < 4 * (m : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by linarith
    have h3 : (0 : ℝ) < 4 * (m : ℝ) + 3 := by linarith
    have h4 : (0 : ℝ) < 4 * (m : ℝ) + 5 := by linarith
    have hlo : 1 / (2 * (4 * (m : ℝ) + 1)) - 1 / (2 * (4 * ((m + 1 : ℕ) : ℝ) + 1)) ≤
        leibnizPair m := by
      unfold leibnizPair
      push_cast
      have hL : 1 / (2 * (4 * (m : ℝ) + 1)) - 1 / (2 * (4 * ((m : ℝ) + 1) + 1)) =
          2 / ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 5)) := by
        field_simp [h2.ne', show (4 * ((m : ℝ) + 1) + 1) ≠ 0 by linarith, h4.ne']
        ring
      have hR : 1 / (4 * (m : ℝ) + 1) - 1 / (4 * (m : ℝ) + 3) =
          2 / ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3)) := by
        field_simp [h2.ne', h3.ne']
        ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hhi : leibnizPair m ≤
        1 / (2 * (4 * (m : ℝ) - 1)) - 1 / (2 * (4 * ((m + 1 : ℕ) : ℝ) - 1)) := by
      unfold leibnizPair
      push_cast
      have hL : 1 / (4 * (m : ℝ) + 1) - 1 / (4 * (m : ℝ) + 3) =
          2 / ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3)) := by
        field_simp [h2.ne', h3.ne']
        ring
      have hR : 1 / (2 * (4 * (m : ℝ) - 1)) - 1 / (2 * (4 * ((m : ℝ) + 1) - 1)) =
          2 / ((4 * (m : ℝ) - 1) * (4 * (m : ℝ) + 3)) := by
        field_simp [h1.ne', show (4 * ((m : ℝ) + 1) - 1) ≠ 0 by linarith, h3.ne']
        ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Explicit Leibniz tail bounds for every `k ≥ 1`. -/
lemma sum_leibnizPair_bounds {k : ℕ} (hk : 1 ≤ k) :
    π / 4 - 1 / (2 * (4 * (k : ℝ) - 1)) ≤ ∑ j ∈ range k, leibnizPair j ∧
    ∑ j ∈ range k, leibnizPair j ≤ π / 4 - 1 / (2 * (4 * (k : ℝ) + 1)) := by
  have htend : Tendsto (fun N : ℕ => ∑ j ∈ range N, leibnizPair j - ∑ j ∈ range k, leibnizPair j)
      atTop (𝓝 (π / 4 - ∑ j ∈ range k, leibnizPair j)) :=
    tendsto_sum_leibnizPair.sub tendsto_const_nhds
  have htend_lo : Tendsto (fun N : ℕ => 1 / (2 * (4 * (k : ℝ) + 1)) - 1 / (2 * (4 * (N : ℝ) + 1)))
      atTop (𝓝 (1 / (2 * (4 * (k : ℝ) + 1)) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hinf : Tendsto (fun N : ℕ => 2 * (4 * (N : ℝ) + 1)) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨N0, hN0⟩ := exists_nat_gt b
      refine ⟨N0, fun n hn => ?_⟩
      have : (N0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact tendsto_const_nhds.div_atTop hinf
  have htend_hi : Tendsto (fun N : ℕ => 1 / (2 * (4 * (k : ℝ) - 1)) - 1 / (2 * (4 * (N : ℝ) - 1)))
      atTop (𝓝 (1 / (2 * (4 * (k : ℝ) - 1)) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hinf : Tendsto (fun N : ℕ => 2 * (4 * (N : ℝ) - 1)) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨N0, hN0⟩ := exists_nat_gt (b + 2)
      refine ⟨N0, fun n hn => ?_⟩
      have : (N0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact tendsto_const_nhds.div_atTop hinf
  have hdiff_eq : ∀ N ≥ k, ∑ j ∈ range N, leibnizPair j - ∑ j ∈ range k, leibnizPair j =
      ∑ j ∈ Ico k N, leibnizPair j := fun N hN => by
    have := Finset.sum_range_add_sum_Ico leibnizPair hN
    linarith
  have hlo : 1 / (2 * (4 * (k : ℝ) + 1)) - 0 ≤ π / 4 - ∑ j ∈ range k, leibnizPair j := by
    refine le_of_tendsto_of_tendsto htend_lo htend ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [hdiff_eq N hN]
    exact (leibnizPair_tail_bounds hk hN).1
  have hhi : π / 4 - ∑ j ∈ range k, leibnizPair j ≤ 1 / (2 * (4 * (k : ℝ) - 1)) - 0 := by
    refine le_of_tendsto_of_tendsto htend htend_hi ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [hdiff_eq N hN]
    exact (leibnizPair_tail_bounds hk hN).2
  exact ⟨by linarith, by linarith⟩

/-- Partial sum of `chi4Int` over `[1, N]` is always `0` or `1`. -/
lemma sum_chi4Int_Icc (N : ℕ) :
    ∑ a ∈ Icc 1 N, chi4Int a = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    unfold chi4Int
    have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    have hk1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    rw [hk1]
    interval_cases (k % 4) <;> norm_num

lemma sum_chi4Int_Icc_shifted (k N : ℕ) :
    0 ≤ ∑ a ∈ Icc (4 * k + 1) N, chi4Int a ∧ ∑ a ∈ Icc (4 * k + 1) N, chi4Int a ≤ 1 := by
  by_cases hN : N ≤ 4 * k
  · have hemp : Icc (4 * k + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  · have hsplit : Icc 1 N = Icc 1 (4 * k) ∪ Icc (4 * k + 1) N := by
      ext x
      simp only [mem_Icc, mem_union]
      omega
    have hdisj : Disjoint (Icc 1 (4 * k)) (Icc (4 * k + 1) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2
      omega
    have hsum : ∑ a ∈ Icc 1 N, chi4Int a =
        ∑ a ∈ Icc 1 (4 * k), chi4Int a + ∑ a ∈ Icc (4 * k + 1) N, chi4Int a := by
      rw [hsplit, Finset.sum_union hdisj]
    have h4k : ∑ a ∈ Icc 1 (4 * k), chi4Int a = 0 := by
      rw [sum_chi4Int_Icc]
      have : (4 * k) % 4 = 0 := by omega
      simp [this]
    have hNsum := sum_chi4Int_Icc N
    rw [h4k, zero_add] at hsum
    rw [← hsum, hNsum]
    split_ifs <;> norm_num

/-- Dirichlet hyperbola split for `R(m)` at threshold `4 * k`. -/
lemma R_hyperbola_split (m k : ℕ) (hk : 1 ≤ k) :
    0 ≤ R m - ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) ∧
    R m - ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) ≤
      (m : ℝ) / (4 * (k : ℝ)) := by
  let S : Finset (ℕ × ℕ) := (Icc 1 m ×ˢ Icc 1 m).filter (fun p => p.1 * p.2 ≤ m)
  let S1 : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ 4 * k)
  let S2 : Finset (ℕ × ℕ) := S.filter (fun p => ¬ p.1 ≤ 4 * k)
  have hR_S : R m = ∑ p ∈ S, chi4 p.1 := by
    rw [R_eq_sum_div]
    have hcard : ∀ d ∈ Icc 1 m, chi4 d * ((m / d : ℕ) : ℝ) = ∑ _q ∈ Icc 1 (m / d), chi4 d :=
      fun d _ => by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hcard, Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
    · intro ⟨d, q⟩ ha
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hd1, hdm⟩, ⟨hq1, hqm⟩⟩ := ha
      have hdq : d * q ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hqm
        linarith [Nat.mul_comm q d]
      have hqm' : q ≤ m := (Nat.le_mul_of_pos_left q (by omega : 0 < d)).trans hdq
      simp only [S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hd1, hdm⟩, ⟨hq1, hqm'⟩⟩, hdq⟩
    · intro ⟨d₁, q₁⟩ _ ⟨d₂, q₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl
    · intro ⟨d, q⟩ hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨hd1, hdm⟩, ⟨hq1, _⟩⟩, hdq⟩ := hp
      refine ⟨⟨d, q⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨hd1, hdm⟩, ⟨hq1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
        (by rw [Nat.mul_comm]; exact hdq)⟩⟩
    · intro ⟨_, _⟩ _; rfl
  have hS_split : ∑ p ∈ S, chi4 p.1 = ∑ p ∈ S1, chi4 p.1 + ∑ p ∈ S2, chi4 p.1 :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 ≤ 4 * k) (fun p => chi4 p.1)).symm
  -- Evaluate `∑_{p ∈ S1} chi4 p.1` as the paired floor sum over `j < k`.
  have hS1_eq : ∑ p ∈ S1, chi4 p.1 =
      ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) := by
    have h1 : ∑ p ∈ S1, chi4 p.1 = ∑ a ∈ Icc 1 (4 * k), chi4 a * ((m / a : ℕ) : ℝ) := by
      have hcard : ∀ a ∈ Icc 1 (4 * k),
          chi4 a * ((m / a : ℕ) : ℝ) = ∑ _b ∈ Icc 1 (m / a), chi4 a :=
        fun a _ => by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hcard, Finset.sum_sigma']
      refine (Finset.sum_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_).symm
      · intro ⟨a, b⟩ ha
        simp only [mem_sigma, mem_Icc] at ha
        obtain ⟨⟨ha1, ha4k⟩, ⟨hb1, hbm⟩⟩ := ha
        have hab : a * b ≤ m := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbm
          linarith [Nat.mul_comm b a]
        have ham : a ≤ m := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hab
        have hbm' : b ≤ m := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hab
        simp only [S1, S, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨⟨ha1, ham⟩, ⟨hb1, hbm'⟩⟩, hab⟩, ha4k⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl
      · intro ⟨a, b⟩ hp
        simp only [S1, S, mem_filter, mem_product, mem_Icc] at hp
        obtain ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, ha4k⟩ := hp
        refine ⟨⟨a, b⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_Icc]
        exact ⟨⟨ha1, ha4k⟩, ⟨hb1, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
          (by rw [Nat.mul_comm]; exact hab)⟩⟩
      · intro ⟨_, _⟩ _; rfl
    rw [h1]
    clear h1 hS_split hR_S S1 S2 S hk
    induction k with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsp : Icc 1 (4 * (t + 1)) =
          Icc 1 (4 * t) ∪ {4 * t + 1, 4 * t + 2, 4 * t + 3, 4 * t + 4} := by
        ext x; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
      have hdj : Disjoint (Icc 1 (4 * t)) {4 * t + 1, 4 * t + 2, 4 * t + 3, 4 * t + 4} := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [mem_Icc, mem_insert, mem_singleton] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      have hne1 : 4 * t + 1 ≠ 4 * t + 2 ∧ 4 * t + 1 ≠ 4 * t + 3 ∧ 4 * t + 1 ≠ 4 * t + 4 := by omega
      have hne2 : 4 * t + 2 ≠ 4 * t + 3 ∧ 4 * t + 2 ≠ 4 * t + 4 := by omega
      have hne3 : 4 * t + 3 ≠ 4 * t + 4 := by omega
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne1.1, hne1.2.1,
        hne1.2.2, hne2.1, hne2.2, hne3, or_self, not_false_eq_true, Finset.sum_singleton]
      have hc1 : chi4 (4 * t + 1) = 1 := by unfold chi4 chi4Int; simp [show (4 * t + 1) % 4 = 1 by omega]
      have hc2 : chi4 (4 * t + 2) = 0 := chi4_eq_zero_of_even (by omega)
      have hc3 : chi4 (4 * t + 3) = -1 := by
        unfold chi4 chi4Int
        rw [if_neg (by omega), if_pos (by omega)]
        norm_num
      have hc4 : chi4 (4 * t + 4) = 0 := chi4_eq_zero_of_even (by omega)
      rw [hc1, hc2, hc3, hc4]
      ring
  -- Evaluate `∑_{p ∈ S2} chi4 p.1` by summing `b` first.
  have hS2_eq : ∑ p ∈ S2, chi4 p.1 =
      ∑ b ∈ Icc 1 (m / (4 * k)), ∑ a ∈ Icc (4 * k + 1) (m / b), chi4 a := by
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_).symm
    · intro ⟨b, a⟩ ha
      simp only [mem_sigma, mem_Icc] at ha
      obtain ⟨⟨hb1, hbm⟩, ⟨ha4k, ham⟩⟩ := ha
      have hab : a * b ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp ham
        exact this
      have ham' : a ≤ m := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hab
      have hbm' : b ≤ m := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hab
      simp only [S2, S, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨by omega, ham'⟩, ⟨hb1, hbm'⟩⟩, hab⟩, by omega⟩
    · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl
    · intro ⟨a, b⟩ hp
      simp only [S2, S, mem_filter, mem_product, mem_Icc] at hp
      obtain ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, hna⟩ := hp
      have ha4k : 4 * k + 1 ≤ a := by omega
      have hb4k : b ≤ m / (4 * k) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)]
        calc b * (4 * k) ≤ b * a := Nat.mul_le_mul_left b (by omega)
          _ = a * b := Nat.mul_comm b a
          _ ≤ m := hab
      have hab' : a ≤ m / b := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hab
      refine ⟨⟨b, a⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨hb1, hb4k⟩, ⟨ha4k, hab'⟩⟩
    · intro ⟨_, _⟩ _; rfl
  have hdiff : R m - ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) =
      ∑ b ∈ Icc 1 (m / (4 * k)), ∑ a ∈ Icc (4 * k + 1) (m / b), chi4 a := by
    rw [hR_S, hS_split, hS1_eq, hS2_eq]
    ring
  rw [hdiff]
  constructor
  · refine Finset.sum_nonneg fun b _ => ?_
    have h0 : (0 : ℝ) ≤ ((∑ a ∈ Icc (4 * k + 1) (m / b), chi4Int a : ℤ) : ℝ) := by
      exact_mod_cast (sum_chi4Int_Icc_shifted k (m / b)).1
    simpa [chi4] using h0
  · calc ∑ b ∈ Icc 1 (m / (4 * k)), ∑ a ∈ Icc (4 * k + 1) (m / b), chi4 a
        ≤ ∑ _b ∈ Icc 1 (m / (4 * k)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have h1 : ((∑ a ∈ Icc (4 * k + 1) (m / b), chi4Int a : ℤ) : ℝ) ≤ 1 := by
            exact_mod_cast (sum_chi4Int_Icc_shifted k (m / b)).2
          simpa [chi4] using h1
      _ = ((m / (4 * k) : ℕ) : ℝ) := by simp
      _ ≤ (m : ℝ) / (4 * (k : ℝ)) := by
          have hk0 : (0 : ℝ) < 4 * (k : ℝ) := by positivity
          rw [le_div_iff₀ hk0]
          exact_mod_cast Nat.div_mul_le_self m (4 * k)

/-- General hyperbola lower bound for any `m ≥ 1, k ≥ 1`. -/
lemma R_ge_hyperbola (m k : ℕ) (hk : 1 ≤ k) :
    (π / 4) * (m : ℝ) - (m : ℝ) / (2 * (4 * (k : ℝ) - 1)) - (k : ℝ) ≤ R m := by
  have hsp := (R_hyperbola_split m k hk).1
  have hfloor : ∑ j ∈ range k, ((m : ℝ) * leibnizPair j - 1) ≤
      ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    unfold leibnizPair
    have h1 : (m : ℝ) / (4 * (j : ℝ) + 1) - 1 ≤ ((m / (4 * j + 1) : ℕ) : ℝ) := by
      have hd : (0 : ℝ) < 4 * (j : ℝ) + 1 := by positivity
      rw [sub_le_iff_le_add, div_le_iff₀ hd]
      have := Nat.lt_div_mul_add (a := m) (b := 4 * j + 1) (by omega)
      have hcast : (m : ℝ) < ((m / (4 * j + 1) : ℕ) : ℝ) * (4 * (j : ℝ) + 1) + (4 * (j : ℝ) + 1) := by
        exact_mod_cast this
      linarith
    have h2 : ((m / (4 * j + 3) : ℕ) : ℝ) ≤ (m : ℝ) / (4 * (j : ℝ) + 3) := by
      have hd : (0 : ℝ) < 4 * (j : ℝ) + 3 := by positivity
      rw [le_div_iff₀ hd]
      exact_mod_cast Nat.div_mul_le_self m (4 * j + 3)
    linarith [show (m : ℝ) * (1 / (4 * (j : ℝ) + 1) - 1 / (4 * (j : ℝ) + 3)) =
      (m : ℝ) / (4 * (j : ℝ) + 1) - (m : ℝ) / (4 * (j : ℝ) + 3) by ring]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hfloor
  have hleib := (sum_leibnizPair_bounds hk).1
  have hmul : (m : ℝ) * (π / 4 - 1 / (2 * (4 * (k : ℝ) - 1))) ≤
      (m : ℝ) * ∑ j ∈ range k, leibnizPair j :=
    mul_le_mul_of_nonneg_left hleib (Nat.cast_nonneg m)
  linarith [show (m : ℝ) * (π / 4 - 1 / (2 * (4 * (k : ℝ) - 1))) =
    (π / 4) * (m : ℝ) - (m : ℝ) / (2 * (4 * (k : ℝ) - 1)) by ring]

/-- General hyperbola upper bound for any `m ≥ 1, k ≥ 1`. -/
lemma R_le_hyperbola (m k : ℕ) (hk : 1 ≤ k) :
    R m ≤ (π / 4) * (m : ℝ) +
      (m : ℝ) * (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) + (k : ℝ) := by
  have hsp := (R_hyperbola_split m k hk).2
  have hfloor : ∑ j ∈ range k, (((m / (4 * j + 1) : ℕ) : ℝ) - ((m / (4 * j + 3) : ℕ) : ℝ)) ≤
      ∑ j ∈ range k, ((m : ℝ) * leibnizPair j + 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    unfold leibnizPair
    have h1 : ((m / (4 * j + 1) : ℕ) : ℝ) ≤ (m : ℝ) / (4 * (j : ℝ) + 1) := by
      have hd : (0 : ℝ) < 4 * (j : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hd]
      exact_mod_cast Nat.div_mul_le_self m (4 * j + 1)
    have h2 : (m : ℝ) / (4 * (j : ℝ) + 3) - 1 ≤ ((m / (4 * j + 3) : ℕ) : ℝ) := by
      have hd : (0 : ℝ) < 4 * (j : ℝ) + 3 := by positivity
      rw [sub_le_iff_le_add, div_le_iff₀ hd]
      have := Nat.lt_div_mul_add (a := m) (b := 4 * j + 3) (by omega)
      have hcast : (m : ℝ) < ((m / (4 * j + 3) : ℕ) : ℝ) * (4 * (j : ℝ) + 3) + (4 * (j : ℝ) + 3) := by
        exact_mod_cast this
      linarith
    linarith [show (m : ℝ) * (1 / (4 * (j : ℝ) + 1) - 1 / (4 * (j : ℝ) + 3)) =
      (m : ℝ) / (4 * (j : ℝ) + 1) - (m : ℝ) / (4 * (j : ℝ) + 3) by ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hfloor
  have hleib := (sum_leibnizPair_bounds hk).2
  have hmul : (m : ℝ) * ∑ j ∈ range k, leibnizPair j ≤
      (m : ℝ) * (π / 4 - 1 / (2 * (4 * (k : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hleib (Nat.cast_nonneg m)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hcomb : (m : ℝ) * (π / 4 - 1 / (2 * (4 * (k : ℝ) + 1))) + (m : ℝ) / (4 * (k : ℝ)) =
      (π / 4) * (m : ℝ) + (m : ℝ) * (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) := by
    have h4k1 : (4 * (k : ℝ) + 1) ≠ 0 := by linarith
    field_simp [hk_pos.ne', h4k1]
    ring
  linarith

/-- Helper: choosing `k = Nat.sqrt (m / 8) + 1` gives `√(m / 8) < k ≤ √(m / 8) + 1`. -/
lemma sqrt_div_eight_bounds (m : ℕ) :
    √((m : ℝ) / 8) < ((Nat.sqrt (m / 8) + 1 : ℕ) : ℝ) ∧
      ((Nat.sqrt (m / 8) + 1 : ℕ) : ℝ) ≤ √((m : ℝ) / 8) + 1 := by
  have hk_sq : (Nat.sqrt (m / 8)) ^ 2 ≤ m / 8 := by rw [sq]; exact Nat.sqrt_le (m / 8)
  have hlt_sq : m / 8 < (Nat.sqrt (m / 8) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (m / 8)
  have hlo_sq : (m : ℝ) / 8 < ((Nat.sqrt (m / 8) + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : m < 8 * (Nat.sqrt (m / 8) + 1) ^ 2 := by
      have : m / 8 + 1 ≤ (Nat.sqrt (m / 8) + 1) ^ 2 := hlt_sq
      omega
    have h2 : (m : ℝ) < 8 * ((Nat.sqrt (m / 8) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  have hhi_sq : ((Nat.sqrt (m / 8) : ℝ)) ^ 2 ≤ (m : ℝ) / 8 := by
    have h1 : 8 * (Nat.sqrt (m / 8)) ^ 2 ≤ m := by omega
    have h2 : 8 * ((Nat.sqrt (m / 8) : ℝ)) ^ 2 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  constructor
  · rw [Real.sqrt_lt' (by positivity)]
    exact hlo_sq
  · have hle : (Nat.sqrt (m / 8) : ℝ) ≤ √((m : ℝ) / 8) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hhi_sq
    push_cast
    linarith

lemma sqrt_eight_bounds : (282 / 100 : ℝ) < √8 ∧ √8 < (283 / 100 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Uniform error bound `|R(m) - (π/4) * m| ≤ 0.85 * √m + 1` for all `m ≥ 1`. -/
lemma abs_R_sub_pi_div_four_le (m : ℕ) (hm : 1 ≤ m) :
    |R m - (π / 4) * (m : ℝ)| ≤ (85 / 100 : ℝ) * √(m : ℝ) + 1 := by
  let k := Nat.sqrt (m / 8) + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkb : √(m : ℝ) / √8 < (k : ℝ) ∧ (k : ℝ) ≤ √(m : ℝ) / √8 + 1 := by
    simpa [k, Real.sqrt_div (Nat.cast_nonneg m) 8] using sqrt_div_eight_bounds m
  have h8 := sqrt_eight_bounds
  have hsm_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hsm_sq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hinv8 : 1 / √8 < (100 / 282 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 282 / 100) h8.1
    rw [one_div] at h ⊢
    linarith
  rw [abs_le]
  constructor
  · -- Lower bound: `4k - 1 ≥ 3k > 3 * √m / √8`.
    have hlb := R_ge_hyperbola m k hk1
    have h3k : 3 * (k : ℝ) ≤ 4 * (k : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    have hterm1 : (m : ℝ) / (2 * (4 * (k : ℝ) - 1)) ≤ (m : ℝ) / (6 * (√(m : ℝ) / √8)) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
      linarith [hkb.1]
    have hterm1' : (m : ℝ) / (6 * (√(m : ℝ) / √8)) = (√8 / 6) * √(m : ℝ) := by
      have h8pos : (0 : ℝ) < √8 := by linarith [h8.1]
      field_simp [hsm_pos.ne', h8pos.ne']
      linarith [hsm_sq]
    have hcoeff : √8 / 6 + 1 / √8 ≤ (85 / 100 : ℝ) := by linarith [h8.2, hinv8]
    have hsum_le : (m : ℝ) / (2 * (4 * (k : ℝ) - 1)) + (k : ℝ) ≤ (85 / 100 : ℝ) * √(m : ℝ) + 1 := by
      have h1 : (√8 / 6 + 1 / √8) * √(m : ℝ) ≤ (85 / 100 : ℝ) * √(m : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hsm_pos.le
      have h2 : √(m : ℝ) / √8 = (1 / √8) * √(m : ℝ) := by ring
      linarith [hterm1, hterm1', hkb.2, h1, h2]
    linarith
  · -- Upper bound: `(2k + 1) / (4k(4k + 1)) ≤ 3 / (20 k) ≤ 1 / (6 k)`.
    have hub := R_le_hyperbola m k hk1
    have hfrac : (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) ≤ 1 / (6 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
    have hterm1 : (m : ℝ) * (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) ≤
        (m : ℝ) / (6 * (√(m : ℝ) / √8)) := by
      calc (m : ℝ) * (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1))
          = (m : ℝ) * ((2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1))) := by ring
        _ ≤ (m : ℝ) * (1 / (6 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg m)
        _ = (m : ℝ) / (6 * (k : ℝ)) := by ring
        _ ≤ (m : ℝ) / (6 * (√(m : ℝ) / √8)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) (by linarith [hkb.1])
    have hterm1' : (m : ℝ) / (6 * (√(m : ℝ) / √8)) = (√8 / 6) * √(m : ℝ) := by
      have h8pos : (0 : ℝ) < √8 := by linarith [h8.1]
      field_simp [hsm_pos.ne', h8pos.ne']
      linarith [hsm_sq]
    have hcoeff : √8 / 6 + 1 / √8 ≤ (85 / 100 : ℝ) := by linarith [h8.2, hinv8]
    have hsum_le : (m : ℝ) * (2 * (k : ℝ) + 1) / (4 * (k : ℝ) * (4 * (k : ℝ) + 1)) + (k : ℝ) ≤
        (85 / 100 : ℝ) * √(m : ℝ) + 1 := by
      have h1 : (√8 / 6 + 1 / √8) * √(m : ℝ) ≤ (85 / 100 : ℝ) * √(m : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hsm_pos.le
      have h2 : √(m : ℝ) / √8 = (1 / √8) * √(m : ℝ) := by ring
      linarith [hterm1, hterm1', hkb.2, h1, h2]
    linarith

/-- Sharper lower bound for `m ≥ 101`: `(π / 4) * m - R(m) ≤ 0.74 * √m + 1`. -/
lemma pi_div_four_sub_R_le_of_ge_101 (m : ℕ) (hm : 101 ≤ m) :
    (π / 4) * (m : ℝ) - R m ≤ (74 / 100 : ℝ) * √(m : ℝ) + 1 := by
  let k := Nat.sqrt (m / 8) + 1
  have hk4 : 4 ≤ k := by
    have h12 : 12 ≤ m / 8 := by omega
    have h3 : 3 ≤ Nat.sqrt (m / 8) := (Nat.le_sqrt).mpr (by omega)
    omega
  have hk1 : 1 ≤ k := by omega
  have hlb := R_ge_hyperbola m k hk1
  have hkb : √(m : ℝ) / √8 < (k : ℝ) ∧ (k : ℝ) ≤ √(m : ℝ) / √8 + 1 := by
    simpa [k, Real.sqrt_div (Nat.cast_nonneg m) 8] using sqrt_div_eight_bounds m
  have h8 := sqrt_eight_bounds
  have hsm_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hsm_sq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hinv8 : 1 / √8 < (100 / 282 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 282 / 100) h8.1
    rw [one_div] at h ⊢
    linarith
  -- Since `k ≥ 4`, `4k - 1 ≥ (15/4) k`.
  have h15k : (15 / 4 : ℝ) * (k : ℝ) ≤ 4 * (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hterm1 : (m : ℝ) / (2 * (4 * (k : ℝ) - 1)) ≤ (m : ℝ) / ((15 / 2 : ℝ) * (√(m : ℝ) / √8)) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
    linarith [hkb.1]
  have hterm1' : (m : ℝ) / ((15 / 2 : ℝ) * (√(m : ℝ) / √8)) = (2 * √8 / 15) * √(m : ℝ) := by
    have h8pos : (0 : ℝ) < √8 := by linarith [h8.1]
    field_simp [hsm_pos.ne', h8pos.ne']
    linarith [hsm_sq]
  have hcoeff : 2 * √8 / 15 + 1 / √8 ≤ (74 / 100 : ℝ) := by linarith [h8.2, hinv8]
  have h1 : (2 * √8 / 15 + 1 / √8) * √(m : ℝ) ≤ (74 / 100 : ℝ) * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff hsm_pos.le
  have h2 : √(m : ℝ) / √8 = (1 / √8) * √(m : ℝ) := by ring
  linarith [hlb, hkb.2, hterm1, hterm1', h1, h2]

/-! ## Section 3: Summation-by-parts bound on `∑ r(m) log m - (π / 4) log (n !)` -/

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / √(m : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hstep : (1 : ℝ) / √((k + 1 : ℕ) : ℝ) ≤ 2 * (√((k + 1 : ℕ) : ℝ) - √(k : ℝ)) := by
      have hk1_pos : (0 : ℝ) < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq1 : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      have hsq0 : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg k)
      have hle : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      rw [div_le_iff₀ hk1_pos]
      nlinarith
    linarith

lemma sum_inv_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]; ring
      linarith
    linarith

/-- Explicit upper bound on `∑_{m=1}^n r(m) log m - (π / 4) log (n !)` for `n ≥ 1`. -/
theorem sum_r_mul_log_sub_pi_div_four_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, r m * Real.log (m : ℝ) - (π / 4) * Real.log ((n ! : ℕ) : ℝ) ≤
      (85 / 100 * √(n : ℝ) + 1) * Real.log (n : ℝ) +
        (17 / 10 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) + 1 := by
  have hlogfac : Real.log ((n ! : ℕ) : ℝ) = ∑ m ∈ Icc 1 n, Real.log (m : ℝ) := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← ih, Nat.factorial_succ,
        Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
  rw [hlogfac, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Define `D(m) = R(m) - (π / 4) * m`. Then `D(m) - D(m - 1) = r(m) - π / 4`.
  let D : ℕ → ℝ := fun m => R m - (π / 4) * (m : ℝ)
  have hD0 : D 0 = 0 := by simp [D, R_zero]
  have hDstep : ∀ m : ℕ, 1 ≤ m → r m - π / 4 = D m - D (m - 1) := by
    intro m hm
    dsimp [D]
    unfold R
    rcases m with _ | k
    · omega
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  -- Summation by parts:
  -- `∑_{m=1}^n (r m - π/4) log m = D(n) log n - ∑_{m=1}^{n-1} D(m) (log(m+1) - log m)`.
  have hsbp : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Icc 1 N, (r m * Real.log (m : ℝ) - (π / 4) * Real.log (m : ℝ)) =
        D N * Real.log (N : ℝ) -
          ∑ m ∈ Icc 1 (N - 1), D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      have hIcc : Icc 1 (k + 1 - 1) = Icc 1 (k - 1) ∪ {k} := by
        ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
      have hdisj : Disjoint (Icc 1 (k - 1)) {k} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_Icc, mem_singleton] at hx1 hx2; omega
      rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton]
      have hst := hDstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hst
      have hterm : r (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) - (π / 4) * Real.log ((k + 1 : ℕ) : ℝ) =
          (D (k + 1) - D k) * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← hst]; ring
      rw [hterm]
      ring
  rw [hsbp n hn]
  have hDn : D n ≤ (85 / 100 : ℝ) * √(n : ℝ) + 1 :=
    (abs_le.mp (abs_R_sub_pi_div_four_le n hn)).2
  have hterm1 : D n * Real.log (n : ℝ) ≤ ((85 / 100 : ℝ) * √(n : ℝ) + 1) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hDn (Real.log_natCast_nonneg n)
  have hterm2 : - ∑ m ∈ Icc 1 (n - 1), D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
      (17 / 10 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) + 1 := by
    rw [← Finset.sum_neg_distrib]
    have hsum_le : ∑ m ∈ Icc 1 (n - 1), -(D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) ≤
        ∑ m ∈ Icc 1 (n - 1), ((85 / 100 : ℝ) * (1 / √(m : ℝ)) + 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hDm : -D m ≤ (85 / 100 : ℝ) * √(m : ℝ) + 1 := by
        dsimp only [D]
        linarith [(abs_le.mp (abs_R_sub_pi_div_four_le m hm1)).1]
      have hlog_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have := Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        linarith
      have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hm_pos)
        rw [Real.log_div (by positivity) hm_pos.ne'] at h1
        have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
          push_cast; field_simp [hm_pos.ne']; ring
        linarith
      have hmul1 : -(D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) ≤
          ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (1 / (m : ℝ)) := by
        calc -(D m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)))
            = (-D m) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by ring
          _ ≤ ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hDm hlog_nonneg
          _ ≤ ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsq : √(m : ℝ) * (1 / (m : ℝ)) = 1 / √(m : ℝ) := by
        have hsm : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
        field_simp [hm_pos.ne', hsm.ne']
        exact Real.sq_sqrt hm_pos.le
      linarith [show ((85 / 100 : ℝ) * √(m : ℝ) + 1) * (1 / (m : ℝ)) =
        (85 / 100 : ℝ) * (√(m : ℝ) * (1 / (m : ℝ))) + 1 / (m : ℝ) by ring, hsq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hsqrt_sum : ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / √(m : ℝ) ≤ 2 * √(n : ℝ) :=
      (sum_inv_sqrt_le (n - 1)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)) (by norm_num))
    have hinv_sum : ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / (m : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · exact (sum_inv_le_log_add_one (n - 1) (by omega)).trans (by
          have := Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
            (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))
          linarith)
    linarith
  linarith

end OpenProofs.Lib.Chi4DivisorSum
