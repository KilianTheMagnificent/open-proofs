import FormalConjectures.ErdosProblems.«494»

/-!
# `Erdos494.erdos_494.variants.k_eq_3_card_gt_6`

Upstream: `Erdos494.erdos_494.variants.k_eq_3_card_gt_6` (category research solved), `FormalConjectures/ErdosProblems/494.lean` line 86.
Proof idea: Following Selfridge and Straus, we determine the power sums `p_m(A) = ∑ a ∈ A, a ^ m`
by strong induction on `m`. Inclusion-exclusion on ordered triples `(a, b, c) ∈ A ^ 3` expresses
`6 * ∑ s ∈ A_3, s ^ (r + 1)` via `∑ (a + b + c) ^ (r + 1)`, `3 * ∑ (2a + b) ^ (r + 1)`, and
`2 * ∑ (3a) ^ (r + 1)`. Expanding via the binomial theorem isolates `p_{r+1}(A)` with coefficient
`3 * (n ^ 2 + 2 * 3 ^ r - (2 ^ (r + 1) + 1) * n)`, while all remaining terms depend only on lower
power sums. An elementary 3-adic valuation argument bounds any factorization of `2 * 3 ^ r` summing
to `2 ^ (r + 1) + 1` to `r ≤ 10`, where finite verification shows the only roots with `n > 6` are
`27` and `486`. Thus `p_m(A) = p_m(B)` for all `m`, and Lagrange interpolation forces `A = B`.
-/

open Filter
open Erdos494

namespace OpenProofs.Erdos494

private def powerSum3 (A : Finset ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ A, a ^ m

/- Elementary Diophantine non-vanishing lemma -/

private lemma two_pow_six_mul_mod_nine (q : ℕ) : 2 ^ (6 * q) % 9 = 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hpow : 2 ^ (6 * (q + 1)) = 64 * 2 ^ (6 * q) := by
      rw [Nat.mul_add, pow_add, mul_comm]
      rfl
    rw [hpow, Nat.mul_mod, ih]

private lemma two_pow_two_mul_add_one_mod_three (q : ℕ) : 2 ^ (2 * q + 1) % 3 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hpow : 2 ^ (2 * (q + 1) + 1) = 4 * 2 ^ (2 * q + 1) := by
      have hexp : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by omega
      rw [hexp, pow_add, mul_comm]
      rfl
    rw [hpow, Nat.mul_mod, ih]

private lemma mod_six_eq_three_of_nine_dvd {s : ℕ} (h : 9 ∣ 2 ^ s + 1) : s % 6 = 3 := by
  have hdiv : s = 6 * (s / 6) + s % 6 := (Nat.div_add_mod s 6).symm
  have hmod0 : (2 ^ s + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  have hpow : 2 ^ s % 9 = 2 ^ (s % 6) % 9 := by
    conv_lhs => rw [hdiv, pow_add, Nat.mul_mod, two_pow_six_mul_mod_nine]
    simp
  have hrem : (2 ^ (s % 6) + 1) % 9 = 0 := by
    rw [Nat.add_mod, ← hpow, ← Nat.add_mod]
    exact hmod0
  have hlt : s % 6 < 6 := Nat.mod_lt s (by decide)
  interval_cases h0 : s % 6 <;> first | rfl | (revert hrem; decide)

private lemma three_pow_dvd_of_dvd_two_pow_add_one :
    ∀ k s : ℕ, 3 ^ (k + 1) ∣ 2 ^ s + 1 → 3 ^ k ∣ s := by
  intro k
  induction k with
  | zero =>
    intro s _
    exact one_dvd s
  | succ k ih =>
    intro s hs
    have h9 : 9 ∣ 2 ^ s + 1 := by
      have hpow : 9 ∣ 3 ^ (k + 2) := by
        have : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; ring
        exact ⟨3 ^ k, this⟩
      exact dvd_trans hpow hs
    have hs6 : s % 6 = 3 := mod_six_eq_three_of_nine_dvd h9
    set q := s / 6
    set t := 2 * q + 1
    have hst : s = 3 * t := by omega
    have h2t_mod : 2 ^ t % 3 = 2 := two_pow_two_mul_add_one_mod_three q
    set w := 2 ^ t / 3
    have h2t : 2 ^ t = 3 * w + 2 := by omega
    set v := 3 * (w * (w + 1)) + 1
    have hfact : 2 ^ s + 1 = 3 * ((2 ^ t + 1) * v) := by
      have hcube : 2 ^ s = (2 ^ t) ^ 3 := by
        rw [hst, mul_comm, pow_mul]
      rw [hcube, h2t]
      dsimp [v]
      ring
    have hdvd_mul : 3 ^ (k + 1) ∣ (2 ^ t + 1) * v := by
      rw [hfact] at hs
      have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
      rw [hpow] at hs
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hs
    have hcop3 : Nat.Coprime 3 v := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro hd
      have hmod : v % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      dsimp [v] at hmod
      omega
    have hcop : Nat.Coprime (3 ^ (k + 1)) v := hcop3.pow_left (k + 1)
    have hdvd_t : 3 ^ (k + 1) ∣ 2 ^ t + 1 := hcop.dvd_of_dvd_mul_right hdvd_mul
    have iht : 3 ^ k ∣ t := ih t hdvd_t
    rw [hst, pow_succ']
    exact Nat.mul_dvd_mul_left 3 iht

private lemma two_pow_succ_lt_three_pow : ∀ b ≥ 2, 2 ^ (b + 1) < 3 ^ b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    calc 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [pow_succ']
      _ < 2 * 3 ^ b := by omega
      _ ≤ 3 * 3 ^ b := by omega
      _ = 3 ^ (b + 1) := by rw [pow_succ']

private lemma nine_mul_lt_three_pow : ∀ s ≥ 12, 9 * s * (2 ^ s + 1) < 3 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h2pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hstep : 9 * (s + 1) * (2 ^ (s + 1) + 1) ≤ 3 * (9 * s * (2 ^ s + 1)) := by
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
      rw [hpow]
      nlinarith
    calc 9 * (s + 1) * (2 ^ (s + 1) + 1)
        ≤ 3 * (9 * s * (2 ^ s + 1)) := hstep
      _ < 3 * 3 ^ s := by omega
      _ = 3 ^ (s + 1) := by rw [pow_succ']

private lemma diophantine_bound {a b : ℕ}
    (heq : 2 * 3 ^ a + 3 ^ b = 2 ^ (a + b + 1) + 1) : a < 11 ∧ b < 11 := by
  by_cases ha : a = 0
  · subst ha
    have h3 : 3 ^ b + 1 = 2 ^ (b + 1) := by
      simp only [pow_zero, mul_one, zero_add] at heq
      omega
    have hb : b < 2 := by
      by_contra hge
      have hlt := two_pow_succ_lt_three_pow b (by omega)
      omega
    omega
  · by_cases hb : b = 0
    · subst hb
      have hpow : 3 ^ a = 2 ^ a := by
        have : 2 * 3 ^ a = 2 * 2 ^ a := by
          have h2 : 2 ^ (a + 0 + 1) = 2 * 2 ^ a := by rw [add_zero, pow_succ']
          omega
        omega
      have hlt : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) ha
      omega
    · set k := min a b
      set M := max a b
      set s := a + b + 1
      have hk1 : 1 ≤ k := le_min (by omega) (by omega)
      have hdvd_a : 3 ^ k ∣ 3 ^ a := Nat.pow_dvd_pow 3 (min_le_left a b)
      have hdvd_b : 3 ^ k ∣ 3 ^ b := Nat.pow_dvd_pow 3 (min_le_right a b)
      have hdvd_s : 3 ^ k ∣ 2 ^ s + 1 := by
        rw [← heq]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_a 2) hdvd_b
      have hdvd_k1 : 3 ^ (k - 1) ∣ s := by
        have hk_eq : k - 1 + 1 = k := by omega
        rw [← hk_eq] at hdvd_s
        exact three_pow_dvd_of_dvd_two_pow_add_one (k - 1) s hdvd_s
      have hle_s : 3 ^ (k - 1) ≤ s := Nat.le_of_dvd (by omega) hdvd_k1
      have h3k1 : 3 ^ (k + 1) ≤ 9 * s := by
        have hexp : k + 1 = (k - 1) + 2 := by omega
        rw [hexp, pow_add]
        have : 3 ^ 2 = 9 := by decide
        rw [this]
        omega
      have h3M : 3 ^ M ≤ 2 ^ s + 1 := by
        rw [← heq]
        rcases le_total a b with hab | hba
        · have hMb : M = b := max_eq_right hab
          rw [hMb]
          exact Nat.le_add_left _ _
        · have hMa : M = a := max_eq_left hba
          rw [hMa]
          exact le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ _)
      have hs_eq : s = (k + 1) + M := by
        have hkm : k + M = a + b := min_add_max a b
        omega
      have h3s_le : 3 ^ s ≤ 9 * s * (2 ^ s + 1) := by
        calc 3 ^ s = 3 ^ (k + 1) * 3 ^ M := by rw [hs_eq, pow_add]
          _ ≤ (9 * s) * (2 ^ s + 1) := Nat.mul_le_mul h3k1 h3M
      have hs_lt : s < 12 := by
        by_contra hge
        have hlt := nine_mul_lt_three_pow s (by omega)
        omega
      omega

private lemma small_diophantine_check :
    ∀ a : Fin 11, ∀ b : Fin 11,
      2 * 3 ^ a.val + 3 ^ b.val = 2 ^ (a.val + b.val + 1) + 1 →
      (2 * 3 ^ a.val ≤ 6 ∨ 2 * 3 ^ a.val = 27 ∨ 2 * 3 ^ a.val = 486) ∧
      (3 ^ b.val ≤ 6 ∨ 3 ^ b.val = 27 ∨ 3 ^ b.val = 486) := by
  decide

private lemma dvd_two_mul_three_pow_cases {x r : ℕ} (hx : x ∣ 2 * 3 ^ r) :
    (¬ 2 ∣ x → ∃ b, x = 3 ^ b) ∧ (2 ∣ x → ∃ a, x = 2 * 3 ^ a) := by
  constructor
  · intro hodd
    have hcop : Nat.Coprime x 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    have hd3 : x ∣ 3 ^ r := hcop.dvd_of_dvd_mul_left hx
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd3
    exact ⟨b, hb⟩
  · intro heven
    obtain ⟨y, rfl⟩ := heven
    have hy : y ∣ 3 ^ r := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hx
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hy
    exact ⟨a, by rw [ha]⟩

private lemma coeff_ne_zero_nat (n r : ℕ) (hn : n > 6) (h27 : n ≠ 27) (h486 : n ≠ 486) :
    n ^ 2 + 2 * 3 ^ r ≠ (2 ^ (r + 1) + 1) * n := by
  intro heq
  have hpos : 0 < 2 * 3 ^ r := by positivity
  have hlt_mul : n * n < (2 ^ (r + 1) + 1) * n := by nlinarith
  have hn_le : n ≤ 2 ^ (r + 1) + 1 := le_of_lt (Nat.lt_of_mul_lt_mul_right hlt_mul)
  set q := 2 ^ (r + 1) + 1 - n
  have hsum : n + q = 2 ^ (r + 1) + 1 := by omega
  have hprod : n * q = 2 * 3 ^ r := by
    have h1 : n * (n + q) = (2 ^ (r + 1) + 1) * n := by rw [hsum, mul_comm]
    have h2 : n * (n + q) = n ^ 2 + n * q := by ring
    omega
  have hn_dvd : n ∣ 2 * 3 ^ r := ⟨q, hprod.symm⟩
  have hq_dvd : q ∣ 2 * 3 ^ r := ⟨n, by rw [← hprod, mul_comm]⟩
  have hsum_odd : ¬ 2 ∣ (n + q) := by
    rw [hsum, pow_succ']
    omega
  have hex : ∃ a b : ℕ,
      (n = 2 * 3 ^ a ∨ n = 3 ^ b) ∧
      2 * 3 ^ (a + b) = 2 * 3 ^ r ∧
      2 * 3 ^ a + 3 ^ b = 2 ^ (r + 1) + 1 := by
    by_cases hneven : 2 ∣ n
    · have hqodd : ¬ 2 ∣ q := by
        intro hqeven
        exact hsum_odd (dvd_add hneven hqeven)
      obtain ⟨a, ha⟩ := (dvd_two_mul_three_pow_cases hn_dvd).2 hneven
      obtain ⟨b, hb⟩ := (dvd_two_mul_three_pow_cases hq_dvd).1 hqodd
      refine ⟨a, b, Or.inl ha, ?_, ?_⟩
      · calc 2 * 3 ^ (a + b) = (2 * 3 ^ a) * 3 ^ b := by rw [pow_add]; ring
          _ = n * q := by rw [← ha, ← hb]
          _ = 2 * 3 ^ r := hprod
      · rw [← ha, ← hb, hsum]
    · have hqeven : 2 ∣ q := by omega
      obtain ⟨b, hb⟩ := (dvd_two_mul_three_pow_cases hn_dvd).1 hneven
      obtain ⟨a, ha⟩ := (dvd_two_mul_three_pow_cases hq_dvd).2 hqeven
      refine ⟨a, b, Or.inr hb, ?_, ?_⟩
      · calc 2 * 3 ^ (a + b) = 3 ^ b * (2 * 3 ^ a) := by rw [pow_add]; ring
          _ = n * q := by rw [← ha, ← hb]
          _ = 2 * 3 ^ r := hprod
      · rw [← ha, ← hb, add_comm, hsum]
  obtain ⟨a, b, hn_eq, hab_prod, hab_sum⟩ := hex
  have hab_r : a + b = r := by
    have hpow : 3 ^ (a + b) = 3 ^ r := by omega
    exact Nat.pow_right_injective (by decide : 1 < 3) hpow
  rw [← hab_r] at hab_sum
  obtain ⟨ha11, hb11⟩ := diophantine_bound hab_sum
  have hchk := small_diophantine_check ⟨a, ha11⟩ ⟨b, hb11⟩ hab_sum
  dsimp only at hchk
  rcases hn_eq with rfl | rfl
  · rcases hchk.1 with h1 | h1 | h1 <;> omega
  · rcases hchk.2 with h1 | h1 | h1 <;> omega

/- Inclusion-exclusion on ordered triples and powersetCard 3 -/

private lemma sum_distinct_triples_eq_six_mul_powersetCard_three (A : Finset ℂ) (f : ℂ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a ≠ b ∧ a ≠ c ∧ b ≠ c then f (a + b + c) else 0) =
      6 * ∑ s ∈ A.powersetCard 3, f (s.sum id) := by
  let D : Finset (ℂ × ℂ × ℂ) :=
    (A ×ˢ (A ×ˢ A)).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hD_sum :
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a ≠ b ∧ a ≠ c ∧ b ≠ c then f (a + b + c) else 0) =
      ∑ t ∈ D, f (t.1 + t.2.1 + t.2.2) := by
    simp only [D, Finset.sum_filter, Finset.sum_product]
  rw [hD_sum]
  have hmaps : ∀ t ∈ D, ({t.1, t.2.1, t.2.2} : Finset ℂ) ∈ A.powersetCard 3 := by
    intro t ht
    simp only [D, Finset.mem_filter, Finset.mem_product] at ht
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_eq_three.mpr ⟨t.1, t.2.1, t.2.2, ht.2.1, ht.2.2.1, ht.2.2.2, rfl⟩⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have ha : a ∈ A := hs.1 (by simp)
  have hb : b ∈ A := hs.1 (by simp)
  have hc : c ∈ A := hs.1 (by simp)
  have hfib :
      (D.filter fun t => ({t.1, t.2.1, t.2.2} : Finset ℂ) = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨u, v, w⟩
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, huv, huw, hvw⟩, heq⟩
      have hu : u ∈ ({a, b, c} : Finset ℂ) := by rw [← heq]; simp
      have hv : v ∈ ({a, b, c} : Finset ℂ) := by rw [← heq]; simp
      have hw : w ∈ ({a, b, c} : Finset ℂ) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;>
        simp_all
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩, rfl⟩
      · exact ⟨⟨⟨ha, hc, hb⟩, hac, hab, hbc.symm⟩, by ext x; simp; tauto⟩
      · exact ⟨⟨⟨hb, ha, hc⟩, hab.symm, hbc, hac⟩, by ext x; simp; tauto⟩
      · exact ⟨⟨⟨hb, hc, ha⟩, hbc, hab.symm, hac.symm⟩, by ext x; simp; tauto⟩
      · exact ⟨⟨⟨hc, ha, hb⟩, hac.symm, hbc.symm, hab⟩, by ext x; simp; tauto⟩
      · exact ⟨⟨⟨hc, hb, ha⟩, hbc.symm, hac.symm, hab.symm⟩, by ext x; simp; tauto⟩
  rw [hfib]
  have hsum3 : ({a, b, c} : Finset ℂ).sum id = a + b + c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp only [id_eq]
    ring
  rw [hsum3]
  rw [Finset.sum_insert (by simp [hab, hac, hbc]),
    Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hac, hbc]),
    Finset.sum_insert (by simp [hbc]),
    Finset.sum_insert (by simp [hab]),
    Finset.sum_singleton]
  have h1 : a + c + b = a + b + c := by ring
  have h2 : b + a + c = a + b + c := by ring
  have h3 : b + c + a = a + b + c := by ring
  have h4 : c + a + b = a + b + c := by ring
  have h5 : c + b + a = a + b + c := by ring
  rw [h1, h2, h3, h4, h5]
  ring

private lemma sum_triple_inclusion_exclusion (A : Finset ℂ) (f : ℂ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a ≠ b ∧ a ≠ c ∧ b ≠ c then f (a + b + c) else 0) +
      3 * ∑ a ∈ A, ∑ b ∈ A, f (2 * a + b) =
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, f (a + b + c)) + 2 * ∑ a ∈ A, f (3 * a) := by
  have hpt : ∀ a b c : ℂ,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then f (a + b + c) else 0) +
        (if a = b then f (a + b + c) else 0) +
        (if a = c then f (a + b + c) else 0) +
        (if b = c then f (a + b + c) else 0) =
      f (a + b + c) + 2 * (if a = b ∧ b = c then f (a + b + c) else 0) := by
    intro a b c
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
    · simp [hab, hbc]; ring
    · exact absurd (hab.symm.trans hac) hbc
    · exact absurd (hab.trans hbc) hac
    · simp [hab, hbc]
    · exact absurd (hac.trans hbc.symm) hab
    · simp [hac, hbc, Ne.symm hbc]
    · simp [hac, hbc]
    · simp [hab, hac, hbc]
  have hsum :
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a ≠ b ∧ a ≠ c ∧ b ≠ c then f (a + b + c) else 0) +
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a = b then f (a + b + c) else 0) +
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a = c then f (a + b + c) else 0) +
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if b = c then f (a + b + c) else 0) =
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, f (a + b + c)) +
      2 * (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a = b ∧ b = c then f (a + b + c) else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => hpt a b c
  have h_ab :
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a = b then f (a + b + c) else 0) =
      ∑ a ∈ A, ∑ b ∈ A, f (2 * a + b) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hinner : ∀ b ∈ A,
        (∑ c ∈ A, if a = b then f (a + b + c) else 0) =
        if a = b then ∑ c ∈ A, f (a + b + c) else 0 := by
      intro b _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq A a (fun b => ∑ c ∈ A, f (a + b + c)),
      if_pos ha]
    refine Finset.sum_congr rfl fun c _ => by ring_nf
  have h_ac :
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a = c then f (a + b + c) else 0) =
      ∑ a ∈ A, ∑ b ∈ A, f (2 * a + b) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq A a (fun c => f (a + b + c)), if_pos ha]
    ring_nf
  have h_bc :
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if b = c then f (a + b + c) else 0) =
      ∑ a ∈ A, ∑ b ∈ A, f (2 * a + b) := by
    have h1 :
        (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if b = c then f (a + b + c) else 0) =
        ∑ a ∈ A, ∑ b ∈ A, f (2 * b + a) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.sum_ite_eq A b (fun c => f (a + b + c)), if_pos hb]
      ring_nf
    rw [h1, Finset.sum_comm]
  have h_abc :
      (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, if a = b ∧ b = c then f (a + b + c) else 0) =
      ∑ a ∈ A, f (3 * a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hinner : ∀ b ∈ A,
        (∑ c ∈ A, if a = b ∧ b = c then f (a + b + c) else 0) =
        if a = b then f (a + b + b) else 0 := by
      intro b hb
      by_cases hab : a = b
      · simp only [hab, true_and, if_true]
        rw [Finset.sum_ite_eq A b (fun c => f (b + b + c)), if_pos hb]
      · simp [hab]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq A a (fun b => f (a + b + b)), if_pos ha]
    ring_nf
  rw [h_ab, h_ac, h_bc, h_abc] at hsum
  linear_combination hsum

/- Power-sum expansion and recurrence for 3-sums -/

private def lowerTriple (A : Finset ℂ) (r : ℕ) : ℂ :=
  (∑ k ∈ Finset.range r,
    ((r + 1).choose (k + 1) : ℂ) *
      (∑ i ∈ Finset.range (k + 2),
        ((k + 1).choose i : ℂ) * powerSum3 A i * powerSum3 A (k + 1 - i)) *
      powerSum3 A (r - k)) +
  (∑ k ∈ Finset.range r,
    ((r + 1).choose (k + 1) : ℂ) * powerSum3 A (k + 1) * powerSum3 A (r - k)) * (A.card : ℂ)

private def lowerDouble (A : Finset ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ Finset.range r,
    ((r + 1).choose (k + 1) : ℂ) * (2 : ℂ) ^ (k + 1) * powerSum3 A (k + 1) * powerSum3 A (r - k)

private lemma sum_double_add_pow (A : Finset ℂ) (m : ℕ) :
    ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ m =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * powerSum3 A i * powerSum3 A (m - i) := by
  calc ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ m
      = ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ Finset.range (m + 1),
          a ^ i * b ^ (m - i) * (m.choose i : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => add_pow a b m
    _ = ∑ a ∈ A, ∑ i ∈ Finset.range (m + 1), ∑ b ∈ A,
          a ^ i * b ^ (m - i) * (m.choose i : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range (m + 1), ∑ a ∈ A, ∑ b ∈ A,
          a ^ i * b ^ (m - i) * (m.choose i : ℂ) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * powerSum3 A i * powerSum3 A (m - i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold powerSum3
        have hmul : (∑ a ∈ A, a ^ i) * (∑ b ∈ A, b ^ (m - i)) =
            ∑ a ∈ A, ∑ b ∈ A, a ^ i * b ^ (m - i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum A _ _
        rw [mul_assoc, hmul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring

private lemma sum_double_two_mul_pow_succ (A : Finset ℂ) (r : ℕ) :
    ∑ a ∈ A, ∑ b ∈ A, (2 * a + b) ^ (r + 1) =
      (A.card : ℂ) * ((2 : ℂ) ^ (r + 1) + 1) * powerSum3 A (r + 1) + lowerDouble A r := by
  have hexp : ∑ a ∈ A, ∑ b ∈ A, (2 * a + b) ^ (r + 1) =
      ∑ j ∈ Finset.range (r + 2),
        ((r + 1).choose j : ℂ) * (2 : ℂ) ^ j * powerSum3 A j * powerSum3 A (r + 1 - j) := by
    calc ∑ a ∈ A, ∑ b ∈ A, (2 * a + b) ^ (r + 1)
        = ∑ a ∈ A, ∑ b ∈ A, ∑ j ∈ Finset.range (r + 2),
            (2 * a) ^ j * b ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            add_pow (2 * a) b (r + 1)
      _ = ∑ a ∈ A, ∑ j ∈ Finset.range (r + 2), ∑ b ∈ A,
            (2 * a) ^ j * b ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range (r + 2), ∑ a ∈ A, ∑ b ∈ A,
            (2 * a) ^ j * b ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (r + 2),
            ((r + 1).choose j : ℂ) * (2 : ℂ) ^ j * powerSum3 A j * powerSum3 A (r + 1 - j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold powerSum3
          have hmul : (∑ a ∈ A, a ^ j) * (∑ b ∈ A, b ^ (r + 1 - j)) =
              ∑ a ∈ A, ∑ b ∈ A, a ^ j * b ^ (r + 1 - j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => Finset.mul_sum A _ _
          have hreassoc :
              ((r + 1).choose j : ℂ) * (2 : ℂ) ^ j * (∑ a ∈ A, a ^ j) *
                (∑ b ∈ A, b ^ (r + 1 - j)) =
              (((r + 1).choose j : ℂ) * (2 : ℂ) ^ j) *
                ((∑ a ∈ A, a ^ j) * (∑ b ∈ A, b ^ (r + 1 - j))) := by
            ring
          rw [hreassoc, hmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_pow]
          ring
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : powerSum3 A 0 = (A.card : ℂ) := by simp [powerSum3]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub, Nat.cast_one, pow_zero, one_mul, h0]
  unfold lowerDouble
  ring

private lemma sum_triple_pow_succ (A : Finset ℂ) (r : ℕ) :
    ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, (a + b + c) ^ (r + 1) =
      3 * (A.card : ℂ) ^ 2 * powerSum3 A (r + 1) + lowerTriple A r := by
  have hexp : ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, (a + b + c) ^ (r + 1) =
      ∑ j ∈ Finset.range (r + 2),
        ((r + 1).choose j : ℂ) *
          (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * powerSum3 A i * powerSum3 A (j - i)) *
          powerSum3 A (r + 1 - j) := by
    calc ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, (a + b + c) ^ (r + 1)
        = ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ j ∈ Finset.range (r + 2),
            (a + b) ^ j * c ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => add_pow (a + b) c (r + 1)
      _ = ∑ a ∈ A, ∑ b ∈ A, ∑ j ∈ Finset.range (r + 2), ∑ c ∈ A,
            (a + b) ^ j * c ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a ∈ A, ∑ j ∈ Finset.range (r + 2), ∑ b ∈ A, ∑ c ∈ A,
            (a + b) ^ j * c ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range (r + 2), ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A,
            (a + b) ^ j * c ^ (r + 1 - j) * ((r + 1).choose j : ℂ) := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (r + 2),
            ((r + 1).choose j : ℂ) *
              (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * powerSum3 A i * powerSum3 A (j - i)) *
              powerSum3 A (r + 1 - j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sum_double_add_pow A j]
          unfold powerSum3
          have hmul :
              (∑ a ∈ A, ∑ b ∈ A, (a + b) ^ j) * (∑ c ∈ A, c ^ (r + 1 - j)) =
              ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, (a + b) ^ j * c ^ (r + 1 - j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => Finset.mul_sum A _ _
          rw [mul_assoc, hmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : powerSum3 A 0 = (A.card : ℂ) := by simp [powerSum3]
  have htop :
      ∑ i ∈ Finset.range (r + 2),
        ((r + 1).choose i : ℂ) * powerSum3 A i * powerSum3 A (r + 1 - i) =
      2 * (A.card : ℂ) * powerSum3 A (r + 1) +
        ∑ k ∈ Finset.range r,
          ((r + 1).choose (k + 1) : ℂ) * powerSum3 A (k + 1) * powerSum3 A (r - k) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, Nat.cast_one, one_mul, h0]
    ring
  rw [htop]
  simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.choose_zero_right, Nat.sub_self,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.cast_one, one_mul, h0]
  unfold lowerTriple
  ring

private lemma six_mul_sumMultiset_pow_succ (A : Finset ℂ) (r : ℕ) :
    6 * ((sumMultiset A 3).map (· ^ (r + 1))).sum + 3 * lowerDouble A r - lowerTriple A r =
      3 * ((A.card : ℂ) ^ 2 + 2 * (3 : ℂ) ^ r - ((2 : ℂ) ^ (r + 1) + 1) * (A.card : ℂ)) *
        powerSum3 A (r + 1) := by
  have hms :
      ((sumMultiset A 3).map (· ^ (r + 1))).sum =
      ∑ s ∈ A.powersetCard 3, (s.sum id) ^ (r + 1) := by
    unfold sumMultiset
    rw [Multiset.map_map]
    rfl
  have hie := sum_triple_inclusion_exclusion A (· ^ (r + 1))
  rw [sum_distinct_triples_eq_six_mul_powersetCard_three A (· ^ (r + 1)), ← hms] at hie
  have hsingle : ∑ a ∈ A, (3 * a) ^ (r + 1) = 3 * (3 : ℂ) ^ r * powerSum3 A (r + 1) := by
    unfold powerSum3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, pow_succ']
  rw [sum_double_two_mul_pow_succ A r, sum_triple_pow_succ A r, hsingle] at hie
  linear_combination hie

private lemma powerSum3_eq_of_sumMultiset_eq {card : ℕ}
    (hgt : card > 6) (h27 : card ≠ 27) (h486 : card ≠ 486)
    {A B : Finset ℂ} (hA : A.card = card) (hB : B.card = card)
    (hsum : sumMultiset A 3 = sumMultiset B 3) :
    ∀ m : ℕ, powerSum3 A m = powerSum3 B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp [powerSum3, hA, hB]
    | succ r =>
      have hAe := six_mul_sumMultiset_pow_succ A r
      have hBe := six_mul_sumMultiset_pow_succ B r
      have hld : lowerDouble A r = lowerDouble B r := by
        unfold lowerDouble
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih (k + 1) (by omega), ih (r - k) (by omega)]
      have hlt : lowerTriple A r = lowerTriple B r := by
        unfold lowerTriple
        rw [hA, hB]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [ih (r - k) (by omega)]
          congr 2
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih i (by omega), ih (k + 1 - i) (by omega)]
        · congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [ih (k + 1) (by omega), ih (r - k) (by omega)]
      rw [hsum, hA, hld, hlt] at hAe
      rw [hB] at hBe
      have heq :
          3 * ((card : ℂ) ^ 2 + 2 * (3 : ℂ) ^ r - ((2 : ℂ) ^ (r + 1) + 1) * (card : ℂ)) *
            powerSum3 A (r + 1) =
          3 * ((card : ℂ) ^ 2 + 2 * (3 : ℂ) ^ r - ((2 : ℂ) ^ (r + 1) + 1) * (card : ℂ)) *
            powerSum3 B (r + 1) := by
        linear_combination -hAe + hBe
      have hne :
          (3 : ℂ) * ((card : ℂ) ^ 2 + 2 * (3 : ℂ) ^ r - ((2 : ℂ) ^ (r + 1) + 1) * (card : ℂ)) ≠
            0 := by
        apply mul_ne_zero (by norm_num)
        rw [sub_ne_zero]
        intro hcast
        apply coeff_ne_zero_nat card r hgt h27 h486
        have hcast' :
            ((card ^ 2 + 2 * 3 ^ r : ℕ) : ℂ) = (((2 ^ (r + 1) + 1) * card : ℕ) : ℂ) := by
          push_cast
          exact hcast
        exact Nat.cast_inj.mp hcast'
      exact mul_left_cancel₀ hne heq

private lemma eq_of_powerSum3_eq {A B : Finset ℂ}
    (h : ∀ m : ℕ, powerSum3 A m = powerSum3 B m) : A = B := by
  have hpoly : ∀ (S : Finset ℂ) (f : Polynomial ℂ),
      ∑ x ∈ S, f.eval x = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * powerSum3 S i := by
    intro S f
    calc ∑ x ∈ S, f.eval x
        = ∑ x ∈ S, ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
          refine Finset.sum_congr rfl fun x _ => Polynomial.eval_eq_sum_range x
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), ∑ x ∈ S, f.coeff i * x ^ i := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * powerSum3 S i := by
          refine Finset.sum_congr rfl fun i _ => by rw [powerSum3, Finset.mul_sum]
  have heval : ∀ f : Polynomial ℂ, ∑ a ∈ A, f.eval a = ∑ b ∈ B, f.eval b := by
    intro f
    rw [hpoly A f, hpoly B f]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  ext x₀
  let f : Polynomial ℂ := ∏ y ∈ (A ∪ B).erase x₀, (Polynomial.X - Polynomial.C y)
  have hf_zero : ∀ y ∈ (A ∪ B).erase x₀, f.eval y = 0 := by
    intro y hy
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero hy (sub_self y)
  have hf_ne : f.eval x₀ ≠ 0 := by
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have hsum_ite : ∀ S : Finset ℂ, S ⊆ A ∪ B →
      ∑ x ∈ S, f.eval x = if x₀ ∈ S then f.eval x₀ else 0 := by
    intro S hS
    by_cases hx : x₀ ∈ S
    · rw [if_pos hx]
      refine Finset.sum_eq_single x₀ ?_ (fun h => (h hx).elim)
      intro y hy hyne
      exact hf_zero y (Finset.mem_erase.mpr ⟨hyne, hS hy⟩)
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyne : y ≠ x₀ := fun heq => hx (heq ▸ hy)
      exact hf_zero y (Finset.mem_erase.mpr ⟨hyne, hS hy⟩)
  have hEq := heval f
  rw [hsum_ite A Finset.subset_union_left, hsum_ite B Finset.subset_union_right] at hEq
  by_cases hA : x₀ ∈ A <;> by_cases hB : x₀ ∈ B <;> simp [hA, hB, hf_ne, hf_ne.symm] at hEq ⊢

theorem erdos_494.variants.k_eq_3_card_gt_6 :
    ∀ card > 6, card ≠ 27 → card ≠ 486 → Erdos494Unique 3 card := by
  intro card hgt h27 h486 A B hA hB hsum
  exact eq_of_powerSum3_eq (powerSum3_eq_of_sumMultiset_eq hgt h27 h486 hA hB hsum)

end OpenProofs.Erdos494
