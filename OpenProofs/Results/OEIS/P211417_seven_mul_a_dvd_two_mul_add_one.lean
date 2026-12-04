import FormalConjectures.OEIS.«211417»

/-!
# `OeisA211417.seven_mul_a_dvd_two_mul_add_one`

Upstream: `OeisA211417.seven_mul_a_dvd_two_mul_add_one` (category research solved), `FormalConjectures/OEIS/211417.lean` line 94.
Proof idea: For `n = 0`, `1 ∣ 7`. For `n ≥ 1`, we prove `(2 * n + 1) * den ∣ 7 * num` where
`num = (30 * n)! * n!` and `den = (15 * n)! * (10 * n)! * (6 * n)!`, by comparing `p`-adic
valuations for every prime `p` via Legendre's formula. Each Landau step
`Δ(n, q) = (30*n)/q + n/q - (15*n)/q - (10*n)/q - (6*n)/q` is always nonnegative, and is at least
`1` whenever `q ∣ 2 * n + 1` except possibly at `q ∈ {3, 5, 7}`. At `p = 3` and `p = 5` (at most
one missing exponent `k = 1`), the top power `p ^ (Nat.log p (30 * n))` lies strictly above
`v_p(2 * n + 1)` and contributes `Δ ≥ 1`. At `p = 7` (at most one missing exponent `k = 1`), the
extra factor `7` on the right supplies `+1` directly. Hence `v_p((2 * n + 1) * den) ≤ v_p(7 * num)`
for every prime `p`.
-/

open Nat Int Finset
open OeisA211417

namespace OpenProofs.OeisA211417

private lemma o211417_2_step_nonneg (n q : ℕ) (hq : 0 < q) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q ≤ (30 * n) / q + n / q := by
  set u := n / q
  set r := n % q
  have hnr : n = q * u + r := (Nat.div_add_mod n q).symm
  have hr : r < q := Nat.mod_lt n hq
  have hdiv : ∀ c : ℕ, (c * n) / q = c * u + (c * r) / q := fun c => by
    rw [hnr, mul_add, show c * (q * u) = q * (c * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  set t := (30 * r) / q
  have ht_lt : t < 30 := Nat.div_lt_of_lt_mul (by omega)
  have ht_hi : 30 * r < (t + 1) * q := by
    have h1 := Nat.div_add_mod (30 * r) q
    have h2 := Nat.mod_lt (30 * r) hq
    change q * t + (30 * r) % q = 30 * r at h1
    nlinarith
  have h15 : (15 * r) / q ≤ t / 2 := by
    have h2 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have : 15 * r < (t / 2 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h10 : (10 * r) / q ≤ t / 3 := by
    have h3 : t + 1 ≤ 3 * (t / 3 + 1) := by omega
    have : 10 * r < (t / 3 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h6 : (6 * r) / q ≤ t / 5 := by
    have h5 : t + 1 ≤ 5 * (t / 5 + 1) := by omega
    have : 6 * r < (t / 5 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  omega

private lemma o211417_2_step_pos (n q : ℕ) (hq : 2 ≤ q) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq7 : q ≠ 7)
    (hdvd : q ∣ (2 * n + 1)) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q + 1 ≤ (30 * n) / q + n / q := by
  have hq0 : 0 < q := by omega
  set u := n / q
  set r := n % q
  have hnr : n = q * u + r := (Nat.div_add_mod n q).symm
  have hr : r < q := Nat.mod_lt n hq0
  have hdiv : ∀ c : ℕ, (c * n) / q = c * u + (c * r) / q := fun c => by
    rw [hnr, mul_add, show c * (q * u) = q * (c * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq0, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  have h2r_dvd : q ∣ (2 * r + 1) := by
    obtain ⟨w, hw⟩ := hdvd
    have h2u : 2 * u ≤ w := by nlinarith
    have hmul : q * (w - 2 * u) + q * (2 * u) = q * w := by
      rw [← mul_add, Nat.sub_add_cancel h2u]
    exact ⟨w - 2 * u, by linarith⟩
  obtain ⟨c, hc⟩ := h2r_dvd
  have hc1 : c = 1 := by nlinarith
  subst hc1
  by_cases hq16 : 16 ≤ q
  · have h30 : 14 ≤ (30 * r) / q := Nat.le_div_iff_mul_le hq0 |>.mpr (by nlinarith)
    have h15 : (15 * r) / q ≤ 7 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
    have h10 : (10 * r) / q ≤ 4 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
    have h6 : (6 * r) / q ≤ 2 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
    omega
  · interval_cases q <;> omega

private lemma o211417_2_step_top (n q : ℕ) (hq : 0 < q) (hlo : q ≤ 30 * n) (hhi : 30 * n < 5 * q) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q + 1 ≤ (30 * n) / q + n / q := by
  set t := (30 * n) / q
  have ht1 : 1 ≤ t := Nat.le_div_iff_mul_le hq |>.mpr (by omega)
  have ht5 : t < 5 := Nat.div_lt_of_lt_mul (by omega)
  have ht_hi : 30 * n < (t + 1) * q := by
    have h1 := Nat.div_add_mod (30 * n) q
    have h2 := Nat.mod_lt (30 * n) hq
    change q * t + (30 * n) % q = 30 * n at h1
    nlinarith
  have h15 : (15 * n) / q ≤ t / 2 := by
    have h2 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have : 15 * n < (t / 2 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h10 : (10 * n) / q ≤ t / 3 := by
    have h3 : t + 1 ≤ 3 * (t / 3 + 1) := by omega
    have : 10 * n < (t / 3 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h6 : (6 * n) / q ≤ 0 := by
    have : 6 * n < 1 * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  change (15 * n) / q + (10 * n) / q + (6 * n) / q + 1 ≤ t + n / q
  have htsum : t / 2 + t / 3 + 1 ≤ t := by interval_cases t <;> omega
  calc 15 * n / q + 10 * n / q + 6 * n / q + 1
      ≤ t / 2 + t / 3 + 0 + 1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h15 h10) h6) 1
    _ = t / 2 + t / 3 + 1 := by simp
    _ ≤ t := htsum
    _ ≤ t + n / q := Nat.le_add_right _ _

private lemma o211417_2_dvd_nat (n : ℕ) (hn : 1 ≤ n) : (2 * n + 1) ∣ 7 * a n := by
  let num := (30 * n).factorial * n.factorial
  let den := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial
  have hden_pos : 0 < den := by positivity
  have hnum_ne : num ≠ 0 := by positivity
  have hd_ne : 2 * n + 1 ≠ 0 := by omega
  have hden_dvd_num : den ∣ num := by
    rw [← Nat.factorization_le_iff_dvd hden_pos.ne' hnum_ne]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      set B : ℕ := 30 * n + 1
      have hB : 30 * n < p ^ B := lt_of_lt_of_le
        (lt_trans (Nat.lt_succ_self (30 * n)) Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left hp.two_le B)
      have hfac : ∀ m : ℕ, m ≤ 30 * n →
          m.factorial.factorization p = ∑ k ∈ Finset.Ico 1 B, m / p ^ k := fun m hm => by
        rw [Nat.factorization_def _ hp]
        refine padicValNat_factorial ?_
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [B]
        · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm0.ne').mpr (lt_of_le_of_lt hm hB)
      rw [hfac (30 * n) le_rfl, hfac n (by omega), hfac (15 * n) (by omega),
        hfac (10 * n) (by omega), hfac (6 * n) (by omega)]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => o211417_2_step_nonneg n (p ^ k) (pow_pos hp.pos k)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hprod_dvd : (2 * n + 1) * den ∣ 7 * num := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd_ne hden_pos.ne')
      (mul_ne_zero (by norm_num) hnum_ne)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul hd_ne hden_pos.ne',
        Nat.factorization_mul (by norm_num) hnum_ne,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      set B : ℕ := 30 * n + 1
      have hB : 30 * n < p ^ B := lt_of_lt_of_le
        (lt_trans (Nat.lt_succ_self (30 * n)) Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left hp.two_le B)
      have hfac : ∀ m : ℕ, m ≤ 30 * n →
          m.factorial.factorization p = ∑ k ∈ Finset.Ico 1 B, m / p ^ k := fun m hm => by
        rw [Nat.factorization_def _ hp]
        refine padicValNat_factorial ?_
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [B]
        · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm0.ne').mpr (lt_of_le_of_lt hm hB)
      rw [hfac (30 * n) le_rfl, hfac n (by omega), hfac (15 * n) (by omega),
        hfac (10 * n) (by omega), hfac (6 * n) (by omega)]
      set e := (2 * n + 1).factorization p
      have hpe_le : p ^ e ≤ 2 * n + 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ p)
      have hsum_add : (∑ k ∈ Finset.Ico 1 B, (15 * n) / p ^ k) +
          (∑ k ∈ Finset.Ico 1 B, (10 * n) / p ^ k) +
          (∑ k ∈ Finset.Ico 1 B, (6 * n) / p ^ k) =
          ∑ k ∈ Finset.Ico 1 B, ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k) := by
        simp only [← Finset.sum_add_distrib]
      have hsum_rhs : (∑ k ∈ Finset.Ico 1 B, (30 * n) / p ^ k) +
          (∑ k ∈ Finset.Ico 1 B, n / p ^ k) =
          ∑ k ∈ Finset.Ico 1 B, ((30 * n) / p ^ k + n / p ^ k) := by
        rw [Finset.sum_add_distrib]
      rw [hsum_add, hsum_rhs]
      suffices hgood : ∃ G ⊆ Finset.Ico 1 B, e ≤ G.card + (7 : ℕ).factorization p ∧
          ∀ k ∈ G, (15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k + 1 ≤
            (30 * n) / p ^ k + n / p ^ k by
        obtain ⟨G, hGsub, hGcard, hGstep⟩ := hgood
        have hcard_eq : G.card = ∑ k ∈ Finset.Ico 1 B, if k ∈ G then 1 else 0 := by
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero,
            add_zero, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hGsub]
        have hstep_sum : G.card + ∑ k ∈ Finset.Ico 1 B,
            ((15 * n) / p ^ k + (10 * n) / p ^ k + (6 * n) / p ^ k) ≤
            ∑ k ∈ Finset.Ico 1 B, ((30 * n) / p ^ k + n / p ^ k) := by
          rw [hcard_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k hk => ?_
          have hqpos : 0 < p ^ k := pow_pos hp.pos k
          split_ifs with hkG
          · have := hGstep k hkG; omega
          · have := o211417_2_step_nonneg n (p ^ k) hqpos; omega
        omega
      by_cases hp3 : p = 3
      · subst hp3
        set m := Nat.log 3 (30 * n)
        have hm_le : 3 ^ m ≤ 30 * n := Nat.pow_log_le_self 3 (by omega)
        have hm_lt : 30 * n < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (30 * n)
        have hm3 : 3 ≤ m := by
          by_contra hlt
          have : 3 ^ (m + 1) ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hmB : m < B := by
          by_contra hge
          have : 3 ^ B ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have he_lt : e < m := by
          by_contra hge
          have h1 : 3 ^ m ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at hm_lt
          omega
        let G0 : Finset ℕ := (Finset.Ico 1 (e + 1)).filter (fun k => k ≠ 1)
        let G : Finset ℕ := G0 ∪ {m}
        refine ⟨G, ?_, ?_, ?_⟩
        · intro k hk
          simp only [G, G0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
            Finset.mem_singleton] at hk ⊢
          rcases hk with ⟨⟨h1, h2⟩, _⟩ | rfl <;> omega
        · have hdisj : Disjoint G0 {m} := by
            rw [Finset.disjoint_left]
            intro k h1 h2
            simp only [G0, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at h1 h2
            omega
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
          have hG0 : e ≤ G0.card + 1 := by
            have hsub : Finset.Ico 1 (e + 1) ⊆ G0 ∪ {1} := by
              intro k hk
              simp only [G0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
                Finset.mem_singleton] at hk ⊢
              by_cases h1 : k = 1
              · exact Or.inr h1
              · exact Or.inl ⟨hk, h1⟩
            have hle := Finset.card_le_card hsub
            have hu := Finset.card_union_le G0 {1}
            rw [Nat.card_Ico] at hle
            rw [Finset.card_singleton] at hu
            omega
          omega
        · intro k hk
          simp only [G, G0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
            Finset.mem_singleton] at hk
          rcases hk with ⟨⟨hk1, hke⟩, hk_ne1⟩ | rfl
          · have hq9 : 9 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 3) (by omega : 2 ≤ k)
            have hd : 3 ^ k ∣ (2 * n + 1) :=
              dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (Nat.ordProj_dvd _ 3)
            exact o211417_2_step_pos n (3 ^ k) (by omega) (by omega) (by omega) (by omega) hd
          · have hhi : 30 * n < 5 * 3 ^ m := by
              rw [_root_.pow_succ'] at hm_lt; omega
            exact o211417_2_step_top n (3 ^ m) (by positivity) hm_le hhi
      · by_cases hp5 : p = 5
        · subst hp5
          set m := Nat.log 5 (30 * n)
          have hm_le : 5 ^ m ≤ 30 * n := Nat.pow_log_le_self 5 (by omega)
          have hm_lt : 30 * n < 5 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (30 * n)
          have hm2 : 2 ≤ m := by
            by_contra hlt
            have : 5 ^ (m + 1) ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hmB : m < B := by
            by_contra hge
            have : 5 ^ B ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have he_lt : e < m := by
            by_contra hge
            have h1 : 5 ^ m ≤ 5 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ] at hm_lt
            omega
          let G0 : Finset ℕ := (Finset.Ico 1 (e + 1)).filter (fun k => k ≠ 1)
          let G : Finset ℕ := G0 ∪ {m}
          refine ⟨G, ?_, ?_, ?_⟩
          · intro k hk
            simp only [G, G0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
              Finset.mem_singleton] at hk ⊢
            rcases hk with ⟨⟨h1, h2⟩, _⟩ | rfl <;> omega
          · have hdisj : Disjoint G0 {m} := by
              rw [Finset.disjoint_left]
              intro k h1 h2
              simp only [G0, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at h1 h2
              omega
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
            have hG0 : e ≤ G0.card + 1 := by
              have hsub : Finset.Ico 1 (e + 1) ⊆ G0 ∪ {1} := by
                intro k hk
                simp only [G0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
                  Finset.mem_singleton] at hk ⊢
                by_cases h1 : k = 1
                · exact Or.inr h1
                · exact Or.inl ⟨hk, h1⟩
              have hle := Finset.card_le_card hsub
              have hu := Finset.card_union_le G0 {1}
              rw [Nat.card_Ico] at hle
              rw [Finset.card_singleton] at hu
              omega
            omega
          · intro k hk
            simp only [G, G0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
              Finset.mem_singleton] at hk
            rcases hk with ⟨⟨hk1, hke⟩, hk_ne1⟩ | rfl
            · have hq25 : 25 ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 5) (by omega : 2 ≤ k)
              have hd : 5 ^ k ∣ (2 * n + 1) :=
                dvd_trans (Nat.pow_dvd_pow 5 (by omega)) (Nat.ordProj_dvd _ 5)
              exact o211417_2_step_pos n (5 ^ k) (by omega) (by omega) (by omega) (by omega) hd
            · have hhi : 30 * n < 5 * 5 ^ m := by
                rw [_root_.pow_succ'] at hm_lt; exact hm_lt
              exact o211417_2_step_top n (5 ^ m) (by positivity) hm_le hhi
        · by_cases hp7 : p = 7
          · subst hp7
            have he_lt : e < B := by
              by_contra hge
              have : 7 ^ B ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            let G : Finset ℕ := (Finset.Ico 1 (e + 1)).filter (fun k => k ≠ 1)
            refine ⟨G, ?_, ?_, ?_⟩
            · intro k hk
              simp only [G, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega
            · have h7fac : (7 : ℕ).factorization 7 = 1 :=
                Nat.Prime.factorization_self (by norm_num)
              rw [h7fac]
              have hsub : Finset.Ico 1 (e + 1) ⊆ G ∪ {1} := by
                intro k hk
                simp only [G, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
                  Finset.mem_singleton] at hk ⊢
                by_cases h1 : k = 1
                · exact Or.inr h1
                · exact Or.inl ⟨hk, h1⟩
              have hle := Finset.card_le_card hsub
              have hu := Finset.card_union_le G {1}
              rw [Nat.card_Ico] at hle
              rw [Finset.card_singleton] at hu
              omega
            · intro k hk
              simp only [G, Finset.mem_filter, Finset.mem_Ico] at hk
              have hq49 : 49 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 7) (by omega : 2 ≤ k)
              have hd : 7 ^ k ∣ (2 * n + 1) :=
                dvd_trans (Nat.pow_dvd_pow 7 (by omega)) (Nat.ordProj_dvd _ 7)
              exact o211417_2_step_pos n (7 ^ k) (by omega) (by omega) (by omega) (by omega) hd
          · have he_lt : e < B := by
              by_contra hge
              have : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
              omega
            refine ⟨Finset.Ico 1 (e + 1), ?_, ?_, ?_⟩
            · intro k hk
              simp only [Finset.mem_Ico] at hk ⊢; omega
            · rw [Nat.card_Ico]; omega
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              have hq2 : 2 ≤ p ^ k :=
                le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
              have hq_ne3 : p ^ k ≠ 3 := by
                intro heq
                have h3 : p ∣ 3 := heq ▸ dvd_pow_self p (by omega)
                exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
              have hq_ne5 : p ^ k ≠ 5 := by
                intro heq
                have h5 : p ∣ 5 := heq ▸ dvd_pow_self p (by omega)
                exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
              have hq_ne7 : p ^ k ≠ 7 := by
                intro heq
                have h7 : p ∣ 7 := heq ▸ dvd_pow_self p (by omega)
                exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)
              have hd : p ^ k ∣ (2 * n + 1) :=
                dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.ordProj_dvd _ p)
              exact o211417_2_step_pos n (p ^ k) hq2 hq_ne3 hq_ne5 hq_ne7 hd
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨q, hq⟩ := hden_dvd_num
  obtain ⟨c, hc⟩ := hprod_dvd
  change (2 * n + 1) ∣ 7 * (num / den)
  refine ⟨c, ?_⟩
  rw [hq, Nat.mul_div_cancel_left _ hden_pos]
  have h1 : den * (7 * q) = den * ((2 * n + 1) * c) := by linarith
  exact mul_left_cancel₀ hden_pos.ne' h1

theorem seven_mul_a_dvd_two_mul_add_one (n : ℕ) :
    (2 * (n : ℤ) + 1) ∣ 7 * (a n : ℤ) := by
  cases n with
  | zero =>
    rw [a_0]
    exact ⟨7, by norm_num⟩
  | succ m =>
    have hnat := o211417_2_dvd_nat (m + 1) (by omega)
    exact_mod_cast hnat

end OpenProofs.OeisA211417
