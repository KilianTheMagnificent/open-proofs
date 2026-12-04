import FormalConjectures.OEIS.«211417»

/-!
# `OeisA211417.general_divisibility`

Upstream: `OeisA211417.general_divisibility` (category research solved), `FormalConjectures/OEIS/211417.lean` line 151.
Proof idea: Take the explicit positive witness `D = (r!)^r`. When `30 * n ≤ r`, every index
`i ∈ coprimeIndices r` satisfies `1 ≤ i ≤ r` and `i ≠ 30 * n` (since `gcd i 30 = 1`), so
`1 ≤ |30 * n - i| ≤ r` divides `r!`, and since `(coprimeIndices r).card ≤ r`,
`divisorProduct n r` divides `(r!)^r` directly. When `r < 30 * n`, all factors `30 * n - i` are
positive, and we prove `P * den ∣ D * num` (alongside `den ∣ num`) by comparing `p`-adic
valuations for every prime `p` via Legendre's formula `padicValNat_factorial` at each prime-power
layer `q = p ^ k`. For low layers `q ≤ r`, at most `r` factors are divisible by `q` and `r / q ≥ 1`,
so `D = (r!)^r` absorbs them while the Landau step function `Δ(n, q)` is nonnegative. For high
layers `q > r`, at most one `i ∈ coprimeIndices r` has `q ∣ (30 * n - i)`, and when one does,
writing `n = q * u + s` gives `30 * s = q * t + i` with `gcd(t, 30) = 1`, forcing `Δ(n, q) ≥ 1`.
-/

open Nat Int Finset
open OeisA211417

namespace OpenProofs.OeisA211417

private lemma o211417g_step_nonneg (n q : ℕ) (hq : 0 < q) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q ≤ (30 * n) / q + n / q := by
  set u := n / q
  set s := n % q
  have hns : n = q * u + s := (Nat.div_add_mod n q).symm
  have hs : s < q := Nat.mod_lt n hq
  have hdiv : ∀ c : ℕ, (c * n) / q = c * u + (c * s) / q := fun c => by
    rw [hns, mul_add, show c * (q * u) = q * (c * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  set t := (30 * s) / q
  have ht_lt : t < 30 := Nat.div_lt_of_lt_mul (by omega)
  have ht_hi : 30 * s < (t + 1) * q := by
    have hdm : q * t + (30 * s) % q = 30 * s := Nat.div_add_mod (30 * s) q
    have hml : (30 * s) % q < q := Nat.mod_lt (30 * s) hq
    nlinarith
  have h15 : (15 * s) / q ≤ t / 2 := by
    have h2 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have : 15 * s < (t / 2 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h10 : (10 * s) / q ≤ t / 3 := by
    have h3 : t + 1 ≤ 3 * (t / 3 + 1) := by omega
    have : 10 * s < (t / 3 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h6 : (6 * s) / q ≤ t / 5 := by
    have h5 : t + 1 ≤ 5 * (t / 5 + 1) := by omega
    have : 6 * s < (t / 5 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  omega

private lemma o211417g_step_pos (n q i : ℕ) (hi1 : 1 ≤ i) (hiq : i < q)
    (hgcd : Nat.gcd i 30 = 1) (h30n : i < 30 * n) (hdvd : q ∣ (30 * n - i)) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q + 1 ≤ (30 * n) / q + n / q := by
  have hq0 : 0 < q := by omega
  set u := n / q
  set s := n % q
  have hns : n = q * u + s := (Nat.div_add_mod n q).symm
  have hs : s < q := Nat.mod_lt n hq0
  have hdiv : ∀ c : ℕ, (c * n) / q = c * u + (c * s) / q := fun c => by
    rw [hns, mul_add, show c * (q * u) = q * (c * u) by ring, add_comm,
      Nat.add_mul_div_left _ _ hq0, add_comm]
  rw [hdiv 15, hdiv 10, hdiv 6, hdiv 30]
  obtain ⟨w, hw⟩ := hdvd
  have h30n_eq : 30 * n = q * w + i := by omega
  have h30s_mod : (30 * s) % q = i := by
    have h1 : 30 * n = q * (30 * u) + 30 * s := by nlinarith
    have h2 : (30 * n) % q = i := by
      rw [h30n_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hiq]
    rw [h1, add_comm, Nat.add_mul_mod_self_left] at h2
    exact h2
  set t := (30 * s) / q
  have h30s_eq : 30 * s = q * t + i := by
    have hdm : q * t + (30 * s) % q = 30 * s := Nat.div_add_mod (30 * s) q
    omega
  have ht_lt : t < 30 := Nat.div_lt_of_lt_mul (by omega)
  have ht2 : t % 2 ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) q
    have hi2 : 2 ∣ i := Nat.dvd_of_mod_eq_zero (by omega)
    have h21 : 2 ∣ 1 := hgcd ▸ Nat.dvd_gcd hi2 (by decide)
    norm_num at h21
  have ht3 : t % 3 ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) q
    have hi3 : 3 ∣ i := Nat.dvd_of_mod_eq_zero (by omega)
    have h31 : 3 ∣ 1 := hgcd ▸ Nat.dvd_gcd hi3 (by decide)
    norm_num at h31
  have ht5 : t % 5 ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) q
    have hi5 : 5 ∣ i := Nat.dvd_of_mod_eq_zero (by omega)
    have h51 : 5 ∣ 1 := hgcd ▸ Nat.dvd_gcd hi5 (by decide)
    norm_num at h51
  have ht_hi : 30 * s < (t + 1) * q := by nlinarith
  have h15 : (15 * s) / q ≤ t / 2 := by
    have h2 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have : 15 * s < (t / 2 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h10 : (10 * s) / q ≤ t / 3 := by
    have h3 : t + 1 ≤ 3 * (t / 3 + 1) := by omega
    have : 10 * s < (t / 3 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  have h6 : (6 * s) / q ≤ t / 5 := by
    have h5 : t + 1 ≤ 5 * (t / 5 + 1) := by omega
    have : 6 * s < (t / 5 + 1) * q := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
  omega

private lemma o211417g_mem_coprimeIndices {r i : ℕ} (hi : i ∈ coprimeIndices r) :
    1 ≤ i ∧ i ≤ r ∧ Nat.gcd i 30 = 1 := by
  simp only [coprimeIndices, Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨hi.2.1, by omega, hi.2.2⟩

private lemma o211417g_coprimeIndices_card_le (r : ℕ) : (coprimeIndices r).card ≤ r := by
  have hsub : coprimeIndices r ⊆ Finset.Ico 1 (r + 1) := by
    intro i hi
    obtain ⟨hi1, hir, _⟩ := o211417g_mem_coprimeIndices hi
    exact Finset.mem_Ico.mpr ⟨hi1, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

private lemma o211417g_den_dvd_num (n : ℕ) :
    (15 * n).factorial * (10 * n).factorial * (6 * n).factorial ∣
      (30 * n).factorial * n.factorial := by
  let num := (30 * n).factorial * n.factorial
  let den := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial
  change den ∣ num
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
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
    exact Finset.sum_le_sum fun k _ => o211417g_step_nonneg n (p ^ k) (pow_pos hp.pos k)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma o211417g_factorization_prod (s : Finset ℕ) (f : ℕ → ℕ) (p : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hfx : f x ≠ 0 := hf x (Finset.mem_insert_self x t)
    have hft : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ t, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hft
    rw [Nat.factorization_mul hfx hprod, Finsupp.coe_add, Pi.add_apply, ih hft]

private lemma o211417g_high_layer_card_le_one (n r q : ℕ) (hrn : r < 30 * n) (hrq : r < q) :
    ((coprimeIndices r).filter (fun i => q ∣ (30 * n - i))).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter] at hi hj
  obtain ⟨hi1, hir, _⟩ := o211417g_mem_coprimeIndices hi.1
  obtain ⟨hj1, hjr, _⟩ := o211417g_mem_coprimeIndices hj.1
  obtain ⟨a, ha⟩ := hi.2
  obtain ⟨b, hb⟩ := hj.2
  rcases le_total i j with hij | hji
  · have hsub : q ∣ (j - i) := ⟨a - b, by rw [Nat.mul_sub, ← ha, ← hb]; omega⟩
    have h0 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega
  · have hsub : q ∣ (i - j) := ⟨b - a, by rw [Nat.mul_sub, ← ha, ← hb]; omega⟩
    have h0 : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega

private lemma o211417g_dvd_nat (r n : ℕ) (hrn : r < 30 * n) :
    (∏ i ∈ coprimeIndices r, (30 * n - i)) ∣ (r.factorial ^ r) * a n := by
  let P := ∏ i ∈ coprimeIndices r, (30 * n - i)
  let D := r.factorial ^ r
  let num := (30 * n).factorial * n.factorial
  let den := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial
  have hden_pos : 0 < den := by positivity
  have hnum_ne : num ≠ 0 := by positivity
  have hD_ne : D ≠ 0 := by positivity
  have hfac_ne : ∀ i ∈ coprimeIndices r, 30 * n - i ≠ 0 := fun i hi => by
    obtain ⟨_, hir, _⟩ := o211417g_mem_coprimeIndices hi
    omega
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hprod_dvd : P * den ∣ D * num := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hP_ne hden_pos.ne')
      (mul_ne_zero hD_ne hnum_ne)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul hP_ne hden_pos.ne',
        Nat.factorization_mul hD_ne hnum_ne,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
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
      rw [hfac r (by omega), hfac (30 * n) le_rfl, hfac n (by omega),
        hfac (15 * n) (by omega), hfac (10 * n) (by omega), hfac (6 * n) (by omega)]
      have hP_val : P.factorization p =
          ∑ k ∈ Finset.Ico 1 B,
            ((coprimeIndices r).filter (fun i => p ^ k ∣ (30 * n - i))).card := by
        rw [o211417g_factorization_prod (coprimeIndices r) (fun i => 30 * n - i) p hfac_ne]
        have hterm : ∀ i ∈ coprimeIndices r,
            (30 * n - i).factorization p =
              ∑ k ∈ Finset.Ico 1 B, if p ^ k ∣ (30 * n - i) then 1 else 0 := by
          intro i hi
          have hm_ne : 30 * n - i ≠ 0 := hfac_ne i hi
          set e := (30 * n - i).factorization p
          have he_lt : e < B := by
            have hpe : p ^ e ≤ 30 * n - i :=
              Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) (Nat.ordProj_dvd _ p)
            by_contra hge
            have h1 : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hge)
            omega
          have hcard_e : e = ∑ k ∈ Finset.Ico 1 B, if k ≤ e then 1 else 0 := by
            rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_const_zero, add_zero]
            have hfilt : (Finset.Ico 1 B).filter (fun k => k ≤ e) = Finset.Ico 1 (e + 1) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_Ico]
              omega
            rw [hfilt, Nat.card_Ico]
            omega
          rw [hcard_e]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hiff : k ≤ e ↔ p ^ k ∣ (30 * n - i) :=
            (hp.pow_dvd_iff_le_factorization hm_ne).symm
          simp [hiff]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_const_zero, add_zero]
      rw [hP_val, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hqpos : 0 < p ^ k := pow_pos hp.pos k
      set S := (coprimeIndices r).filter (fun i => p ^ k ∣ (30 * n - i))
      by_cases hqr : p ^ k ≤ r
      · have hS_le : S.card ≤ r :=
          le_trans (Finset.card_le_card (Finset.filter_subset _ _))
            (o211417g_coprimeIndices_card_le r)
        have hdiv_pos : 1 ≤ r / p ^ k := Nat.div_pos hqr hqpos
        have hmul : r ≤ r * (r / p ^ k) := Nat.le_mul_of_pos_right r hdiv_pos
        have hstep := o211417g_step_nonneg n (p ^ k) hqpos
        omega
      · have hrq : r < p ^ k := Nat.lt_of_not_ge hqr
        have hS_le1 : S.card ≤ 1 := o211417g_high_layer_card_le_one n r (p ^ k) hrn hrq
        rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
        · have hstep := o211417g_step_nonneg n (p ^ k) hqpos
          omega
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp hSpos
          have hi' := Finset.mem_filter.mp hi
          obtain ⟨hi1, hir, higcd⟩ := o211417g_mem_coprimeIndices hi'.1
          have hstep := o211417g_step_pos n (p ^ k) i hi1 (lt_of_le_of_lt hir hrq)
            higcd (lt_of_le_of_lt hir hrn) hi'.2
          omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hden_dvd_num : den ∣ num := o211417g_den_dvd_num n
  have hnum_eq : num = den * a n := (Nat.mul_div_cancel' hden_dvd_num).symm
  change P ∣ D * a n
  have hmul_dvd : den * P ∣ den * (D * a n) := by
    have h1 : P * den = den * P := mul_comm P den
    have h2 : D * num = den * (D * a n) := by rw [hnum_eq]; ring
    rwa [h1, h2] at hprod_dvd
  exact (mul_dvd_mul_iff_left hden_pos.ne').mp hmul_dvd

theorem general_divisibility (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, (divisorProduct n r) ∣ (D * (a n : ℤ)) := by
  have _ := hr
  refine ⟨((r.factorial ^ r : ℕ) : ℤ), ?_, ?_⟩
  · exact Int.natCast_pos.mpr (pow_pos (Nat.factorial_pos r) r)
  · intro n
    by_cases hrn : r < 30 * n
    · have hnat := o211417g_dvd_nat r n hrn
      have hcast : ((∏ i ∈ coprimeIndices r, (30 * n - i) : ℕ) : ℤ) = divisorProduct n r := by
        unfold divisorProduct
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨_, hir, _⟩ := o211417g_mem_coprimeIndices hi
        omega
      rw [← hcast]
      have hzdvd := Int.ofNat_dvd.mpr hnat
      simpa [Nat.cast_mul] using hzdvd
    · have h30n_le : 30 * n ≤ r := Nat.le_of_not_lt hrn
      have hdvd_each : ∀ i ∈ coprimeIndices r, (30 * (n : ℤ) - (i : ℤ)) ∣ (r.factorial : ℤ) := by
        intro i hi
        obtain ⟨hi1, hir, higcd⟩ := o211417g_mem_coprimeIndices hi
        have hne : (30 * (n : ℤ) - (i : ℤ)) ≠ 0 := by
          intro h0
          have h30 : 30 ∣ i := ⟨n, by omega⟩
          have h30_1 : 30 ∣ 1 := higcd ▸ Nat.dvd_gcd h30 dvd_rfl
          norm_num at h30_1
        have hpos : 0 < (30 * (n : ℤ) - (i : ℤ)).natAbs := Int.natAbs_pos.mpr hne
        have hle : (30 * (n : ℤ) - (i : ℤ)).natAbs ≤ r := by omega
        exact Int.natAbs_dvd_natAbs.mp (by
          rw [Int.natAbs_natCast]
          exact Nat.dvd_factorial hpos hle)
      have hprod_dvd : divisorProduct n r ∣ (r.factorial : ℤ) ^ (coprimeIndices r).card := by
        unfold divisorProduct
        calc ∏ i ∈ coprimeIndices r, (30 * (n : ℤ) - (i : ℤ))
            ∣ ∏ _i ∈ coprimeIndices r, (r.factorial : ℤ) :=
              Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
          _ = (r.factorial : ℤ) ^ (coprimeIndices r).card := by
              rw [Finset.prod_const]
      have hpow_dvd : (r.factorial : ℤ) ^ (coprimeIndices r).card ∣
          ((r.factorial ^ r : ℕ) : ℤ) := by
        rw [Nat.cast_pow]
        exact pow_dvd_pow (r.factorial : ℤ) (o211417g_coprimeIndices_card_le r)
      exact dvd_trans (dvd_trans hprod_dvd hpow_dvd) (dvd_mul_right _ _)

end OpenProofs.OeisA211417
