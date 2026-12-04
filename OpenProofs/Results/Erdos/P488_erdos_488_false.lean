import FormalConjectures.ErdosProblems.«488»

/-!
# Disproof of `Erdos488.erdos_488` (variant, tier b)

Reference: `OpenProofs.Statements.Erdos488Neg.erdos_488_false`, the negation of the upstream
statement `Erdos488.erdos_488` (Erdős Problem #488).

Attribution: Erdős Problem #488 was first disproved on September 5, 2026 by Declan Gessel using
251-smooth numbers. This file gives an independent, zero-table elementary asymptotic disproof using
only the 30 primes `P = {p < 127 : p.Prime}` (`max P = 113`, next prime `127 = 2^7 - 1`).
-/

open Finset Nat

namespace OpenProofs.Erdos488

/- ## Section 1: Prime set `P = {p < 127 : p.Prime}` and arithmetic margin -/

private def p488_P_list : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private lemma p488_P_list_nodup : p488_P_list.Nodup := by decide

private def p488_P : Finset ℕ := p488_P_list.toFinset

private def p488_P_odd : Finset ℕ := p488_P.erase 2

private def p488_P_prod : ℕ := ∏ p ∈ p488_P, p

private lemma p488_mem_P_iff {p : ℕ} : p ∈ p488_P ↔ p < 127 ∧ p.Prime := by
  rw [p488_P, List.mem_toFinset]
  constructor
  · intro hp
    have hall : ∀ q ∈ p488_P_list, q < 127 ∧ q.Prime := by decide
    exact hall p hp
  · rintro ⟨hlt, hpr⟩
    have hall : ∀ n : Fin 127, n.1.Prime → n.1 ∈ p488_P_list := by decide
    exact hall ⟨p, hlt⟩ hpr

private lemma p488_prime_of_mem_P {p : ℕ} (hp : p ∈ p488_P) : p.Prime :=
  (p488_mem_P_iff.mp hp).2

private lemma p488_lt_127_of_mem_P {p : ℕ} (hp : p ∈ p488_P) : p < 127 :=
  (p488_mem_P_iff.mp hp).1

private lemma p488_two_mem_P : 2 ∈ p488_P :=
  List.mem_toFinset.mpr (by decide)

private lemma p488_prime_of_mem_P_odd {p : ℕ} (hp : p ∈ p488_P_odd) : p.Prime :=
  p488_prime_of_mem_P (Finset.mem_of_mem_erase hp)

private lemma p488_ne_two_of_mem_P_odd {p : ℕ} (hp : p ∈ p488_P_odd) : p ≠ 2 :=
  (Finset.mem_erase.mp hp).1

private lemma p488_P_prod_pos : 0 < p488_P_prod := by
  unfold p488_P_prod
  exact Finset.prod_pos fun p hp => (p488_prime_of_mem_P hp).pos

private lemma p488_two_le_P_prod : 2 ≤ p488_P_prod := by
  unfold p488_P_prod
  exact Nat.le_of_dvd p488_P_prod_pos (Finset.dvd_prod_of_mem _ p488_two_mem_P)

private lemma p488_prime_dvd_prod_iff {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  constructor
  · intro hdvd
    obtain ⟨q, hqS, hqp⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hqS)).mp hqp]
  · exact Finset.dvd_prod_of_mem _

private lemma p488_totient_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q) = ∏ q ∈ S, (q - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      exact hps ((p488_prime_dvd_prod_iff hs hp).mp hdvd)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
        Nat.totient_prime hp, ih hs]

private lemma p488_totient_P_prod_eq :
    Nat.totient p488_P_prod = ∏ p ∈ p488_P, (p - 1) :=
  p488_totient_prod_primes p488_P (fun _ hp => p488_prime_of_mem_P hp)

private lemma p488_P_prod_eq_list_prod : p488_P_prod = (p488_P_list.map id).prod := by
  unfold p488_P_prod p488_P
  exact List.prod_toFinset id p488_P_list_nodup

private lemma p488_totient_P_prod_eq_list_prod :
    Nat.totient p488_P_prod = (p488_P_list.map (fun p => p - 1)).prod := by
  rw [p488_totient_P_prod_eq, p488_P]
  exact List.prod_toFinset (fun p => p - 1) p488_P_list_nodup

private lemma p488_margin_list :
    14 * 64 * (p488_P_list.map id).prod < 63 * 127 * (p488_P_list.map (fun p => p - 1)).prod := by
  norm_num [p488_P_list]

private lemma p488_margin_nat :
    14 * 64 * p488_P_prod < 63 * 127 * Nat.totient p488_P_prod := by
  rw [p488_totient_P_prod_eq_list_prod, p488_P_prod_eq_list_prod]
  exact p488_margin_list

private lemma p488_margin_real_aux (P Phi : ℕ) (hpos : 0 < P)
    (hnat : 14 * 64 * P < 63 * 127 * Phi) :
    (14 : ℝ) < (63 : ℝ) / 64 * 127 * ((Phi : ℝ) / (P : ℝ)) := by
  have hreal : ((14 * 64 * P : ℕ) : ℝ) < ((63 * 127 * Phi : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnat
  push_cast at hreal
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hpos
  have hdiv : (14 : ℝ) < (63 * 127 * (Phi : ℝ)) / (64 * (P : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  calc (14 : ℝ) < (63 * 127 * (Phi : ℝ)) / (64 * (P : ℝ)) := hdiv
    _ = (63 : ℝ) / 64 * 127 * ((Phi : ℝ) / (P : ℝ)) := by ring

private lemma p488_margin_real :
    (14 : ℝ) < (63 : ℝ) / 64 * 127 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) :=
  p488_margin_real_aux p488_P_prod (Nat.totient p488_P_prod) p488_P_prod_pos p488_margin_nat

/- ## Section 2: Smooth/rough factorization and `B ∩ [1, n] = A` -/

private def p488_IsSmooth (S : Finset ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∀ p ∈ x.primeFactors, p ∈ S

private instance p488_decidableIsSmooth (S : Finset ℕ) (x : ℕ) :
    Decidable (p488_IsSmooth S x) := by
  unfold p488_IsSmooth
  infer_instance

private lemma p488_isSmooth_dvd {S : Finset ℕ} {x y : ℕ}
    (hx : p488_IsSmooth S x) (hy0 : 0 < y) (hdvd : y ∣ x) : p488_IsSmooth S y := by
  refine ⟨hy0, fun p hp => hx.2 p ?_⟩
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, dvd_trans hp.2.1 hdvd, Nat.ne_of_gt hx.1⟩

private lemma p488_isSmooth_mul {S : Finset ℕ} {x y : ℕ}
    (hx : p488_IsSmooth S x) (hy : p488_IsSmooth S y) : p488_IsSmooth S (x * y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, fun p hp => ?_⟩
  rw [Nat.mem_primeFactors] at hp
  rcases hp.1.dvd_mul.mp hp.2.1 with hpx | hpy
  · exact hx.2 p (Nat.mem_primeFactors.mpr ⟨hp.1, hpx, Nat.ne_of_gt hx.1⟩)
  · exact hy.2 p (Nat.mem_primeFactors.mpr ⟨hp.1, hpy, Nat.ne_of_gt hy.1⟩)

private lemma p488_isSmooth_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) (k : ℕ) :
    p488_IsSmooth S (p ^ k) := by
  refine ⟨pow_pos hp.pos k, fun q hq => ?_⟩
  rw [Nat.mem_primeFactors] at hq
  rwa [(Nat.prime_dvd_prime_iff_eq hq.1 hp).mp (hq.1.dvd_of_dvd_pow hq.2.1)]

private lemma p488_isSmooth_coprime {x u : ℕ}
    (hx : p488_IsSmooth p488_P x) (hu : Nat.Coprime u p488_P_prod) : Nat.Coprime x u := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp : (Nat.gcd x u).minFac.Prime := Nat.minFac_prime hne
  have hdx : (Nat.gcd x u).minFac ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left x u)
  have hdu : (Nat.gcd x u).minFac ∣ u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right x u)
  have hpP : (Nat.gcd x u).minFac ∈ p488_P :=
    hx.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hdx, Nat.ne_of_gt hx.1⟩)
  have hdP : (Nat.gcd x u).minFac ∣ p488_P_prod := Finset.dvd_prod_of_mem _ hpP
  have hd1 : (Nat.gcd x u).minFac ∣ 1 := by
    rw [← hu.gcd_eq_one]
    exact Nat.dvd_gcd hdu hdP
  exact hp.not_dvd_one hd1

private lemma p488_smooth_rough_unique {s₁ s₂ u₁ u₂ : ℕ}
    (hs₁ : p488_IsSmooth p488_P s₁) (hs₂ : p488_IsSmooth p488_P s₂)
    (hu₁ : Nat.Coprime u₁ p488_P_prod) (hu₂ : Nat.Coprime u₂ p488_P_prod)
    (heq : s₁ * u₁ = s₂ * u₂) : s₁ = s₂ ∧ u₁ = u₂ := by
  have h12 : s₁ ∣ s₂ :=
    (p488_isSmooth_coprime hs₁ hu₂).dvd_of_dvd_mul_right ⟨u₁, heq.symm⟩
  have h21 : s₂ ∣ s₁ :=
    (p488_isSmooth_coprime hs₂ hu₁).dvd_of_dvd_mul_right ⟨u₂, heq⟩
  have hs : s₁ = s₂ := Nat.dvd_antisymm h12 h21
  subst hs
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hs₁.1 heq⟩

private lemma p488_exists_smooth_rough (x : ℕ) (hx : 0 < x) :
    ∃ s u : ℕ, x = s * u ∧ p488_IsSmooth p488_P s ∧ 0 < u ∧ Nat.Coprime u p488_P_prod := by
  classical
  let s := ∏ p ∈ x.primeFactors ∩ p488_P, p ^ x.factorization p
  let u := ∏ p ∈ x.primeFactors \ p488_P, p ^ x.factorization p
  have hmul : s * u = x := by
    dsimp only [s, u]
    rw [Finset.prod_inter_mul_prod_sdiff]
    have hfac := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hx)
    simpa [Finsupp.prod, Nat.support_factorization] using hfac
  have hs_pos : 0 < s := Finset.prod_pos fun p hp =>
    pow_pos (p488_prime_of_mem_P (Finset.mem_inter.mp hp).2).pos _
  have hu_pos : 0 < u := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hs_sm : p488_IsSmooth p488_P s := by
    refine ⟨hs_pos, fun q hq => ?_⟩
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨p, hp_mem, hqp⟩ := (hq.1.prime.dvd_finsetProd_iff (fun p => p ^ x.factorization p)).mp hq.2.1
    have hpP : p ∈ p488_P := (Finset.mem_inter.mp hp_mem).2
    have hq_eq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq.1 (p488_prime_of_mem_P hpP)).mp (hq.1.dvd_of_dvd_pow hqp)
    rwa [hq_eq]
  have hu_cop : Nat.Coprime u p488_P_prod := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hq : (Nat.gcd u p488_P_prod).minFac.Prime := Nat.minFac_prime hne
    have hdu : (Nat.gcd u p488_P_prod).minFac ∣ u :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hdP : (Nat.gcd u p488_P_prod).minFac ∣ p488_P_prod :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hqP : (Nat.gcd u p488_P_prod).minFac ∈ p488_P :=
      (p488_prime_dvd_prod_iff (fun _ h => p488_prime_of_mem_P h) hq).mp hdP
    obtain ⟨p, hp_mem, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p ^ x.factorization p)).mp hdu
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp_mem).1
    have hq_eq : (Nat.gcd u p488_P_prod).minFac = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow hqp)
    exact (Finset.mem_sdiff.mp hp_mem).2 (hq_eq ▸ hqP)
  exact ⟨s, u, hmul.symm, hs_sm, hu_pos, hu_cop⟩

private def p488_A (T : ℕ) : Finset ℕ :=
  (Finset.Icc T (127 * T - 1)).filter (p488_IsSmooth p488_P)

private abbrev p488_B (T : ℕ) : Set ℕ :=
  {n ≥ 1 | ∃ a ∈ p488_A T, a ∣ n}

private lemma p488_exists_pow_two_in_Icc {T : ℕ} (hT : 2 ≤ T) :
    ∃ j : ℕ, T ≤ 2 ^ j ∧ 2 ^ j ≤ 127 * T - 1 := by
  have hex : ∃ j : ℕ, T ≤ 2 ^ j := ⟨T, le_of_lt Nat.lt_two_pow_self⟩
  classical
  let j := Nat.find hex
  have hj : T ≤ 2 ^ j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj; omega
  have hj_prev : 2 ^ (j - 1) < T := by
    have h := Nat.find_min hex (show j - 1 < j by omega)
    omega
  have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
    rw [← _root_.pow_succ', show j - 1 + 1 = j by omega]
  exact ⟨j, hj, by omega⟩

private lemma p488_A_nonempty {T : ℕ} (hT : 2 ≤ T) : (p488_A T).Nonempty := by
  obtain ⟨j, hlo, hhi⟩ := p488_exists_pow_two_in_Icc hT
  exact ⟨2 ^ j, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, p488_isSmooth_pow Nat.prime_two p488_two_mem_P j⟩⟩

private lemma p488_zero_not_mem_A {T : ℕ} (hT : 2 ≤ T) : 0 ∉ p488_A T := fun h => by
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega

private lemma p488_one_not_mem_A {T : ℕ} (hT : 2 ≤ T) : 1 ∉ p488_A T := fun h => by
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega

private lemma p488_A_max_le {T : ℕ} : (p488_A T).max ≤ (127 * T - 1 : ℕ) := by
  cases hmax : (p488_A T).max with
  | bot => exact bot_le
  | coe a =>
    have ha : a ∈ p488_A T := Finset.mem_of_max hmax
    exact WithBot.coe_le_coe.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2

private lemma p488_exists_dvd_in_A_of_smooth_ge {T : ℕ} (hT : 2 ≤ T) :
    ∀ s : ℕ, p488_IsSmooth p488_P s → T ≤ s → ∃ a ∈ p488_A T, a ∣ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs hTs
    by_cases hle : s ≤ 127 * T - 1
    · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hTs, hle⟩, hs⟩, dvd_refl s⟩
    · have hs_ge : 127 * T ≤ s := by omega
      let p := s.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hps : p ∣ s := Nat.minFac_dvd s
      have hpP : p ∈ p488_P := hs.2 p (Nat.mem_primeFactors.mpr ⟨hp, hps, Nat.ne_of_gt hs.1⟩)
      have hp_lt : p < 127 := p488_lt_127_of_mem_P hpP
      have hmul : p * (s / p) = s := Nat.mul_div_cancel' hps
      have hs'_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs.1 hps) hp.pos
      have hs'_lt : s / p < s := Nat.div_lt_self hs.1 hp.one_lt
      have hs'_ge : T ≤ s / p := by nlinarith
      have hs'_sm : p488_IsSmooth p488_P (s / p) :=
        p488_isSmooth_dvd hs hs'_pos ⟨p, by rw [mul_comm]; exact hmul.symm⟩
      obtain ⟨a, haA, ha_dvd⟩ := ih (s / p) hs'_lt hs'_sm hs'_ge
      exact ⟨a, haA, dvd_trans ha_dvd ⟨p, by rw [mul_comm]; exact hmul.symm⟩⟩

private lemma p488_mem_B_iff {T s u : ℕ} (hT : 2 ≤ T)
    (hs : p488_IsSmooth p488_P s) (hu0 : 0 < u) (hu : Nat.Coprime u p488_P_prod) :
    s * u ∈ p488_B T ↔ T ≤ s := by
  constructor
  · rintro ⟨_, a, haA, hadvd⟩
    have ha_sm : p488_IsSmooth p488_P a := (Finset.mem_filter.mp haA).2
    have ha_ge : T ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1
    exact le_trans ha_ge
      (Nat.le_of_dvd hs.1 ((p488_isSmooth_coprime ha_sm hu).dvd_of_dvd_mul_right hadvd))
  · intro hTs
    obtain ⟨a, haA, has⟩ := p488_exists_dvd_in_A_of_smooth_ge hT s hs hTs
    exact ⟨Nat.mul_pos hs.1 hu0, a, haA, dvd_mul_of_dvd_left has u⟩

private lemma p488_B_inter_Icc_eq_A {T : ℕ} (hT : 2 ≤ T) :
    (Finset.Icc 1 (127 * T - 1)).filter (· ∈ p488_B T) = p488_A T := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, p488_A]
  constructor
  · rintro ⟨⟨hx1, hxn⟩, hxB⟩
    obtain ⟨s, u, rfl, hs, hu0, hu_cop⟩ := p488_exists_smooth_rough x (by omega)
    have hTs : T ≤ s := (p488_mem_B_iff hT hs hu0 hu_cop).mp hxB
    have hu_lt : u < 127 := by
      by_contra hge
      have h127 : 127 * T ≤ s * u := by nlinarith
      omega
    have hu1 : u = 1 := by
      by_contra hne1
      let p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpu : p ∣ u := Nat.minFac_dvd u
      have hpP : p ∈ p488_P := p488_mem_P_iff.mpr ⟨lt_of_le_of_lt (Nat.minFac_le hu0) hu_lt, hp⟩
      have hd1 : p ∣ 1 := by
        rw [← hu_cop.gcd_eq_one]
        exact Nat.dvd_gcd hpu (Finset.dvd_prod_of_mem _ hpP)
      exact hp.not_dvd_one hd1
    subst hu1
    rw [mul_one] at hxn ⊢
    exact ⟨⟨hTs, hxn⟩, hs⟩
  · rintro ⟨⟨hTx, hxn⟩, hsm⟩
    exact ⟨⟨by omega, hxn⟩,
      ⟨by omega, x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hTx, hxn⟩, hsm⟩, dvd_refl x⟩⟩

/- ## Section 3: 2-power peeling upper bound on `|A|` and finite lower bound on `|B ∩ [1, m]| / m` -/

private def p488_S_odd (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (p488_IsSmooth p488_P_odd)

private lemma p488_isSmooth_odd_not_dvd_two {t : ℕ} (ht : p488_IsSmooth p488_P_odd t) : ¬ 2 ∣ t := by
  intro hdvd
  exact p488_ne_two_of_mem_P_odd
    (ht.2 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, Nat.ne_of_gt ht.1⟩)) rfl

private lemma p488_isSmooth_P_of_odd {t : ℕ} (ht : p488_IsSmooth p488_P_odd t) :
    p488_IsSmooth p488_P t :=
  ⟨ht.1, fun p hp => Finset.mem_of_mem_erase (ht.2 p hp)⟩

private lemma p488_exists_two_pow_mul_ge (T t : ℕ) (ht : 0 < t) : ∃ j : ℕ, T ≤ 2 ^ j * t :=
  ⟨T, le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ ht)⟩

private noncomputable def p488_j0 (T t : ℕ) : ℕ :=
  open scoped Classical in
  if ht : 0 < t then Nat.find (p488_exists_two_pow_mul_ge T t ht) else 0

private lemma p488_j0_spec {T t : ℕ} (ht : 0 < t) : T ≤ 2 ^ p488_j0 T t * t := by
  classical
  simp only [p488_j0, ht, ↓reduceDIte]
  exact Nat.find_spec (p488_exists_two_pow_mul_ge T t ht)

private lemma p488_j0_min {T t j : ℕ} (ht : 0 < t) (hj : T ≤ 2 ^ j * t) : p488_j0 T t ≤ j := by
  classical
  simp only [p488_j0, ht, ↓reduceDIte]
  exact Nat.find_min' (p488_exists_two_pow_mul_ge T t ht) hj

private lemma p488_j0_upper {T t : ℕ} (ht : 0 < t) (hlt : t < T) :
    2 ^ p488_j0 T t * t < 2 * T := by
  classical
  have hspec := p488_j0_spec (T := T) ht
  have hj_pos : 1 ≤ p488_j0 T t := by
    by_contra h0
    have hj0 : p488_j0 T t = 0 := by omega
    rw [hj0, pow_zero, one_mul] at hspec; omega
  have hprev : ¬ T ≤ 2 ^ (p488_j0 T t - 1) * t := by
    simp only [p488_j0, ht, ↓reduceDIte] at hj_pos ⊢
    exact Nat.find_min (p488_exists_two_pow_mul_ge T t ht) (by omega)
  have h2pow : 2 ^ p488_j0 T t = 2 * 2 ^ (p488_j0 T t - 1) := by
    rw [← _root_.pow_succ', show p488_j0 T t - 1 + 1 = p488_j0 T t by omega]
  rw [h2pow, mul_assoc]; omega

private lemma p488_card_A_le {T : ℕ} (hT : 2 ≤ T) :
    (p488_A T).card ≤ 7 * (p488_S_odd (127 * T)).card := by
  let f : ℕ → ℕ × ℕ := fun a =>
    let j := a.factorization 2
    let t := a / 2 ^ j
    (t, j - p488_j0 T t)
  have hmaps : ∀ a ∈ p488_A T, f a ∈ p488_S_odd (127 * T) ×ˢ Finset.range 7 := by
    intro a ha
    have haIcc := (Finset.mem_filter.mp ha).1
    have haSm := (Finset.mem_filter.mp ha).2
    have hTa : T ≤ a := (Finset.mem_Icc.mp haIcc).1
    have ha_le : a ≤ 127 * T - 1 := (Finset.mem_Icc.mp haIcc).2
    let j := a.factorization 2
    let t := a / 2 ^ j
    have hmul : 2 ^ j * t = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd haSm.1 (Nat.ordProj_dvd a 2)) (pow_pos (by norm_num) _)
    have ht_not2 : ¬ 2 ∣ t := by
      rintro ⟨t', ht'⟩
      have hdvd : 2 ^ (j + 1) ∣ a := ⟨t', by rw [← hmul, ht', pow_succ]; ring⟩
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt haSm.1)).mp hdvd
      omega
    have ht_sm_P : p488_IsSmooth p488_P t :=
      p488_isSmooth_dvd haSm ht_pos ⟨2 ^ j, by rw [mul_comm]; exact hmul.symm⟩
    have ht_sm_odd : p488_IsSmooth p488_P_odd t := by
      refine ⟨ht_pos, fun p hp => Finset.mem_erase.mpr ⟨?_, ht_sm_P.2 p hp⟩⟩
      rintro rfl; exact ht_not2 (Nat.dvd_of_mem_primeFactors hp)
    have ht_mem : t ∈ p488_S_odd (127 * T) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ht_pos, le_trans (Nat.div_le_self a _) (by omega)⟩, ht_sm_odd⟩
    have hj_ge : p488_j0 T t ≤ j := p488_j0_min ht_pos (by rw [hmul]; exact hTa)
    have hj_lt : j - p488_j0 T t < 7 := by
      by_contra hge
      have h7 : p488_j0 T t + 7 ≤ j := by omega
      have h128 : 128 * T ≤ a := by
        calc 128 * T = 2 ^ 7 * T := by norm_num
          _ ≤ 2 ^ 7 * (2 ^ p488_j0 T t * t) := Nat.mul_le_mul_left _ (p488_j0_spec ht_pos)
          _ = 2 ^ (p488_j0 T t + 7) * t := by rw [pow_add]; ring
          _ ≤ 2 ^ j * t := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by norm_num) h7)
          _ = a := hmul
      omega
    exact Finset.mem_product.mpr ⟨ht_mem, Finset.mem_range.mpr hj_lt⟩
  have hinj : Set.InjOn f (p488_A T) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hTa₁ : T ≤ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1).1
    have hTa₂ : T ≤ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1
    have hmul₁ : 2 ^ a₁.factorization 2 * (a₁ / 2 ^ a₁.factorization 2) = a₁ :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd a₁ 2)
    have hmul₂ : 2 ^ a₂.factorization 2 * (a₂ / 2 ^ a₂.factorization 2) = a₂ :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd a₂ 2)
    have ht₁_pos : 0 < a₁ / 2 ^ a₁.factorization 2 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a₁ 2)) (pow_pos (by norm_num) _)
    have ht₂_pos : 0 < a₂ / 2 ^ a₂.factorization 2 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a₂ 2)) (pow_pos (by norm_num) _)
    have hj₁_ge : p488_j0 T (a₁ / 2 ^ a₁.factorization 2) ≤ a₁.factorization 2 :=
      p488_j0_min ht₁_pos (by rw [hmul₁]; exact hTa₁)
    have hj₂_ge : p488_j0 T (a₂ / 2 ^ a₂.factorization 2) ≤ a₂.factorization 2 :=
      p488_j0_min ht₂_pos (by rw [hmul₂]; exact hTa₂)
    have ht_eq : a₁ / 2 ^ a₁.factorization 2 = a₂ / 2 ^ a₂.factorization 2 := congrArg Prod.fst heq
    have hdiff_eq : a₁.factorization 2 - p488_j0 T (a₁ / 2 ^ a₁.factorization 2) =
        a₂.factorization 2 - p488_j0 T (a₂ / 2 ^ a₂.factorization 2) := congrArg Prod.snd heq
    rw [ht_eq] at hj₁_ge hdiff_eq
    have hj_eq : a₁.factorization 2 = a₂.factorization 2 := by omega
    rw [← hmul₁, ← hmul₂, ht_eq, hj_eq]
  calc (p488_A T).card
      ≤ (p488_S_odd (127 * T) ×ˢ Finset.range 7).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = 7 * (p488_S_odd (127 * T)).card := by
        rw [Finset.card_product, Finset.card_range, mul_comm]

private lemma p488_coprime_mul_add_iff (a b c : ℕ) :
    Nat.Coprime (a * b + c) b ↔ Nat.Coprime c b := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm (a * b + c) b, Nat.gcd_rec b (a * b + c),
      Nat.add_comm (a * b) c, Nat.add_mul_mod_self_right, ← Nat.gcd_rec b c, Nat.gcd_comm]

private lemma p488_card_coprime_Icc_self {M : ℕ} (hM : 2 ≤ M) :
    ((Finset.Icc 1 M).filter (fun u => Nat.Coprime u M)).card = Nat.totient M := by
  rw [Nat.totient_eq_card_coprime]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu1, huM⟩, hcop⟩
    have hne : u ≠ M := by
      rintro rfl; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
    exact ⟨by omega, hcop.symm⟩
  · rintro ⟨huM, hcop⟩
    have hne0 : u ≠ 0 := by
      rintro rfl; have := hcop.gcd_eq_one; rw [Nat.gcd_zero_right] at this; omega
    exact ⟨⟨by omega, by omega⟩, hcop.symm⟩

private lemma p488_card_coprime_Icc_mul {M : ℕ} (hM : 2 ≤ M) :
    ∀ Q : ℕ, ((Finset.Icc 1 (Q * M)).filter (fun u => Nat.Coprime u M)).card = Q * Nat.totient M := by
  intro Q
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.Icc 1 ((Q + 1) * M) =
        Finset.Icc 1 (Q * M) ∪ Finset.Icc (Q * M + 1) ((Q + 1) * M) := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]
      have : (Q + 1) * M = Q * M + M := by ring
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (Q * M)).filter (fun u => Nat.Coprime u M))
        ((Finset.Icc (Q * M + 1) ((Q + 1) * M)).filter (fun u => Nat.Coprime u M)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu2).1).1
      omega
    have hblock : ((Finset.Icc (Q * M + 1) ((Q + 1) * M)).filter (fun u => Nat.Coprime u M)).card =
        Nat.totient M := by
      rw [← p488_card_coprime_Icc_self hM]
      symm
      refine Finset.card_bij (fun r _ => Q * M + r) ?_ ?_ ?_
      · intro r hr
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        have hmul : (Q + 1) * M = Q * M + M := by ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          (p488_coprime_mul_add_iff Q M r).mpr (Finset.mem_filter.mp hr).2⟩
      · intro _ _ _ _ heq; omega
      · intro u hu
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
        have hmul : (Q + 1) * M = Q * M + M := by ring
        refine ⟨u - Q * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        rw [← p488_coprime_mul_add_iff Q M (u - Q * M), show Q * M + (u - Q * M) = u by omega]
        exact (Finset.mem_filter.mp hu).2
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblock]
    ring

private lemma p488_pow_two_mul_odd_inj {e₁ e₂ t₁ t₂ : ℕ}
    (ht₁ : p488_IsSmooth p488_P_odd t₁) (ht₂ : p488_IsSmooth p488_P_odd t₂)
    (heq : 2 ^ e₁ * t₁ = 2 ^ e₂ * t₂) : e₁ = e₂ ∧ t₁ = t₂ := by
  have h1 : (2 ^ e₁ * t₁).factorization 2 = e₁ := by
    rw [Nat.factorization_mul (pow_ne_zero e₁ (by norm_num)) (Nat.ne_of_gt ht₁.1),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (p488_isSmooth_odd_not_dvd_two ht₁), add_zero]
  have h2 : (2 ^ e₂ * t₂).factorization 2 = e₂ := by
    rw [Nat.factorization_mul (pow_ne_zero e₂ (by norm_num)) (Nat.ne_of_gt ht₂.1),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (p488_isSmooth_odd_not_dvd_two ht₂), add_zero]
  have he : e₁ = e₂ := by rw [← h1, heq, h2]
  subst he
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) e₁) heq⟩

private lemma p488_exists_m_lower {T : ℕ} (hT : 2 ≤ T) :
    ∃ m : ℕ, 127 * T - 1 < m ∧
      (63 : ℝ) / 64 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
          ((p488_S_odd (T - 1)).card : ℝ) / (T : ℝ) ≤
        (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) / (m : ℝ) := by
  let g : ℕ × ℕ → ℕ := fun p => 2 ^ (p488_j0 T p.1 + p.2) * p.1
  let dom : Finset (ℕ × ℕ) := p488_S_odd (T - 1) ×ˢ Finset.range 6
  let S_fin : Finset ℕ := dom.image g
  have hginj : Set.InjOn g dom := by
    intro p₁ hp₁ p₂ hp₂ heq
    have ht₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have ht₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    obtain ⟨he, ht⟩ := p488_pow_two_mul_odd_inj ht₁ ht₂ heq
    have hj : p₁.2 = p₂.2 := by rw [ht] at he; omega
    exact Prod.ext ht hj
  have hSfin_prop : ∀ s ∈ S_fin, p488_IsSmooth p488_P s ∧ T ≤ s := by
    intro s hs
    obtain ⟨⟨t, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hs
    have ht_sm := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
    refine ⟨p488_isSmooth_mul (p488_isSmooth_pow Nat.prime_two p488_two_mem_P _)
        (p488_isSmooth_P_of_odd ht_sm), ?_⟩
    exact le_trans (p488_j0_spec ht_sm.1)
      (Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  let m : ℕ := (127 * T + 1) * p488_P_prod * (∏ s ∈ S_fin, s)
  have hprod_pos : 0 < ∏ s ∈ S_fin, s := Finset.prod_pos fun s hs => (hSfin_prop s hs).1.1
  have hm_gt : 127 * T - 1 < m := by
    have h1 : 1 ≤ p488_P_prod * (∏ s ∈ S_fin, s) := Nat.mul_pos p488_P_prod_pos hprod_pos
    have h2 : 127 * T + 1 ≤ m := by
      dsimp only [m]; rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ h1
    omega
  have hm_pos : 0 < m := by omega
  have hdvd_m : ∀ s ∈ S_fin, s * p488_P_prod ∣ m := by
    intro s hs
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x => x) hs
    exact ⟨(127 * T + 1) * c, by dsimp only [m]; rw [hc]; ring⟩
  let fib : ℕ → Finset ℕ := fun s =>
    (Finset.Icc 1 (m / s)).filter (fun u => Nat.Coprime u p488_P_prod)
  have hmaps : ∀ p ∈ S_fin.sigma fib, p.1 * p.2 ∈ (Finset.Icc 1 m).filter (· ∈ p488_B T) := by
    intro ⟨s, u⟩ hp
    rw [Finset.mem_sigma] at hp
    have hu1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1
    have hu_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).2
    have hucop := (Finset.mem_filter.mp hp.2).2
    have hsm := (hSfin_prop s hp.1).1
    have hTs := (hSfin_prop s hp.1).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hsm.1 (by omega),
          le_trans (Nat.mul_le_mul_left s hu_le) (Nat.mul_div_le m s)⟩,
       (p488_mem_B_iff hT hsm (by omega) hucop).mpr hTs⟩
  have hinj : Set.InjOn (fun p : (s : ℕ) × ℕ => p.1 * p.2) (S_fin.sigma fib) := by
    intro ⟨s₁, u₁⟩ hp₁ ⟨s₂, u₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    obtain ⟨hs_eq, hu_eq⟩ := p488_smooth_rough_unique (hSfin_prop s₁ hp₁.1).1
      (hSfin_prop s₂ hp₂.1).1 (Finset.mem_filter.mp hp₁.2).2 (Finset.mem_filter.mp hp₂.2).2 heq
    subst hs_eq; subst hu_eq; rfl
  have hcard_nat : ∑ s ∈ S_fin, (fib s).card ≤ ((Finset.Icc 1 m).filter (· ∈ p488_B T)).card := by
    rw [← Finset.card_sigma]
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  have hfib_card : ∀ s ∈ S_fin, ((fib s).card : ℝ) =
      (m : ℝ) * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
    intro s hs
    obtain ⟨Q, hQ⟩ := hdvd_m s hs
    have hs_pos : 0 < s := (hSfin_prop s hs).1.1
    have hm_div : m / s = Q * p488_P_prod := by
      have : m = s * (Q * p488_P_prod) := by rw [hQ]; ring
      rw [this, Nat.mul_div_cancel_left _ hs_pos]
    have hfc : (fib s).card = Q * Nat.totient p488_P_prod := by
      dsimp only [fib]; rw [hm_div]; exact p488_card_coprime_Icc_mul p488_two_le_P_prod Q
    have hQr : (m : ℝ) = (s : ℝ) * (p488_P_prod : ℝ) * (Q : ℝ) := by exact_mod_cast hQ
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have hP_ne : (p488_P_prod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p488_P_prod_pos)
    rw [hfc, hQr]
    push_cast
    generalize (p488_P_prod : ℝ) = PR at hP_ne ⊢
    generalize (Nat.totient p488_P_prod : ℝ) = PhiR
    field_simp [hs_ne, hP_ne]
  have hsum_real :
      (m : ℝ) * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
          (∑ s ∈ S_fin, (1 : ℝ) / (s : ℝ)) ≤
        (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) := by
    have hle : (∑ s ∈ S_fin, ((fib s).card : ℝ)) ≤
        (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) := by exact_mod_cast hcard_nat
    calc (m : ℝ) * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
            (∑ s ∈ S_fin, (1 : ℝ) / (s : ℝ))
        = ∑ s ∈ S_fin, (m : ℝ) * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
            ((1 : ℝ) / (s : ℝ)) := by rw [Finset.mul_sum]
      _ = ∑ s ∈ S_fin, ((fib s).card : ℝ) :=
            Finset.sum_congr rfl fun s hs => (hfib_card s hs).symm
      _ ≤ (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) := hle
  have hgeom : (∑ j ∈ Finset.range 6, ((1 : ℝ) / 2) ^ j) = (63 : ℝ) / 32 := by
    norm_num [Finset.sum_range_succ]
  have hSfin_sum : (63 : ℝ) / 64 * ((p488_S_odd (T - 1)).card : ℝ) / (T : ℝ) ≤
      ∑ s ∈ S_fin, (1 : ℝ) / (s : ℝ) := by
    rw [Finset.sum_image hginj, Finset.sum_product]
    have hinner : ∀ t ∈ p488_S_odd (T - 1),
        (63 : ℝ) / 64 / (T : ℝ) ≤ ∑ j ∈ Finset.range 6, (1 : ℝ) / (g (t, j) : ℝ) := by
      intro t ht
      have htSm := (Finset.mem_filter.mp ht).2
      have ht_lt : t < T := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2; omega
      have hub : 2 ^ p488_j0 T t * t < 2 * T := p488_j0_upper htSm.1 ht_lt
      have hrew : ∑ j ∈ Finset.range 6, (1 : ℝ) / (g (t, j) : ℝ) =
          ((1 : ℝ) / ((2 ^ p488_j0 T t * t : ℕ) : ℝ)) *
            (∑ j ∈ Finset.range 6, ((1 : ℝ) / 2) ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]; rw [pow_add]; push_cast; rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]; simp only [one_div, mul_inv, inv_pow]; ring
      rw [hrew, hgeom]
      have hpos1 : (0 : ℝ) < ((2 ^ p488_j0 T t * t : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by norm_num) _) htSm.1)
      have hub_r : ((2 ^ p488_j0 T t * t : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
        exact_mod_cast le_of_lt hub
      have hinv := one_div_le_one_div_of_le hpos1 hub_r
      have hmul := mul_le_mul_of_nonneg_right hinv (by norm_num : (0 : ℝ) ≤ 63 / 32)
      have hT_eq : (63 : ℝ) / 64 / (T : ℝ) = 1 / (2 * (T : ℝ)) * (63 / 32) := by ring
      linarith
    calc (63 : ℝ) / 64 * ((p488_S_odd (T - 1)).card : ℝ) / (T : ℝ)
        = ∑ _t ∈ p488_S_odd (T - 1), (63 : ℝ) / 64 / (T : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ p488_S_odd (T - 1), ∑ j ∈ Finset.range 6, (1 : ℝ) / (g (t, j) : ℝ) :=
          Finset.sum_le_sum hinner
  refine ⟨m, hm_gt, ?_⟩
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hphi_nn : (0 : ℝ) ≤ (Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdiv : ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
      (∑ s ∈ S_fin, (1 : ℝ) / (s : ℝ)) ≤
      (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_rpos]; linarith
  have hcomb := mul_le_mul_of_nonneg_left hSfin_sum hphi_nn
  have heq_lhs :
      (63 : ℝ) / 64 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
          ((p488_S_odd (T - 1)).card : ℝ) / (T : ℝ) =
        ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
          ((63 : ℝ) / 64 * ((p488_S_odd (T - 1)).card : ℝ) / (T : ℝ)) := by ring
  linarith

/- ## Section 4: Zero-integral binomial-telescoping simplex bounds -/

private lemma p488_pow_sub_bounds :
    ∀ (d : ℕ) {u w : ℝ}, 0 ≤ u → 0 ≤ w →
      ((d + 1 : ℕ) : ℝ) * w * u ^ d ≤ (u + w) ^ (d + 1) - u ^ (d + 1) ∧
      (u + w) ^ (d + 1) - u ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) * w * (u + w) ^ d := by
  intro d
  induction d with
  | zero => intro u w _ _; simp
  | succ d ih =>
    intro u w hu hw
    obtain ⟨hlo, hhi⟩ := ih hu hw
    have huw : 0 ≤ u + w := by linarith
    have hdiff_nn : 0 ≤ (u + w) ^ (d + 1) - u ^ (d + 1) := by
      have : u ^ (d + 1) ≤ (u + w) ^ (d + 1) := pow_le_pow_left₀ hu (by linarith) _
      linarith
    have hstep1 : (u + w) ^ (d + 2) - u ^ (d + 2) =
        (u + w) * ((u + w) ^ (d + 1) - u ^ (d + 1)) + w * u ^ (d + 1) := by ring
    have hstep2 : (u + w) ^ (d + 2) - u ^ (d + 2) =
        u * ((u + w) ^ (d + 1) - u ^ (d + 1)) + w * (u + w) ^ (d + 1) := by ring
    constructor
    · rw [hstep1]
      have h1 : u * (((d + 1 : ℕ) : ℝ) * w * u ^ d) ≤
          (u + w) * ((u + w) ^ (d + 1) - u ^ (d + 1)) :=
        le_trans (mul_le_mul_of_nonneg_left hlo hu)
          (mul_le_mul_of_nonneg_right (by linarith) hdiff_nn)
      push_cast at h1 ⊢
      have hu1 : u * u ^ d = u ^ (d + 1) := by rw [_root_.pow_succ']
      linarith [show u * ((d + 1 : ℝ) * w * u ^ d) = (d + 1 : ℝ) * w * (u * u ^ d) by ring,
                show (d + 1 : ℝ) * w * (u * u ^ d) = (d + 1 : ℝ) * w * u ^ (d + 1) by rw [hu1]]
    · rw [hstep2]
      have h2 : u * ((u + w) ^ (d + 1) - u ^ (d + 1)) ≤
          (u + w) * (((d + 1 : ℕ) : ℝ) * w * (u + w) ^ d) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) hdiff_nn)
          (mul_le_mul_of_nonneg_left hhi huw)
      push_cast at h2 ⊢
      have huw1 : (u + w) * (u + w) ^ d = (u + w) ^ (d + 1) := by rw [_root_.pow_succ']
      linarith [show (u + w) * ((d + 1 : ℝ) * w * (u + w) ^ d) =
                  (d + 1 : ℝ) * w * ((u + w) * (u + w) ^ d) by ring,
                show (d + 1 : ℝ) * w * ((u + w) * (u + w) ^ d) =
                  (d + 1 : ℝ) * w * (u + w) ^ (d + 1) by rw [huw1]]

private noncomputable def p488_simplexBox {d : ℕ} (w : Fin d → ℝ) (L : ℝ) :
    Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (Nat.floor (L / w i) + 1))

private noncomputable def p488_simplexSet {d : ℕ} (w : Fin d → ℝ) (L : ℝ) :
    Finset (Fin d → ℕ) :=
  open scoped Classical in
  (p488_simplexBox w L).filter (fun e => ∑ i, (e i : ℝ) * w i ≤ L)

private lemma p488_mem_simplexSet_iff {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {L : ℝ} (_hL : 0 ≤ L) (e : Fin d → ℕ) :
    e ∈ p488_simplexSet w L ↔ ∑ i, (e i : ℝ) * w i ≤ L := by
  classical
  simp only [p488_simplexSet, p488_simplexBox, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hi_le : (e i : ℝ) * w i ≤ L :=
      le_trans (Finset.single_le_sum
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hw j))) (Finset.mem_univ i)) hsum
    have hfl : e i ≤ Nat.floor (L / w i) := Nat.le_floor ((le_div_iff₀ (hw i)).mpr hi_le)
    omega

private lemma p488_simplexCard_succ {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : ∀ i, 0 < w i)
    {L : ℝ} (hL : 0 ≤ L) :
    (p488_simplexSet w L).card =
      ∑ k ∈ Finset.range (Nat.floor (L / w 0) + 1),
        (p488_simplexSet (Fin.tail w) (L - (k : ℝ) * w 0)).card := by
  classical
  have hmaps : ∀ e ∈ p488_simplexSet w L, e 0 ∈ Finset.range (Nat.floor (L / w 0) + 1) := by
    intro e he
    have h0 : (e 0 : ℝ) * w 0 ≤ L :=
      le_trans (Finset.single_le_sum
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hw j))) (Finset.mem_univ 0))
        ((p488_mem_simplexSet_iff hw hL e).mp he)
    have hfl : e 0 ≤ Nat.floor (L / w 0) := Nat.le_floor ((le_div_iff₀ (hw 0)).mpr h0)
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ Nat.floor (L / w 0) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hLk : 0 ≤ L - (k : ℝ) * w 0 := by
    have := (le_div_iff₀ (hw 0)).mp
      (le_trans (Nat.cast_le.mpr hk_le) (Nat.floor_le (div_nonneg hL (le_of_lt (hw 0)))))
    linarith
  have hwt : ∀ i : Fin d, 0 < Fin.tail w i := fun i => hw i.succ
  refine Finset.card_bij (fun e _ => Fin.tail e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    have hsum := (p488_mem_simplexSet_iff hw hL e).mp he.1
    rw [Fin.sum_univ_succ, he.2] at hsum
    refine (p488_mem_simplexSet_iff hwt hLk (Fin.tail e)).mpr ?_
    change ∑ i : Fin d, ((e i.succ : ℕ) : ℝ) * w i.succ ≤ L - (k : ℝ) * w 0
    linarith
  · intro e₁ he₁ e₂ he₂ htail
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    ext i
    exact Fin.cases (by rw [h1, h2]) (fun j => congrFun htail j) i
  · intro e' he'
    have hsum' := (p488_mem_simplexSet_iff hwt hLk e').mp he'
    refine ⟨Fin.cons k e', Finset.mem_filter.mpr ⟨?_, by simp⟩, by ext j; simp⟩
    refine (p488_mem_simplexSet_iff hw hL (Fin.cons k e')).mpr ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change (k : ℝ) * w 0 + ∑ i : Fin d, ((e' i : ℕ) : ℝ) * Fin.tail w i ≤ L
    linarith

private lemma p488_sum_reverse {m : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), f k = ∑ j ∈ Finset.range (m + 1), f (m - j) := by
  refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk; rw [Finset.mem_range] at hk; congr 1; omega

private lemma p488_simplex_bounds :
    ∀ (d : ℕ) (w : Fin d → ℝ), (∀ i, 0 < w i) → ∀ L : ℝ, 0 ≤ L →
      L ^ d / ((d.factorial : ℝ) * ∏ i, w i) ≤ ((p488_simplexSet w L).card : ℝ) ∧
      ((p488_simplexSet w L).card : ℝ) ≤
        (L + ∑ i, w i) ^ d / ((d.factorial : ℝ) * ∏ i, w i) := by
  intro d
  induction d with
  | zero =>
    intro w _ L hL
    have hset : p488_simplexSet w L = {Fin.elim0} := by
      ext e
      rw [p488_mem_simplexSet_iff (fun i => i.elim0) hL e, Finset.mem_singleton]
      simp [Subsingleton.elim e Fin.elim0, hL]
    simp [hset]
  | succ d ih =>
    intro w hw L hL
    have hw0 : 0 < w 0 := hw 0
    have hwt : ∀ i : Fin d, 0 < Fin.tail w i := fun i => hw i.succ
    let m := Nat.floor (L / w 0)
    have hm_le : (m : ℝ) * w 0 ≤ L :=
      (le_div_iff₀ hw0).mp (Nat.floor_le (div_nonneg hL (le_of_lt hw0)))
    have hm_gt : L < ((m : ℝ) + 1) * w 0 := (div_lt_iff₀ hw0).mp (Nat.lt_floor_add_one (L / w 0))
    have hden_pos : (0 : ℝ) < (d.factorial : ℝ) * ∏ i : Fin d, Fin.tail w i :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (Finset.prod_pos fun i _ => hwt i)
    have hden_succ : ((d + 1).factorial : ℝ) * ∏ i : Fin (d + 1), w i =
        (((d + 1 : ℕ) : ℝ) * w 0) * ((d.factorial : ℝ) * ∏ i : Fin d, Fin.tail w i) := by
      rw [Nat.factorial_succ, Fin.prod_univ_succ]; push_cast
      change ((d : ℝ) + 1) * (d.factorial : ℝ) * (w 0 * ∏ i : Fin d, Fin.tail w i) = _
      ring
    have hcard_eq : ((p488_simplexSet w L).card : ℝ) =
        ∑ k ∈ Finset.range (m + 1),
          ((p488_simplexSet (Fin.tail w) (L - (k : ℝ) * w 0)).card : ℝ) := by
      exact_mod_cast p488_simplexCard_succ hw hL
    have hW_split : ∑ i : Fin (d + 1), w i = w 0 + ∑ i : Fin d, Fin.tail w i := by
      rw [Fin.sum_univ_succ]; rfl
    have hW'_nn : 0 ≤ ∑ i : Fin d, Fin.tail w i :=
      Finset.sum_nonneg fun i _ => le_of_lt (hwt i)
    constructor
    · let r : ℝ := L - (m : ℝ) * w 0
      have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
      have hr_lt : r < w 0 := by dsimp only [r]; linarith
      have hterm_lo : ∀ k ∈ Finset.range (m + 1),
          (L - (k : ℝ) * w 0) ^ d / ((d.factorial : ℝ) * ∏ i : Fin d, Fin.tail w i) ≤
            ((p488_simplexSet (Fin.tail w) (L - (k : ℝ) * w 0)).card : ℝ) := by
        intro k hk
        have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        exact (ih (Fin.tail w) hwt (L - (k : ℝ) * w 0) (by nlinarith)).1
      have hsum_pow : L ^ (d + 1) ≤
          ((d + 1 : ℕ) : ℝ) * w 0 * ∑ k ∈ Finset.range (m + 1), (L - (k : ℝ) * w 0) ^ d := by
        rw [p488_sum_reverse (fun k => (L - (k : ℝ) * w 0) ^ d)]
        have hrew : ∑ j ∈ Finset.range (m + 1), (L - ((m - j : ℕ) : ℝ) * w 0) ^ d =
            ∑ j ∈ Finset.range (m + 1), (r + (j : ℝ) * w 0) ^ d := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          dsimp only [r]; congr 1; ring
        rw [hrew, Finset.sum_range_succ']
        have h0 : r ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) * w 0 * (r + (0 : ℕ) * w 0) ^ d := by
          simp only [Nat.cast_zero, zero_mul, add_zero]
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by norm_cast; omega
          have hr_pow : 0 ≤ r ^ d := pow_nonneg hr_nn d
          calc r ^ (d + 1) = r * r ^ d := by rw [_root_.pow_succ']
            _ ≤ w 0 * r ^ d := mul_le_mul_of_nonneg_right (le_of_lt hr_lt) hr_pow
            _ ≤ (((d + 1 : ℕ) : ℝ) * w 0) * r ^ d :=
                mul_le_mul_of_nonneg_right (by nlinarith) hr_pow
        have htel : (r + (m : ℝ) * w 0) ^ (d + 1) - r ^ (d + 1) ≤
            ((d + 1 : ℕ) : ℝ) * w 0 *
              ∑ j ∈ Finset.range m, (r + ((j + 1 : ℕ) : ℝ) * w 0) ^ d := by
          rw [Finset.mul_sum]
          have hsub_eq : (r + (m : ℝ) * w 0) ^ (d + 1) - r ^ (d + 1) =
              ∑ j ∈ Finset.range m,
                ((r + ((j + 1 : ℕ) : ℝ) * w 0) ^ (d + 1) - (r + (j : ℝ) * w 0) ^ (d + 1)) := by
            simpa using (Finset.sum_range_sub (fun j : ℕ => (r + (j : ℝ) * w 0) ^ (d + 1)) m).symm
          rw [hsub_eq]
          refine Finset.sum_le_sum fun j _ => ?_
          have hu_nn : 0 ≤ r + (j : ℝ) * w 0 :=
            add_nonneg hr_nn (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hw0))
          have hstep := (p488_pow_sub_bounds d hu_nn (le_of_lt hw0)).2
          have hadd : r + (j : ℝ) * w 0 + w 0 = r + ((j + 1 : ℕ) : ℝ) * w 0 := by push_cast; ring
          rwa [hadd] at hstep
        have hr_eq : r + (m : ℝ) * w 0 = L := by dsimp only [r]; ring
        rw [hr_eq] at htel
        linarith
      rw [hcard_eq, hden_succ,
          div_le_iff₀ (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) hw0) hden_pos)]
      have h1 : (∑ k ∈ Finset.range (m + 1), (L - (k : ℝ) * w 0) ^ d) /
          ((d.factorial : ℝ) * ∏ i : Fin d, Fin.tail w i) ≤
          ∑ k ∈ Finset.range (m + 1),
            ((p488_simplexSet (Fin.tail w) (L - (k : ℝ) * w 0)).card : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum hterm_lo
      have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mp h1)
        (mul_nonneg (Nat.cast_nonneg (d + 1)) (le_of_lt hw0))
      linarith
    · let W' := ∑ i : Fin d, Fin.tail w i
      let s : ℝ := L + W' - (m : ℝ) * w 0
      have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
      have hterm_hi : ∀ k ∈ Finset.range (m + 1),
          ((p488_simplexSet (Fin.tail w) (L - (k : ℝ) * w 0)).card : ℝ) ≤
            (L - (k : ℝ) * w 0 + W') ^ d / ((d.factorial : ℝ) * ∏ i : Fin d, Fin.tail w i) := by
        intro k hk
        have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        exact (ih (Fin.tail w) hwt (L - (k : ℝ) * w 0) (by nlinarith)).2
      have hsum_pow : ((d + 1 : ℕ) : ℝ) * w 0 *
          ∑ k ∈ Finset.range (m + 1), (L - (k : ℝ) * w 0 + W') ^ d ≤
          (L + W' + w 0) ^ (d + 1) := by
        rw [p488_sum_reverse (fun k => (L - (k : ℝ) * w 0 + W') ^ d)]
        have hrew : ∑ j ∈ Finset.range (m + 1), (L - ((m - j : ℕ) : ℝ) * w 0 + W') ^ d =
            ∑ j ∈ Finset.range (m + 1), (s + (j : ℝ) * w 0) ^ d := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          dsimp only [s]; congr 1; ring
        rw [hrew, Finset.mul_sum]
        have htel : ∑ j ∈ Finset.range (m + 1),
            ((d + 1 : ℕ) : ℝ) * w 0 * (s + (j : ℝ) * w 0) ^ d ≤
            ∑ j ∈ Finset.range (m + 1),
              ((s + ((j + 1 : ℕ) : ℝ) * w 0) ^ (d + 1) - (s + (j : ℝ) * w 0) ^ (d + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hu_nn : 0 ≤ s + (j : ℝ) * w 0 :=
            add_nonneg hs_nn (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hw0))
          have hstep := (p488_pow_sub_bounds d hu_nn (le_of_lt hw0)).1
          have hadd : s + (j : ℝ) * w 0 + w 0 = s + ((j + 1 : ℕ) : ℝ) * w 0 := by push_cast; ring
          rwa [hadd] at hstep
        have hsub_eq : ∑ j ∈ Finset.range (m + 1),
            ((s + ((j + 1 : ℕ) : ℝ) * w 0) ^ (d + 1) - (s + (j : ℝ) * w 0) ^ (d + 1)) =
            (s + ((m + 1 : ℕ) : ℝ) * w 0) ^ (d + 1) - s ^ (d + 1) := by
          simpa using Finset.sum_range_sub (fun j : ℕ => (s + (j : ℝ) * w 0) ^ (d + 1)) (m + 1)
        rw [hsub_eq] at htel
        have hs_eq : s + ((m + 1 : ℕ) : ℝ) * w 0 = L + W' + w 0 := by
          dsimp only [s]; push_cast; ring
        rw [hs_eq] at htel
        have hs_pow : 0 ≤ s ^ (d + 1) := pow_nonneg hs_nn _
        linarith
      rw [hcard_eq, hden_succ, hW_split,
          le_div_iff₀ (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) hw0) hden_pos)]
      have h1 : ∑ k ∈ Finset.range (m + 1),
            ((p488_simplexSet (Fin.tail w) (L - (k : ℝ) * w 0)).card : ℝ) ≤
          (∑ k ∈ Finset.range (m + 1), (L - (k : ℝ) * w 0 + W') ^ d) /
            ((d.factorial : ℝ) * ∏ i : Fin d, Fin.tail w i) := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum hterm_hi
      have h3 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mp h1)
        (mul_nonneg (Nat.cast_nonneg (d + 1)) (le_of_lt hw0))
      rw [show L + (w 0 + W') = L + W' + w 0 by ring]
      linarith

/- ## Section 5: Bijection `S_odd X ≃ simplexSet` and final disproof -/

private lemma p488_card_S_odd_eq_simplex (X : ℕ) (hX : 1 ≤ X) :
    let eP := p488_P_odd.equivFin.symm
    let w : Fin p488_P_odd.card → ℝ := fun i => Real.log ((eP i).1 : ℝ)
    (p488_S_odd X).card = (p488_simplexSet w (Real.log (X : ℝ))).card := by
  classical
  intro eP w
  have hw : ∀ i, 0 < w i := fun i =>
    Real.log_pos (by exact_mod_cast (p488_prime_of_mem_P_odd (eP i).2).one_lt)
  have hLX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hp_inj : Function.Injective (fun i : Fin p488_P_odd.card => (eP i).1) :=
    Subtype.val_injective.comp eP.injective
  have hprod_eq : ∀ t : ℕ, p488_IsSmooth p488_P_odd t →
      ∏ i : Fin p488_P_odd.card, (eP i).1 ^ t.factorization (eP i).1 = t := by
    intro t ht
    have h1 : ∏ i : Fin p488_P_odd.card, (eP i).1 ^ t.factorization (eP i).1 =
        ∏ p ∈ p488_P_odd, p ^ t.factorization p := by
      refine Finset.prod_bij (fun i _ => (eP i).1) (fun i _ => (eP i).2)
        (fun _ _ _ _ h => hp_inj h) ?_ (fun _ _ => rfl)
      intro p hp
      exact ⟨eP.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩
    rw [h1]
    have hsub : t.primeFactors ⊆ p488_P_odd := fun p hp => ht.2 p hp
    rw [← Finset.prod_subset hsub (fun p _ hpnot => by
      have h0 : t.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpnot
      rw [h0, pow_zero])]
    have hfac := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt ht.1)
    simpa [Finsupp.prod, Nat.support_factorization] using hfac
  have hlog_prod : ∀ e : Fin p488_P_odd.card → ℕ,
      Real.log ((∏ i, (eP i).1 ^ e i : ℕ) : ℝ) = ∑ i, (e i : ℝ) * w i := by
    intro e
    push_cast
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (p488_prime_of_mem_P_odd (eP i).2).pos)))]
    refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _
  refine Finset.card_bij (fun t _ => fun i => t.factorization (eP i).1) ?_ ?_ ?_
  · intro t ht
    have htSm := (Finset.mem_filter.mp ht).2
    have ht_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    rw [p488_mem_simplexSet_iff hw hLX, ← hlog_prod, hprod_eq t htSm]
    exact Real.log_le_log (Nat.cast_pos.mpr htSm.1) (Nat.cast_le.mpr ht_le)
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [← hprod_eq t₁ (Finset.mem_filter.mp ht₁).2, ← hprod_eq t₂ (Finset.mem_filter.mp ht₂).2]
    refine Finset.prod_congr rfl fun i _ => by rw [congrFun heq i]
  · intro e he
    have hsum := (p488_mem_simplexSet_iff hw hLX e).mp he
    let t := ∏ i : Fin p488_P_odd.card, (eP i).1 ^ e i
    have ht_pos : 0 < t :=
      Finset.prod_pos fun i _ => pow_pos (p488_prime_of_mem_P_odd (eP i).2).pos _
    have ht_sm : p488_IsSmooth p488_P_odd t := by
      refine ⟨ht_pos, fun q hq => ?_⟩
      rw [Nat.mem_primeFactors] at hq
      obtain ⟨i, _, hqi⟩ := (hq.1.prime.dvd_finsetProd_iff (fun i => (eP i).1 ^ e i)).mp hq.2.1
      rw [(Nat.prime_dvd_prime_iff_eq hq.1 (p488_prime_of_mem_P_odd (eP i).2)).mp
        (hq.1.dvd_of_dvd_pow hqi)]
      exact (eP i).2
    have ht_le : t ≤ X := by
      have hlog : Real.log (t : ℝ) ≤ Real.log (X : ℝ) := by
        dsimp only [t]; rw [hlog_prod]; exact hsum
      exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr ht_pos)
        (Nat.cast_pos.mpr (by omega))).mp hlog
    have hfac_e : ∀ i, t.factorization (eP i).1 = e i := by
      intro i
      dsimp only [t]
      rw [Nat.factorization_prod (fun j _ => pow_ne_zero _
        (Nat.ne_of_gt (p488_prime_of_mem_P_odd (eP j).2).pos)), Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (p488_prime_of_mem_P_odd (eP i).2).factorization_self, mul_one]
      · intro j _ hji
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have hp_i := p488_prime_of_mem_P_odd (eP i).2
        have hp_j := p488_prime_of_mem_P_odd (eP j).2
        exact hji (hp_inj ((Nat.prime_dvd_prime_iff_eq hp_i hp_j).mp (hp_i.dvd_of_dvd_pow hdvd)).symm)
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, ht_sm⟩, funext hfac_e⟩

private lemma p488_bernoulli : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 →
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  intro n
  induction n with
  | zero => intro x _ _; simp
  | succ n ih =>
    intro x hx0 hx1
    have h1x : 0 ≤ 1 - x := by linarith
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc 1 - ((n + 1 : ℕ) : ℝ) * x
        ≤ (1 - x) * (1 - (n : ℝ) * x) := by
          push_cast; nlinarith [mul_nonneg hn (sq_nonneg x)]
      _ ≤ (1 - x) * (1 - x) ^ n := mul_le_mul_of_nonneg_left (ih hx0 hx1) h1x
      _ = (1 - x) ^ (n + 1) := by rw [_root_.pow_succ']

/-- Disproof of Erdős Problem #488 (`Erdos488.erdos_488`). -/
theorem erdos_488_false :
    ¬ (∀ (A : Finset ℕ), A.Nonempty →
      0 ∉ A → 1 ∉ A →
      letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
      ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
        ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
          2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n) := by
  intro h488
  let d := p488_P_odd.card
  let eP := p488_P_odd.equivFin.symm
  let w : Fin d → ℝ := fun i => Real.log ((eP i).1 : ℝ)
  have hw : ∀ i, 0 < w i := fun i =>
    Real.log_pos (by exact_mod_cast (p488_prime_of_mem_P_odd (eP i).2).one_lt)
  let W : ℝ := ∑ i : Fin d, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => le_of_lt (hw i)
  let D : ℝ := (d.factorial : ℝ) * ∏ i : Fin d, w i
  have hD_pos : 0 < D :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (Finset.prod_pos fun i _ => hw i)
  let δ : ℝ := ((63 : ℝ) / 64 * 127 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ))) / 14
  have hδ_gt : 1 < δ := by
    dsimp only [δ]; rw [one_lt_div (by norm_num : (0 : ℝ) < 14)]; exact p488_margin_real
  let ε : ℝ := (δ - 1) / (2 * δ)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have hε_lt : ε < 1 / 2 := by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  let C : ℝ := Real.log 254 + W + 1
  have hlog254_pos : 0 < Real.log 254 := Real.log_pos (by norm_num)
  have hC_ge1 : 1 ≤ C := by dsimp only [C]; linarith
  have hC_pos : 0 < C := by linarith
  let M : ℝ := max 2 (((d + 1 : ℕ) : ℝ) * C / ε)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_bound : ((d + 1 : ℕ) : ℝ) * C / ε ≤ M := le_max_right _ _
  let T : ℕ := Nat.ceil (Real.exp M) + 2
  have hT_ge3 : 3 ≤ T := by
    have h1 : 1 ≤ Nat.ceil (Real.exp M) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos M)).ne'
    dsimp only [T]; omega
  have hT_ge2 : 2 ≤ T := by omega
  have hexp_le : Real.exp M ≤ ((T - 1 : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [T]; omega))
  let L : ℝ := Real.log ((T - 1 : ℕ) : ℝ)
  have hL_ge_M : M ≤ L := by
    dsimp only [L]; rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos M) hexp_le
  have hL_pos : 0 < L := by linarith
  have h127_le : Real.log ((127 * T : ℕ) : ℝ) + W ≤ L + C := by
    have hreal : ((127 * T : ℕ) : ℝ) ≤ 254 * ((T - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 127 * T ≤ 254 * (T - 1))
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hreal
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))] at hlog
    dsimp only [L, C]; linarith
  have hCM_le : C / M ≤ ε / ((d + 1 : ℕ) : ℝ) := by
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [div_le_div_iff₀ hM_pos hd1_pos]
    linarith [(div_le_iff₀ hε_pos).mp hM_bound]
  have hCM_le1 : C / M ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    linarith [div_le_self (le_of_lt hε_pos) hd1]
  have hden127_pos : 0 < Real.log ((127 * T : ℕ) : ℝ) + W := by
    have : 0 < Real.log ((127 * T : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 127 * T))
    linarith
  have hratio_L : 1 - C / M ≤ L / (Real.log ((127 * T : ℕ) : ℝ) + W) := by
    have h1 := div_le_div_of_nonneg_left (le_of_lt hL_pos) hden127_pos h127_le
    have h2 : 1 - C / M ≤ L / (L + C) := by
      rw [le_div_iff₀ (by linarith : 0 < L + C)]
      have hCM_nn : 0 ≤ C / M := div_nonneg (le_of_lt hC_pos) (le_of_lt hM_pos)
      have hCM_le_L : C ≤ C / M * L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]; nlinarith
      nlinarith
    exact le_trans h2 h1
  have hratio_T : 1 - C / M ≤ ((127 * T - 1 : ℕ) : ℝ) / (127 * (T : ℝ)) := by
    have hM_le_T : M ≤ (T : ℝ) := by
      have h1 : M + 1 ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
      have h2 : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hinv : 1 / (127 * (T : ℝ)) ≤ C / M := by
      rw [div_le_div_iff₀ (by positivity) hM_pos]; nlinarith
    have hsub : ((127 * T - 1 : ℕ) : ℝ) = 127 * (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 127 * T)]; push_cast; ring
    rw [hsub, sub_div, div_self (by positivity : (127 * (T : ℝ)) ≠ 0)]
    linarith
  have hprod_ge : 1 / δ <
      (((127 * T - 1 : ℕ) : ℝ) / (127 * (T : ℝ))) *
        (L / (Real.log ((127 * T : ℕ) : ℝ) + W)) ^ d := by
    have h1CM_nn : 0 ≤ 1 - C / M := by linarith
    have hbern := p488_bernoulli (d + 1) (div_nonneg (le_of_lt hC_pos) (le_of_lt hM_pos)) hCM_le1
    have hmul_ε : ((d + 1 : ℕ) : ℝ) * (C / M) ≤ ε := by
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
      linarith [(le_div_iff₀ hd1_pos).mp hCM_le]
    have h1eps : 1 / δ < 1 - ε := by
      dsimp only [ε]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < δ)]
      have : 1 - (δ - 1) / (2 * δ) = (δ + 1) / (2 * δ) := by field_simp; ring
      rw [this]; field_simp; linarith
    have hcomb : (1 - C / M) ^ (d + 1) ≤
        (((127 * T - 1 : ℕ) : ℝ) / (127 * (T : ℝ))) *
          (L / (Real.log ((127 * T : ℕ) : ℝ) + W)) ^ d := by
      rw [_root_.pow_succ']
      exact mul_le_mul hratio_T (pow_le_pow_left₀ h1CM_nn hratio_L d)
        (pow_nonneg h1CM_nn d) (by positivity)
    linarith
  obtain ⟨m, hm_gt, hm_lb⟩ := p488_exists_m_lower hT_ge2
  have hlt_rat := h488 (p488_A T) (p488_A_nonempty hT_ge2)
    (p488_zero_not_mem_A hT_ge2) (p488_one_not_mem_A hT_ge2)
    (127 * T - 1) m hm_gt p488_A_max_le
  have hlt_real :
      (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) / (m : ℝ) <
        2 * (((Finset.Icc 1 (127 * T - 1)).filter (· ∈ p488_B T)).card : ℝ) /
          ((127 * T - 1 : ℕ) : ℝ) := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hlt_rat
    push_cast at hcast
    exact hcast
  rw [p488_B_inter_Icc_eq_A hT_ge2] at hlt_real
  have hS_lo : L ^ d / D ≤ ((p488_S_odd (T - 1)).card : ℝ) := by
    rw [p488_card_S_odd_eq_simplex (T - 1) (by omega)]
    exact (p488_simplex_bounds d w hw L (le_of_lt hL_pos)).1
  have hS_hi : ((p488_S_odd (127 * T)).card : ℝ) ≤
      (Real.log ((127 * T : ℕ) : ℝ) + W) ^ d / D := by
    rw [p488_card_S_odd_eq_simplex (127 * T) (by omega)]
    exact (p488_simplex_bounds d w hw _
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 127 * T)))).2
  have hA_ub : ((p488_A T).card : ℝ) ≤ 7 * ((p488_S_odd (127 * T)).card : ℝ) := by
    exact_mod_cast p488_card_A_le hT_ge2
  have hn_pos : (0 : ℝ) < ((127 * T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_ub_n :
      2 * ((p488_A T).card : ℝ) / ((127 * T - 1 : ℕ) : ℝ) ≤
        14 * ((Real.log ((127 * T : ℕ) : ℝ) + W) ^ d / D) / ((127 * T - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  have h_lb_m :
      (63 : ℝ) / 64 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) * (L ^ d / D) / (T : ℝ) ≤
        (((Finset.Icc 1 m).filter (· ∈ p488_B T)).card : ℝ) / (m : ℝ) := by
    have hphi_nn : (0 : ℝ) ≤ (63 : ℝ) / 64 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) :=
      mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_lo hphi_nn)
      (le_of_lt hT_rpos)) hm_lb
  have hstrict :
      14 * ((Real.log ((127 * T : ℕ) : ℝ) + W) ^ d / D) / ((127 * T - 1 : ℕ) : ℝ) <
        (63 : ℝ) / 64 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) *
          (L ^ d / D) / (T : ℝ) := by
    have hfactor :
        (63 : ℝ) / 64 * ((Nat.totient p488_P_prod : ℝ) / (p488_P_prod : ℝ)) = 14 * δ / 127 := by
      dsimp only [δ]; ring
    rw [hfactor]
    have hpos_lhs :
        0 < 14 * ((Real.log ((127 * T : ℕ) : ℝ) + W) ^ d / D) / ((127 * T - 1 : ℕ) : ℝ) := by
      positivity
    have hkey : 1 < δ * ((((127 * T - 1 : ℕ) : ℝ) / (127 * (T : ℝ))) *
        (L / (Real.log ((127 * T : ℕ) : ℝ) + W)) ^ d) := by
      linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < δ)).mp hprod_ge]
    have hmul_key := mul_lt_mul_of_pos_left hkey hpos_lhs
    have hrhs_eq :
        (14 * ((Real.log ((127 * T : ℕ) : ℝ) + W) ^ d / D) / ((127 * T - 1 : ℕ) : ℝ)) *
          (δ * ((((127 * T - 1 : ℕ) : ℝ) / (127 * (T : ℝ))) *
            (L / (Real.log ((127 * T : ℕ) : ℝ) + W)) ^ d)) =
        14 * δ / 127 * (L ^ d / D) / (T : ℝ) := by
      rw [div_pow]
      field_simp [ne_of_gt hn_pos, ne_of_gt hT_rpos, ne_of_gt hD_pos, ne_of_gt hden127_pos]
    linarith
  linarith

end OpenProofs.Erdos488
