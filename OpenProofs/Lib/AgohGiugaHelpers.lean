import FormalConjectures.Wikipedia.AgohGiuga

/-!
# Shared helpers for Agoh–Giuga numbers

Elementary modular power-sum characterizations of weak and strong Giuga numbers:
1. Reduction of `∑ i ∈ Ioo 0 n, i ^ e` modulo a prime `p ∣ n` via periodicity and primitive roots.
2. Equivalence of weak Giuga numbers with `∀ p ∈ n.primeFactors, p ∣ n / p - 1` and with
   `∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n ∈ ℕ`.
3. Equivalence of strong Giuga numbers with being both Carmichael and weak Giuga.
-/

open scoped Nat
open AgohGiuga

namespace OpenProofs.Lib.AgohGiugaHelpers

lemma composite_two_le {n : ℕ} (hn : n.Composite) : 2 ≤ n := by
  have h1 : 1 < n := hn.1
  omega

lemma sum_range_mul_zmod (p k e : ℕ) :
    ∑ i ∈ Finset.range (k * p), (i : ZMod p) ^ e =
      (k : ZMod p) * ∑ j ∈ Finset.range p, (j : ZMod p) ^ e := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift :
        ∑ j ∈ Finset.range p, ((m * p + j : ℕ) : ZMod p) ^ e =
          ∑ j ∈ Finset.range p, (j : ZMod p) ^ e := by
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rw [hshift, Nat.cast_succ, add_mul, one_mul]

lemma sum_Ioo_eq_sum_range_zmod {n e p : ℕ} (he : 1 ≤ e) :
    ∑ i ∈ Finset.Ioo 0 n, (i : ZMod p) ^ e = ∑ i ∈ Finset.range n, (i : ZMod p) ^ e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hIoo : Finset.Ioo 0 n = (Finset.range n).erase 0 := by
      ext i
      simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_range]
      omega
    rw [hIoo, ← Finset.add_sum_erase (Finset.range n) (fun i => (i : ZMod p) ^ e)
      (Finset.mem_range.mpr hn)]
    have h0 : ((0 : ℕ) : ZMod p) ^ e = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega)]
    rw [h0, zero_add]

lemma sum_range_eq_sum_univ_zmod {p e : ℕ} [NeZero p] :
    ∑ j ∈ Finset.range p, (j : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [← Fin.sum_univ_eq_sum_range (fun j => (j : ZMod (m + 1)) ^ e) (m + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let x : ZMod (m + 1) := i
    have hx : ((ZMod.val x : ℕ) : ZMod (m + 1)) = x := ZMod.natCast_zmod_val x
    exact congrArg (· ^ e) hx

lemma sum_pow_zmod_of_dvd {p e : ℕ} [NeZero p] (hp : p.Prime) (he : 1 ≤ e) (hdvd : p - 1 ∣ e) :
    ∑ x : ZMod p, x ^ e = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hdvd
  have h0 : (0 : ZMod p) ^ ((p - 1) * k) = 0 := zero_pow (by omega)
  rw [← Finset.add_sum_erase Finset.univ (fun x : ZMod p => x ^ ((p - 1) * k)) (Finset.mem_univ 0),
    h0, zero_add]
  have hones : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * k) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
  rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma sum_pow_zmod_of_not_dvd {p e : ℕ} [NeZero p] (hp : p.Prime) (hndvd : ¬ (p - 1 ∣ e)) :
    ∑ x : ZMod p, x ^ e = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  have hge_ne : (g : ZMod p) ^ e ≠ 1 := by
    intro h1
    apply hndvd
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa using h1
  let S : ZMod p := ∑ x : ZMod p, x ^ e
  have hmul : (g : ZMod p) ^ e * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hre :
        ∑ x : ZMod p, (g : ZMod p) ^ e * x ^ e = ∑ x : ZMod p, ((g : ZMod p) * x) ^ e :=
      Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
    rw [hre]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun _ => rfl
  have hsub : ((g : ZMod p) ^ e - 1) * S = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hge_ne)

lemma sum_Ioo_zmod_eq {n e p : ℕ} [NeZero p] (he : 1 ≤ e) (hpn : p ∣ n) :
    ∑ i ∈ Finset.Ioo 0 n, (i : ZMod p) ^ e =
      ((n / p : ℕ) : ZMod p) * ∑ x : ZMod p, x ^ e := by
  rw [sum_Ioo_eq_sum_range_zmod he]
  have hnp : n / p * p = n := Nat.div_mul_cancel hpn
  conv_lhs => rw [← hnp]
  rw [sum_range_mul_zmod, sum_range_eq_sum_univ_zmod]

lemma dvd_and_pred_of_dvd_one_add_sum {n e p : ℕ} (hn : 0 < n) (he : 1 ≤ e)
    (hp : p.Prime) (hpn : p ∣ n) (hdvd : n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ e) :
    (p - 1 ∣ e) ∧ p ∣ (n / p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ e := hpn.trans hdvd
  have hz : ((1 + ∑ i ∈ Finset.Ioo 0 n, i ^ e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd
  push_cast at hz
  rw [sum_Ioo_zmod_eq he hpn] at hz
  have hpm1 : p - 1 ∣ e := by
    by_contra hndvd
    rw [sum_pow_zmod_of_not_dvd hp hndvd, mul_zero, add_zero] at hz
    exact one_ne_zero hz
  refine ⟨hpm1, ?_⟩
  rw [sum_pow_zmod_of_dvd hp he hpm1, mul_neg_one] at hz
  have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hz2 : ((n / p - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hdiv_pos, Nat.cast_one]
    linear_combination -hz
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz2

lemma squarefree_of_prime_dvd_div_sub_one {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨k, hk⟩
  have hpn : p ∣ n := ⟨p * k, by rw [hk]; ring⟩
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  have h1 : p ∣ (n / p - 1) := h p hp_mem
  have hdiv_eq : n / p = p * k := by
    have : n = p * (p * k) := by rw [hk]; ring
    rw [this, Nat.mul_div_right _ hp.pos]
  have h2 : p ∣ n / p := ⟨k, hdiv_eq⟩
  have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have h3 : p ∣ 1 := by
    have hsub : n / p - (n / p - 1) = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub h2 h1
  exact hp.not_dvd_one h3

lemma finset_prod_nat_dvd_of_coprime {s : Finset ℕ} {m : ℕ}
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ s, p ∣ m) :
    ∏ p ∈ s, p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_dvd : a ∣ m := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : ∏ p ∈ t, p ∣ m := ih
      (hcop.mono (Finset.subset_insert a t))
      (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have ha_cop : a.Coprime (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hp) (fun h => hat (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

lemma prod_primeFactors_dvd {n m : ℕ} (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hprod]
  refine finset_prod_nat_dvd_of_coprime ?_ h
  intro p hp q hq hpq
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq

lemma dvd_one_add_sum_of_prime_conds {n e : ℕ} (hn : 0 < n) (he : 1 ≤ e)
    (h1 : ∀ p ∈ n.primeFactors, p - 1 ∣ e)
    (h2 : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) :
    n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ e := by
  have hsq : Squarefree n := squarefree_of_prime_dvd_div_sub_one hn h2
  refine prod_primeFactors_dvd hsq fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [sum_Ioo_zmod_eq he hpn, sum_pow_zmod_of_dvd hp_prime he (h1 p hp), mul_neg_one]
  have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp_prime.pos
  have hsub0 : ((n / p - 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (h2 p hp)
  rw [Nat.cast_sub hdiv_pos, Nat.cast_one] at hsub0
  linear_combination -hsub0

theorem weakGiuga_iff_prime_dvd {n : ℕ} (hn : n.Composite) :
    IsWeakGiuga n ↔ ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) := by
  have hn2 : 2 ≤ n := composite_two_le hn
  have hphi_pos : 1 ≤ φ n := Nat.totient_pos.mpr (by omega)
  constructor
  · rintro ⟨_, hdvd⟩ p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    exact (dvd_and_pred_of_dvd_one_add_sum (by omega) hphi_pos hp_prime hpn hdvd).2
  · intro h
    refine ⟨hn, dvd_one_add_sum_of_prime_conds (by omega) hphi_pos ?_ h⟩
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rw [← Nat.totient_prime hp_prime]
    exact Nat.totient_dvd_of_dvd hpn

theorem prime_dvd_iff_sum_primeFactors {n : ℕ} (hn : n.Composite) :
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) ↔
      ∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m := by
  have hn2 : 2 ≤ n := composite_two_le hn
  have hn_pos : 0 < n := by omega
  have hnQ : (n : ℚ) ≠ 0 := by positivity
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hsum_ge1 : 1 ≤ ∑ p ∈ n.primeFactors, n / p := by
    obtain ⟨p, hp⟩ := hpf_ne
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have h1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp_prime.pos
    exact h1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have hmulQ :
      (∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n) * (n : ℚ) =
        ((∑ p ∈ n.primeFactors, n / p - 1 : ℕ) : ℚ) := by
    rw [sub_mul, Finset.sum_mul, one_div_mul_cancel hnQ, Nat.cast_sub hsum_ge1, Nat.cast_one,
      Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    rw [Nat.cast_div hpn hpQ]
    ring
  have hrat_iff :
      (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔
        n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hQ : ((∑ p ∈ n.primeFactors, n / p - 1 : ℕ) : ℚ) = ((n * m : ℕ) : ℚ) := by
        rw [← hmulQ, hm, Nat.cast_mul, mul_comm]
      exact_mod_cast hQ
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply mul_right_cancel₀ hnQ
      rw [hmulQ, hm, Nat.cast_mul, mul_comm]
  rw [hrat_iff]
  have hother_dvd : ∀ p ∈ n.primeFactors, p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
    intro p hp
    refine Finset.dvd_sum fun q hq => ?_
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hqn := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr (Ne.symm hqp)
    have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    obtain ⟨k, hk⟩ := hpq_dvd
    refine ⟨k, ?_⟩
    have : n = q * (p * k) := by rw [hk]; ring
    rw [this, Nat.mul_div_right _ hq_prime.pos]
  constructor
  · intro h
    have hsq := squarefree_of_prime_dvd_div_sub_one hn_pos h
    refine prod_primeFactors_dvd hsq fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp_prime.pos
    have hsplit : (∑ q ∈ n.primeFactors, n / q) - 1 =
        (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      have hadd := Finset.add_sum_erase n.primeFactors (fun q => n / q) hp
      omega
    rw [hsplit]
    exact dvd_add (h p hp) (hother_dvd p hp)
  · intro hdvd p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp_prime.pos
    have hsplit : (∑ q ∈ n.primeFactors, n / q) - 1 =
        (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      have hadd := Finset.add_sum_erase n.primeFactors (fun q => n / q) hp
      omega
    have hpdvd : p ∣ (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      rw [← hsplit]
      exact hpn.trans hdvd
    exact (Nat.dvd_add_left (hother_dvd p hp)).mp hpdvd

theorem strongGiuga_iff {a : ℕ} (ha : a.Composite) :
    IsStrongGiuga a ↔
      IsCarmichael a ∧ ∃ n : ℕ, ∑ p ∈ a.primeFactors, (1 / p : ℚ) - 1 / a = n := by
  have ha2 : 2 ≤ a := composite_two_le ha
  rw [← prime_dvd_iff_sum_primeFactors ha, korselts_criterion a ha]
  constructor
  · rintro ⟨_, hdvd⟩
    have hboth : ∀ p ∈ a.primeFactors, (p - 1 ∣ a - 1) ∧ p ∣ (a / p - 1) := by
      intro p hp
      exact dvd_and_pred_of_dvd_one_add_sum (by omega) (by omega)
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hdvd
    refine ⟨⟨squarefree_of_prime_dvd_div_sub_one (by omega) (fun p hp => (hboth p hp).2), ?_⟩,
      fun p hp => (hboth p hp).2⟩
    intro p hp hpa
    exact (hboth p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)).1
  · rintro ⟨⟨_, hcarm⟩, hweak⟩
    refine ⟨ha, dvd_one_add_sum_of_prime_conds (by omega) (by omega) ?_ hweak⟩
    intro p hp
    exact hcarm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

end OpenProofs.Lib.AgohGiugaHelpers
