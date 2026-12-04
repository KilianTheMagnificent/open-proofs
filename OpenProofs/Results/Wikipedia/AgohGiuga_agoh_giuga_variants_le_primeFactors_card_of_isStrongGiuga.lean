import FormalConjectures.Wikipedia.AgohGiuga

/-!
# `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga`

Upstream: `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga` (category research solved), `FormalConjectures/Wikipedia/AgohGiuga.lean` line 223.
Proof idea: for a strong Giuga number `n` and a prime `p ∣ n`, reducing the defining sum mod `p`
shows `p - 1 ∣ n - 1` and `n / p ≡ 1 (mod p)`. Thus `n` is squarefree, `2 ∤ n` (otherwise `2 ∣ q - 1`
for another prime factor `q ∣ n`), and `n + 1 ≤ ∑_{p ∣ n} n / p`, i.e., `∑_{p ∣ n} 1 / p > 1`.
Since `2 ∤ n`, the prime factors of `n` are odd primes `≥ 3`, and the sum of reciprocals of the
first 8 odd primes `3, 5, 7, 11, 13, 17, 19, 23` is `< 1`, so `n` must have at least 9 prime factors.
-/

open scoped Nat
open AgohGiuga

namespace OpenProofs.AgohGiuga

lemma lpf_sum_range_zmod (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    ∑ i ∈ Finset.range p, ((i : ZMod p)) ^ k = if p - 1 ∣ k then -1 else 0 := by
  have h3 : ∑ i ∈ Finset.range p, ((i : ZMod p)) ^ k = ∑ x : ZMod p, x ^ k := by
    refine Finset.sum_bij (fun (i : ℕ) _ => ((i : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_range] at ha hb
      rw [ZMod.natCast_eq_natCast_iff'] at hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro a _; rfl
  rw [h3]
  classical
  let emb : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hemb : Finset.univ.map emb = Finset.univ \ {0} := by
    ext x
    simp only [emb, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_sdiff, Finset.mem_singleton]
    exact isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
          zero_pow hk, add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ k) := by simp [emb, ← hemb, Finset.univ.sum_map emb]
    _ = if p - 1 ∣ k then -1 else 0 := by
        rw [FiniteField.sum_pow_units (ZMod p) k, ZMod.card]

lemma lpf_sum_zmod (n p : ℕ) [Fact p.Prime] (hpn : p ∣ n) (hn : 2 ≤ n) :
    ((∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1) : ℕ) : ZMod p) =
      ((n / p : ℕ) : ZMod p) * (if p - 1 ∣ n - 1 then -1 else 0) := by
  push_cast
  have hk : n - 1 ≠ 0 := by omega
  have h1 : ∑ i ∈ Finset.Ioo 0 n, ((i : ZMod p)) ^ (n - 1) =
      ∑ i ∈ Finset.range n, ((i : ZMod p)) ^ (n - 1) := by
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_Ioo, Finset.mem_range] at hx ⊢
      omega
    · intro x hx hnx
      simp only [Finset.mem_Ioo, Finset.mem_range, not_and, not_lt] at hx hnx
      have : x = 0 := by omega
      subst this
      simp [zero_pow hk]
  rw [h1]
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ := hpn
  have h2 : ∀ (k m : ℕ), ∑ i ∈ Finset.range (p * m), ((i : ZMod p)) ^ k =
      (m : ZMod p) * ∑ i ∈ Finset.range p, ((i : ZMod p)) ^ k := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      push_cast
      simp only [ZMod.natCast_self, zero_mul, zero_add]
      ring
  rw [h2, lpf_sum_range_zmod p hk, Nat.mul_div_cancel_left m hp0]

lemma lpf_prime_facts {n p : ℕ} (hG : IsStrongGiuga n) (hp : p.Prime) (hpn : p ∣ n) :
    p - 1 ∣ n - 1 ∧ ((n / p : ℕ) : ZMod p) = 1 := by
  have := Fact.mk hp
  obtain ⟨⟨hn1, _⟩, hdvd⟩ := hG
  have h0 : ((1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hpn.trans hdvd)
  rw [Nat.cast_add, lpf_sum_zmod n p hpn (by omega), Nat.cast_one] at h0
  split_ifs at h0 with h
  · exact ⟨h, by linear_combination -h0⟩
  · simp at h0

lemma lpf_not_dvd_sub_one {n p q : ℕ} (hG : IsStrongGiuga n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p ∣ n) (hqn : q ∣ n) : ¬ p ∣ q - 1 := by
  intro h
  have hn : 1 ≤ n := by have := hG.1.1; omega
  have h2 : p ∣ n - 1 := h.trans (lpf_prime_facts hG hq hqn).1
  have h3 : p ∣ n - (n - 1) := Nat.dvd_sub hpn h2
  rw [show n - (n - 1) = 1 by omega] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

lemma lpf_squarefree {n : ℕ} (hG : IsStrongGiuga n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp' : p.Prime := hp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have h := (lpf_prime_facts hG hp' hpn).2
  have hdiv : p ∣ n / p := by
    obtain ⟨k, hk⟩ := hpp
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp'.pos]
    exact dvd_mul_right _ _
  have := Fact.mk hp'
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdiv] at h
  exact zero_ne_one h

lemma lpf_sum_gt {n : ℕ} (hG : IsStrongGiuga n) : n + 1 ≤ ∑ p ∈ n.primeFactors, n / p := by
  have hsq := lpf_squarefree hG
  have hn1 : 1 < n := hG.1.1
  have hnp : ¬ n.Prime := hG.1.2
  have hA : 2 ≤ ∑ p ∈ n.primeFactors, n / p := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
    have h1 : n / p ≤ ∑ p ∈ n.primeFactors, n / p :=
      Finset.single_le_sum (f := fun p => n / p) (fun _ _ => Nat.zero_le _) hmem
    obtain ⟨k, hk⟩ := hpn
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k
        · omega
        · rw [hk, mul_one] at hnp; exact absurd hp hnp
      · exact h
    have : n / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
    omega
  have key : ∀ q ∈ n.primeFactors, q ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have := Fact.mk hqp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), sub_eq_zero, Nat.cast_one,
      Nat.cast_sum, Finset.sum_eq_single q]
    · exact (lpf_prime_facts hG hqp (Nat.dvd_of_mem_primeFactors hq)).2
    · intro p hp hpq
      rw [ZMod.natCast_eq_zero_iff]
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hqn : q ∣ p * (n / p) := by
        rw [Nat.mul_div_cancel' hpd]; exact Nat.dvd_of_mem_primeFactors hq
      rcases (Nat.Prime.dvd_mul hqp).mp hqn with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp h).symm hpq
      · exact h
    · intro h; exact absurd hq h
  have hdvd : n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) key
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma lpf_two_not_dvd {n : ℕ} (hG : IsStrongGiuga n) : ¬ 2 ∣ n := by
  intro ⟨k, hk⟩
  have hsq := lpf_squarefree hG
  have hn1 : 1 < n := hG.1.1
  have hnp : ¬ n.Prime := hG.1.2
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnp (by rw [hk, mul_one]; exact Nat.prime_two)
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqn : q ∣ n := by rw [hk]; exact dvd_mul_of_dvd_right hqk 2
  have hq2 : q ≠ 2 := by
    rintro rfl
    apply Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
    obtain ⟨m, rfl⟩ := hqk
    exact ⟨m, by rw [hk, mul_assoc]⟩
  have h2q : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq2
    · have := hq.two_le
      omega
  exact lpf_not_dvd_sub_one hG Nat.prime_two hq ⟨k, hk⟩ hqn h2q

def lpfWt (p : ℕ) : ℕ := (10000 + p - 1) / p
def lpfEx (p : ℕ) : ℕ := lpfWt p - 435
def lpfOddPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}

lemma lpfWt_spec {p : ℕ} (hp : 0 < p) : 10000 ≤ p * (435 + lpfEx p) := by
  have h1 := Nat.div_add_mod (10000 + p - 1) p
  have h2 := Nat.mod_lt (10000 + p - 1) hp
  have h3 : 10000 ≤ p * lpfWt p := by unfold lpfWt; omega
  have h4 : lpfWt p ≤ 435 + lpfEx p := by unfold lpfEx; omega
  exact h3.trans (Nat.mul_le_mul_left p h4)

lemma lpfEx_eq_zero_of_ge {p : ℕ} (hp : 23 ≤ p) : lpfEx p = 0 := by
  unfold lpfEx lpfWt
  have : (10000 + p - 1) / p < 436 := Nat.div_lt_of_lt_mul (by omega)
  omega

lemma lpf_mem_oddPrimes {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hplt : p < 23) :
    p ∈ lpfOddPrimes := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  interval_cases p <;> revert hp <;> decide

theorem agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga
    (a : ℕ) (ha : IsStrongGiuga a) : 9 ≤ a.primeFactors.card := by
  classical
  have hA := lpf_sum_gt ha
  have h2nd := lpf_two_not_dvd ha
  set S := a.primeFactors
  have hex_sum : ∑ p ∈ S, lpfEx p ≤ 6514 := by
    have h1 : ∑ p ∈ S, lpfEx p = ∑ p ∈ S.filter (· < 23), lpfEx p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hpS hpF
      simp only [Finset.mem_filter, not_and, not_lt] at hpF
      exact lpfEx_eq_zero_of_ge (hpF hpS)
    have hsub : S.filter (· < 23) ⊆ lpfOddPrimes := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hpP := Nat.prime_of_mem_primeFactors hp.1
      have hpD := Nat.dvd_of_mem_primeFactors hp.1
      have hp2 : p ≠ 2 := by rintro rfl; exact h2nd hpD
      exact lpf_mem_oddPrimes hpP hp2 hp.2
    have h2 : ∑ p ∈ S.filter (· < 23), lpfEx p ≤ ∑ p ∈ lpfOddPrimes, lpfEx p :=
      Finset.sum_le_sum_of_subset hsub
    have h3 : ∑ p ∈ lpfOddPrimes, lpfEx p = 6514 := by decide
    omega
  have hbound : 10000 * ∑ p ∈ S, a / p ≤ a * (435 * S.card + ∑ p ∈ S, lpfEx p) := by
    calc 10000 * ∑ p ∈ S, a / p = ∑ p ∈ S, 10000 * (a / p) := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ S, a * (435 + lpfEx p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hp
        have hnk : a / p = k := by rw [hk, Nat.mul_div_cancel_left k hp0]
        have hw := lpfWt_spec hp0
        rw [hnk, hk]
        calc 10000 * k ≤ p * (435 + lpfEx p) * k := Nat.mul_le_mul_right k hw
          _ = p * k * (435 + lpfEx p) := by ring
      _ = a * ∑ p ∈ S, (435 + lpfEx p) := by rw [← Finset.mul_sum]
      _ = a * (435 * S.card + ∑ p ∈ S, lpfEx p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm S.card 435]
  have ha0 : 0 < a := by have := ha.1.1; omega
  have key : a * 10000 < a * (435 * S.card + 6514) := by
    calc a * 10000 < 10000 * (a + 1) := by omega
      _ ≤ 10000 * ∑ p ∈ S, a / p := Nat.mul_le_mul_left 10000 hA
      _ ≤ a * (435 * S.card + ∑ p ∈ S, lpfEx p) := hbound
      _ ≤ a * (435 * S.card + 6514) := Nat.mul_le_mul_left a (by omega)
  have := Nat.lt_of_mul_lt_mul_left key
  omega

end OpenProofs.AgohGiuga
