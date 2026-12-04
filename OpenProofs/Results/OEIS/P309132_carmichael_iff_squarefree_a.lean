import FormalConjectures.OEIS.«309132»

/-!
# `OeisA309132.carmichael_iff_squarefree_a`

Upstream: `OeisA309132.carmichael_iff_squarefree_a` (category research solved),
`FormalConjectures/OEIS/309132.lean` line 85.
Proof idea: For `n > 1`, write `B_{n-1} = u / v` in lowest terms so
`F(n) = (u * n + v) / n^2` and `a(n) = n^2 / gcd(|u * n + v|, n^2)`.
We prove Korselt's criterion for `n > 1`, characterizing Carmichael numbers as
composite numbers that are squarefree with `(p - 1) ∣ (n - 1)` for every prime `p ∣ n`.
When `n` is an even composite number, `n ≥ 4`, so `B_{n-1} = 0`, `a(n) = n^2` is
not squarefree, and Korselt's condition also fails. When `n` is an odd composite
number, `n - 1 = 2k > 0`, and the von Staudt–Clausen theorem gives that `v` is the
squarefree product of all primes `p` with `(p - 1) ∣ (n - 1)`. Comparing prime
valuations of `a(n) * gcd(|u * n + v|, n^2) = n^2` then shows that `a(n)` is
squarefree if and only if `n` is squarefree and `p ∣ v` (i.e. `(p - 1) ∣ (n - 1)`)
for every prime `p ∣ n`.
-/

open Rat Nat
open OeisA309132

namespace OpenProofs.OeisA309132

private lemma o309132_den_eq_of_eq_div_coprime {q : ℚ} {N : ℤ} {D : ℕ}
    (hD : D ≠ 0) (hq : q = (N : ℚ) / (D : ℚ)) (hcop : Nat.Coprime N.natAbs D) :
    q.den = D := by
  have hq' : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hmulQ : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    rwa [div_eq_div_iff hden_ne hD_ne] at hq'
  have hmulZ : q.num * (D : ℤ) = N * (q.den : ℤ) := by
    exact_mod_cast hmulQ
  have hmulN : q.num.natAbs * D = N.natAbs * q.den := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  have hd1 : q.den ∣ D := by
    have h : q.den ∣ q.num.natAbs * D := ⟨N.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left h
  have hd2 : D ∣ q.den := by
    have h : D ∣ N.natAbs * q.den := ⟨q.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left h
  exact Nat.dvd_antisymm hd1 hd2

private lemma o309132_a_eq_div_gcd {n : ℕ} (hn : n ≠ 0) :
    a n = (n * n) / Nat.gcd ((bernoulli (n - 1)).num * (n : ℤ) + ((bernoulli (n - 1)).den : ℤ)).natAbs (n * n) := by
  set B : ℚ := bernoulli (n - 1)
  set M : ℤ := B.num * (n : ℤ) + (B.den : ℤ)
  set F : ℚ := (B.num : ℚ) / (n : ℚ) + (B.den : ℚ) / ((n : ℚ) * (n : ℚ))
  have ha : a n = F.den := by
    delta a
    rw [if_neg hn]
  rw [ha]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hnn_pos : 0 < n * n := Nat.mul_pos hn_pos hn_pos
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hF : F = (M : ℚ) / ((n * n : ℕ) : ℚ) := by
    simp only [F, M]
    push_cast
    field_simp [hnQ]
  set g : ℕ := Nat.gcd M.natAbs (n * n)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hnn_pos
  have hgM : g ∣ M.natAbs := Nat.gcd_dvd_left M.natAbs (n * n)
  have hgD : g ∣ n * n := Nat.gcd_dvd_right M.natAbs (n * n)
  have hF' : (F.num : ℚ) / (F.den : ℚ) = (M : ℚ) / ((n * n : ℕ) : ℚ) := by
    rw [Rat.num_div_den, hF]
  have hmulQ : (F.num : ℚ) * ((n * n : ℕ) : ℚ) = (M : ℚ) * (F.den : ℚ) := by
    rwa [div_eq_div_iff (Nat.cast_ne_zero.mpr F.den_nz) (Nat.cast_ne_zero.mpr hnn_pos.ne')] at hF'
  have hmulZ : F.num * ((n * n : ℕ) : ℤ) = M * (F.den : ℤ) := by
    exact_mod_cast hmulQ
  have hmulN : F.num.natAbs * (n * n) = M.natAbs * F.den := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  have hmul_div : F.num.natAbs * ((n * n) / g) = (M.natAbs / g) * F.den := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc
      F.num.natAbs * ((n * n) / g) * g = F.num.natAbs * (((n * n) / g) * g) := by ring
      _ = F.num.natAbs * (n * n) := by rw [Nat.div_mul_cancel hgD]
      _ = M.natAbs * F.den := hmulN
      _ = ((M.natAbs / g) * g) * F.den := by rw [Nat.div_mul_cancel hgM]
      _ = (M.natAbs / g) * F.den * g := by ring
  have hcop : Nat.Coprime (M.natAbs / g) ((n * n) / g) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_div hgM hgD, Nat.div_self hg_pos]
  have hd1 : F.den ∣ (n * n) / g := by
    have h : F.den ∣ F.num.natAbs * ((n * n) / g) := ⟨M.natAbs / g, by linarith⟩
    exact F.reduced.symm.dvd_of_dvd_mul_left h
  have hd2 : (n * n) / g ∣ F.den := by
    have h : (n * n) / g ∣ (M.natAbs / g) * F.den := ⟨F.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left h
  exact Nat.dvd_antisymm hd1 hd2

private lemma o309132_bernoulli_even_den (k : ℕ) :
    (bernoulli (2 * k)).den =
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k), p := by
  set S : Finset ℕ := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  set P : ℕ := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hP_ne : P ≠ 0 := hP_pos.ne'
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set N : ℤ := z * (P : ℤ) - ∑ p ∈ S, ((P / p : ℕ) : ℤ)
  have hB : bernoulli (2 * k) = (N : ℚ) / (P : ℚ) := by
    have hPQ : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP_ne
    rw [eq_div_iff hPQ]
    have hsum : (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) * (P : ℚ) = ∑ p ∈ S, ((P / p : ℕ) : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_dvd : p ∣ P := Finset.dvd_prod_of_mem _ hp
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero
      rw [one_div_mul_eq_div, Nat.cast_div hp_dvd hpQ]
    have hN : (N : ℚ) = (z : ℚ) * (P : ℚ) - ∑ p ∈ S, ((P / p : ℕ) : ℚ) := by
      simp only [N]
      push_cast
      rfl
    have hsub : bernoulli (2 * k) = (z : ℚ) - ∑ p ∈ S, (1 : ℚ) / (p : ℚ) := by
      linarith
    rw [hsub, sub_mul, hsum, hN]
  have hcop : Nat.Coprime N.natAbs P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqN : q ∣ N.natAbs := hqg.trans (Nat.gcd_dvd_left N.natAbs P)
    have hqP : q ∣ P := hqg.trans (Nat.gcd_dvd_right N.natAbs P)
    have hqS : q ∈ S := by
      obtain ⟨p, hpS, hqp⟩ := (hq_prime.prime.dvd_finsetProd_iff id).mp hqP
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime (hS_prime p hpS)).mp hqp
      rwa [heq]
    have hqN_Z : (q : ℤ) ∣ N := Int.natCast_dvd.mpr hqN
    have hqP_Z : (q : ℤ) ∣ z * (P : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqP) z
    have hq_erase : (q : ℤ) ∣ ∑ p ∈ S.erase q, ((P / p : ℕ) : ℤ) := by
      refine Finset.dvd_sum fun p hp => ?_
      have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
      have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem _ hpS
      have hq_not_dvd_p : ¬ (q ∣ p) := by
        intro h
        exact hp_ne ((Nat.prime_dvd_prime_iff_eq hq_prime (hS_prime p hpS)).mp h).symm
      have hq_dvd_div : q ∣ P / p := by
        have h : q ∣ p * (P / p) := by rwa [Nat.mul_div_cancel' hp_dvd_P]
        exact (hq_prime.dvd_mul.mp h).resolve_left hq_not_dvd_p
      exact Int.natCast_dvd_natCast.mpr hq_dvd_div
    have hsplit : ∑ p ∈ S, ((P / p : ℕ) : ℤ) =
        ((P / q : ℕ) : ℤ) + ∑ p ∈ S.erase q, ((P / p : ℕ) : ℤ) :=
      (Finset.add_sum_erase S (fun p => ((P / p : ℕ) : ℤ)) hqS).symm
    have hq_div_Z : (q : ℤ) ∣ ((P / q : ℕ) : ℤ) := by
      have hEq : ((P / q : ℕ) : ℤ) = z * (P : ℤ) - N - ∑ p ∈ S.erase q, ((P / p : ℕ) : ℤ) := by
        simp only [N, hsplit]
        ring
      rw [hEq]
      exact dvd_sub (dvd_sub hqP_Z hqN_Z) hq_erase
    have hq_div : q ∣ P / q := Int.natCast_dvd_natCast.mp hq_div_Z
    have hP_split : P = q * ∏ p ∈ S.erase q, p := (Finset.mul_prod_erase S id hqS).symm
    have hdiv_eq : P / q = ∏ p ∈ S.erase q, p := by
      rw [hP_split, Nat.mul_div_right _ hq_prime.pos]
    rw [hdiv_eq] at hq_div
    obtain ⟨p, hp_er, hqp⟩ := (hq_prime.prime.dvd_finsetProd_iff id).mp hq_div
    have heq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq_prime (hS_prime p (Finset.mem_of_mem_erase hp_er))).mp hqp
    exact (Finset.mem_erase.mp hp_er).1 heq.symm
  exact o309132_den_eq_of_eq_div_coprime hP_ne hB hcop

private lemma o309132_bernoulli_even_den_props {k : ℕ} (hk : 0 < k) :
    Squarefree (bernoulli (2 * k)).den ∧
      ∀ p : ℕ, p.Prime → (p ∣ (bernoulli (2 * k)).den ↔ (p - 1) ∣ 2 * k) := by
  rw [o309132_bernoulli_even_den k]
  set S : Finset ℕ := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  constructor
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq_dvd : q ∣ ∏ p ∈ S, p := (dvd_mul_right q q).trans hqq
    obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hq_dvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS_prime p hpS)).mp hqp
    have hqS : q ∈ S := heq ▸ hpS
    have hP_split : ∏ r ∈ S, r = q * ∏ r ∈ S.erase q, r := (Finset.mul_prod_erase S id hqS).symm
    rw [hP_split] at hqq
    have hq_dvd_rest : q ∣ ∏ r ∈ S.erase q, r :=
      (Nat.mul_dvd_mul_iff_left hq.pos).mp hqq
    obtain ⟨r, hr_er, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hq_dvd_rest
    have hreq : q = r :=
      (Nat.prime_dvd_prime_iff_eq hq (hS_prime r (Finset.mem_of_mem_erase hr_er))).mp hqr
    exact (Finset.mem_erase.mp hr_er).1 hreq.symm
  · intro p hp
    constructor
    · intro hp_dvd
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_dvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)).mp hpq
      rw [heq]
      exact (Finset.mem_filter.mp hqS).2.2
    · intro hdvd
      have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hdvd⟩
      exact Finset.dvd_prod_of_mem _ hpS

private lemma o309132_finset_prod_dvd {s : Finset ℕ} {m : ℕ}
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha : a ∣ m := hdvd a (Finset.mem_insert_self a t)
    have ht : (∏ p ∈ t, p) ∣ m := ih
      (hcop.mono (Finset.subset_insert a t))
      (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have ha_cop : a.Coprime (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hp) (fun h => hat (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha ht

private lemma o309132_korselt {n : ℕ} (hn : 1 < n) :
    (∀ b : ℕ, Nat.gcd b n = 1 → b ^ (n - 1) ≡ 1 [MOD n]) ↔
      Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) := by
  constructor
  · intro hfermat
    have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp ⟨k, hk⟩
      have hpk_pos : 0 < p * k := by
        by_contra h0
        have hpk0 : p * k = 0 := by omega
        have hn0 : n = 0 := by rw [hk]; nlinarith
        omega
      let b : ℕ := p * k + 1
      have hcop_pk : Nat.Coprime b (p * k) := by
        dsimp [b]
        exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p * k)))
      have hcop_p : Nat.Coprime b p := hcop_pk.coprime_dvd_right (dvd_mul_right p k)
      have hcop_n : Nat.gcd b n = 1 := by
        have hc : Nat.Coprime b (p * (p * k)) := hcop_p.mul_right hcop_pk
        have hn_eq : n = p * (p * k) := by rw [hk]; ring
        rw [hn_eq]
        exact hc
      have hmod : b ^ (n - 1) ≡ 1 [MOD n] := hfermat b hcop_n
      have hb_ge : 1 ≤ b ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
      have hdvd_n : n ∣ b ^ (n - 1) - 1 := (Nat.modEq_iff_dvd' hb_ge).mp hmod.symm
      have hgeom : (∑ i ∈ Finset.range (n - 1), b ^ i) * (p * k) = b ^ (n - 1) - 1 :=
        geom_sum_mul_of_one_le (show 1 ≤ b by omega) (n - 1)
      have hp_dvd_sum : p ∣ ∑ i ∈ Finset.range (n - 1), b ^ i := by
        have hn_eq : n = p * (p * k) := by rw [hk]; ring
        rw [← hgeom] at hdvd_n
        have hdvd_n' : p * (p * k) ∣ (∑ i ∈ Finset.range (n - 1), b ^ i) * (p * k) :=
          hn_eq ▸ hdvd_n
        exact (Nat.mul_dvd_mul_iff_right hpk_pos).mp hdvd_n'
      have hz : ((∑ i ∈ Finset.range (n - 1), b ^ i : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_sum
      have hb_mod : (b : ZMod p) = 1 := by
        dsimp [b]
        push_cast
        rw [ZMod.natCast_self, zero_mul, zero_add]
      have hsum_mod : ((∑ i ∈ Finset.range (n - 1), b ^ i : ℕ) : ZMod p) = ((n - 1 : ℕ) : ZMod p) := by
        push_cast
        simp [hb_mod]
      rw [hsum_mod] at hz
      have hp_dvd_nm1 : p ∣ n - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hp_dvd_n : p ∣ n := ⟨p * k, by rw [hk]; ring⟩
      have hp_dvd_one : p ∣ 1 := by
        have hsub : n - (n - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hp_dvd_n hp_dvd_nm1
      exact hp.not_dvd_one hp_dvd_one
    refine ⟨hsq, fun p hp hpn => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := hpn
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      omega
    have hcop_pk : Nat.Coprime p k := by
      rw [hp.coprime_iff_not_dvd]
      intro hpk
      obtain ⟨m, hm⟩ := hpk
      have hpp : p * p ∣ n := ⟨m, by rw [hk, hm]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp hpp
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let e : ZMod (p * k) ≃+* ZMod p × ZMod k := ZMod.chineseRemainder hcop_pk
    let s : ZMod (p * k) := e.symm ((g : ZMod p), (1 : ZMod k))
    have : NeZero (p * k) := ⟨by rw [← hk]; omega⟩
    have hs_unit : IsUnit s := by
      have hu : IsUnit ((g : ZMod p), (1 : ZMod k)) :=
        Prod.isUnit_iff.mpr ⟨g.isUnit, isUnit_one⟩
      exact hu.map e.symm.toMonoidHom
    let b : ℕ := s.val
    have hb_cast : (b : ZMod (p * k)) = s := ZMod.natCast_zmod_val s
    have hgcd : Nat.gcd b n = 1 := by
      rw [hk]
      exact (ZMod.isUnit_iff_coprime b (p * k)).mp (hb_cast.symm ▸ hs_unit)
    have hmod : b ^ (n - 1) ≡ 1 [MOD n] := hfermat b hgcd
    have hmod_zmod : ((b ^ (n - 1) : ℕ) : ZMod (p * k)) = ((1 : ℕ) : ZMod (p * k)) := by
      rw [← hk]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hs_pow : s ^ (n - 1) = 1 := by
      rw [← hb_cast]
      simpa using hmod_zmod
    have hg_pow_val : (g : ZMod p) ^ (n - 1) = 1 := by
      have h := congrArg (fun x => (e x).1) hs_pow
      simpa [s, map_pow, map_one] using h
    have hg_pow : g ^ (n - 1) = 1 := by
      apply Units.ext
      simpa using hg_pow_val
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, ZMod.card]
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hg_pow
  · rintro ⟨hsq, hpm1⟩ b hgcd
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, Nat.gcd_zero_left] at hgcd
      omega
    have hb_ge : 1 ≤ b ^ (n - 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hb_ne)
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hb_ge]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine o309132_finset_prod_dvd ?_ ?_
    · intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hp_prime⟩
      have hcop_bp : Nat.Coprime b p :=
        Nat.Coprime.coprime_dvd_right hpn hgcd
      have hb_nz : (b : ZMod p) ≠ 0 := by
        intro h0
        have hp_dvd_b : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
        exact hp_prime.not_dvd_one (hcop_bp ▸ Nat.dvd_gcd hp_dvd_b dvd_rfl)
      obtain ⟨q, hq⟩ := hpm1 p hp_prime hpn
      have hz : ((b ^ (n - 1) - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hb_ge, Nat.cast_pow, Nat.cast_one, hq, pow_mul,
          ZMod.pow_card_sub_one_eq_one hb_nz, one_pow, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private lemma o309132_squarefree_a_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    Squarefree (a n) ↔ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) := by
  obtain ⟨k, hk_eq⟩ := hodd
  have hk_pos : 0 < k := by omega
  have hnm1 : n - 1 = 2 * k := by omega
  have hn_ne : n ≠ 0 := by omega
  have hnn_ne : n * n ≠ 0 := mul_ne_zero hn_ne hn_ne
  set B : ℚ := bernoulli (n - 1)
  set u : ℤ := B.num
  set v : ℕ := B.den
  set M : ℤ := u * (n : ℤ) + (v : ℤ)
  set g : ℕ := Nat.gcd M.natAbs (n * n)
  have hv_props : Squarefree v ∧ ∀ p : ℕ, p.Prime → (p ∣ v ↔ (p - 1) ∣ (n - 1)) := by
    simpa [B, v, hnm1] using o309132_bernoulli_even_den_props hk_pos
  have ha_eq : a n = (n * n) / g := o309132_a_eq_div_gcd hn_ne
  have hg_dvd : g ∣ n * n := Nat.gcd_dvd_right M.natAbs (n * n)
  have hprod : a n * g = n * n := by
    rw [ha_eq]
    exact Nat.div_mul_cancel hg_dvd
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hnn_ne)).ne'
  have ha_ne : a n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hnn_ne hprod.symm
  have hfac_eq : ∀ p : ℕ, (a n).factorization p + g.factorization p = 2 * n.factorization p := by
    intro p
    have h1 : (a n * g).factorization p = (n * n).factorization p := congrArg (fun x => x.factorization p) hprod
    rw [Nat.factorization_mul ha_ne hg_ne, Nat.factorization_mul hn_ne hn_ne] at h1
    simp only [Finsupp.coe_add, Pi.add_apply] at h1
    omega
  constructor
  · intro hsq_a
    have hsq_a' : ∀ p : ℕ, p.Prime → ¬ (p * p ∣ a n) :=
      Nat.squarefree_iff_prime_squarefree.mp hsq_a
    have hkey : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ v ∧ ¬ (p * p ∣ n) := by
      intro p hp hpn
      have ha_le : (a n).factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (a n).factorization p := by omega
        have hpp : p ^ 2 ∣ a n := (hp.pow_dvd_iff_le_factorization ha_ne).mpr h2
        exact hsq_a' p hp (by simpa [sq] using hpp)
      have hn_ge1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn_ne).mp hpn
      constructor
      · by_contra hpv
        have hpg : ¬ (p ∣ g) := by
          intro hpg
          have hpM : (p : ℤ) ∣ M := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_left M.natAbs (n * n)))
          have hpun : (p : ℤ) ∣ u * (n : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) u
          have hpvZ : (p : ℤ) ∣ (v : ℤ) := by
            have hEq : (v : ℤ) = M - u * (n : ℤ) := by simp only [M]; ring
            rw [hEq]
            exact dvd_sub hpM hpun
          exact hpv (Int.natCast_dvd_natCast.mp hpvZ)
        have hg0 : g.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpg
        have hfe := hfac_eq p
        omega
      · intro hppn
        have hn_ge2 : 2 ≤ n.factorization p :=
          (hp.pow_dvd_iff_le_factorization hn_ne).mp (by simpa [sq] using hppn)
        have hg_le1 : g.factorization p ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ g.factorization p := by omega
          have hppg : p ^ 2 ∣ g := (hp.pow_dvd_iff_le_factorization hg_ne).mpr h2
          have hppM : ((p ^ 2 : ℕ) : ℤ) ∣ M :=
            Int.natCast_dvd.mpr (hppg.trans (Nat.gcd_dvd_left M.natAbs (n * n)))
          have hppun : ((p ^ 2 : ℕ) : ℤ) ∣ u * (n : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (by simpa [sq] using hppn)) u
          have hppvZ : ((p ^ 2 : ℕ) : ℤ) ∣ (v : ℤ) := by
            have hEq : (v : ℤ) = M - u * (n : ℤ) := by simp only [M]; ring
            rw [hEq]
            exact dvd_sub hppM hppun
          have hppv : p * p ∣ v := by
            have h := Int.natCast_dvd_natCast.mp hppvZ
            simpa [sq] using h
          exact (Nat.squarefree_iff_prime_squarefree.mp hv_props.1) p hp hppv
        have hfe := hfac_eq p
        omega
    refine ⟨?_, fun p hp hpn => (hv_props.2 p hp).mp (hkey p hp hpn).1⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hppn
    exact (hkey p hp ((dvd_mul_right p p).trans hppn)).2 hppn
  · rintro ⟨hsq_n, hpm1⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hppa
    have hpa : p ∣ a n := (dvd_mul_right p p).trans hppa
    have hpnn : p ∣ n * n := hpa.trans ⟨g, hprod.symm⟩
    have hpn : p ∣ n := (hp.dvd_mul.mp hpnn).elim id id
    have hn_le1 : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hppn : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn_ne).mpr h2
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq_n) p hp (by simpa [sq] using hppn)
    have hpv : p ∣ v := (hv_props.2 p hp).mpr (hpm1 p hp hpn)
    have hpM : (p : ℤ) ∣ M :=
      dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) u)
        (Int.natCast_dvd_natCast.mpr hpv)
    have hpg : p ∣ g := Nat.dvd_gcd (Int.natCast_dvd.mp hpM) hpnn
    have hg_ge1 : 1 ≤ g.factorization p := (hp.dvd_iff_one_le_factorization hg_ne).mp hpg
    have ha_ge2 : 2 ≤ (a n).factorization p :=
      (hp.pow_dvd_iff_le_factorization ha_ne).mp (by simpa [sq] using hppa)
    have hfe := hfac_eq p
    omega

theorem carmichael_iff_squarefree_a :
    ∀ (n : ℕ), (IsComposite n ∧ Squarefree (a n)) ↔ IsCarmichaelNumber n := by
  intro n
  by_cases hcomp : IsComposite n
  · have hn1 : 1 < n := hcomp.2
    have hnp : ¬ n.Prime := hcomp.1
    change (IsComposite n ∧ Squarefree (a n)) ↔
      (IsComposite n ∧ ∀ b : ℕ, Nat.gcd b n = 1 → b ^ (n - 1) ≡ 1 [MOD n])
    simp only [hcomp, true_and]
    rw [o309132_korselt hn1]
    rcases Nat.even_or_odd n with heven | hodd
    · constructor
      · intro hsq_a
        exfalso
        have hn_ne2 : n ≠ 2 := by
          intro h2
          exact hnp (h2 ▸ Nat.prime_two)
        obtain ⟨m, hm⟩ := heven
        have hn_ge4 : 4 ≤ n := by omega
        have hodd_nm1 : Odd (n - 1) := ⟨m - 1, by omega⟩
        have hB0 : bernoulli (n - 1) = 0 := bernoulli_eq_zero_of_odd hodd_nm1 (by omega)
        have ha_eq : a n = n * n := by
          rw [o309132_a_eq_div_gcd (by omega), hB0]
          simp
        rw [ha_eq] at hsq_a
        have hu : IsUnit n := hsq_a n dvd_rfl
        have hn_eq1 : n = 1 := Nat.isUnit_iff.mp hu
        omega
      · rintro ⟨hsq_n, hpm1⟩
        exfalso
        obtain ⟨m, hm⟩ := heven
        have hn_ne2 : n ≠ 2 := by
          intro h2
          exact hnp (h2 ▸ Nat.prime_two)
        have hm_gt1 : 1 < m := by omega
        obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        have hpn : p ∣ n := hpm.trans ⟨2, by omega⟩
        have hp_ne2 : p ≠ 2 := by
          intro h2
          subst h2
          have h4n : 2 * 2 ∣ n := by
            obtain ⟨r, hr⟩ := hpm
            exact ⟨r, by omega⟩
          exact (Nat.squarefree_iff_prime_squarefree.mp hsq_n) 2 Nat.prime_two h4n
        have h2_pm1 : 2 ∣ p - 1 := by
          obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp_ne2
          exact ⟨t, by omega⟩
        have h2_nm1 : 2 ∣ n - 1 := h2_pm1.trans (hpm1 p hp hpn)
        omega
    · exact o309132_squarefree_a_odd hn1 hodd
  · constructor
    · rintro ⟨h, _⟩
      exact absurd h hcomp
    · rintro ⟨h, _⟩
      exact absurd h hcomp

end OpenProofs.OeisA309132
