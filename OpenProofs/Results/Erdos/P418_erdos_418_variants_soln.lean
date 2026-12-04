import FormalConjectures.ErdosProblems.«418»

/-!
# `Erdos418.erdos_418.variants.soln`

Upstream: `Erdos418.erdos_418.variants.soln` (category research solved), `FormalConjectures/ErdosProblems/418.lean` line 130.
Proof idea: Following Browkin and Schinzel (1995), suppose `n - φ(n) = 2^(k+1) * 509203`.
Since `2^(k+1) * 509203` is positive and even while `n - φ(n)` is odd for odd `n > 1`, we have
`n = 2^b * u` with `b ≥ 1` and `u > 1` odd, giving `2^(b-1) * (2u - φ(u)) = 2^(k+1) * 509203`.
Writing `u = d * r` with `r` squarefree, `φ(u) = d * φ(r)`, and every prime factor of `d` dividing `r`,
primality of `q = 509203` forces `d = q` or `d = 1`.
If `d = q`, then `2r - φ(r)` is a power of `2` with `q ∣ r`, impossible because `q + 1 = 509204`
is not a power of `2` and any composite `r` gives `2r - φ(r) ≡ 2 (mod 4)` with `2r - φ(r) > 2`.
If `d = 1` and `r = p` is prime, then `p = 2^c * 509203 - 1` for some `c ≥ 1`, ruled out by Riesel's
covering system `{3, 5, 7, 13, 17, 241}` mod `24`.
If `d = 1` and `r` is composite, then `4 ∣ φ(r)` forces `2r - φ(r) = 2 * 509203 = 1018406`.
Modulo `3` this implies `3 ∤ r`; the two-prime case yields `(p₁ + 1)(p₂ + 1) = 8 * 127301` with
`127301` prime and `p₁, p₂ ≥ 5`, impossible; and for three or more primes, factoring out the largest
prime `p` leaves a strictly increasing sublist of primes in `[5, 449]` verified by a pruned kernel
`decide` check over `1154` prefixes.
-/

open scoped ArithmeticFunction.sigma
open Erdos418

namespace OpenProofs.Erdos418

private noncomputable def p418_allPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | k + 1, lo => p418_allPow2 P k lo && p418_allPow2 P k (lo + 2 ^ k)

private lemma p418_allPow2_sound (P : ℕ → Bool) :
    ∀ (k lo : ℕ), p418_allPow2 P k lo = true →
      ∀ x, lo ≤ x → x < lo + 2 ^ k → P x = true
  | 0, lo, h, x, hlo, hhi => by
    have hx : x = lo := by simp at hhi; omega
    subst hx
    exact h
  | k + 1, lo, h, x, hlo, hhi => by
    simp only [p418_allPow2, Bool.and_eq_true] at h
    by_cases hmid : x < lo + 2 ^ k
    · exact p418_allPow2_sound P k lo h.1 x hlo hmid
    · exact p418_allPow2_sound P k (lo + 2 ^ k) h.2 x (by omega) (by rw [pow_succ] at hhi; omega)

private lemma p418_prime_of_check {n k : ℕ} (hn : 2 ≤ n) (hB : n < 2 ^ k * 2 ^ k)
    (h : p418_allPow2 (fun d => d < 2 || n % d != 0) k 0 = true) : n.Prime := by
  by_contra hnp
  have hd_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd2 : 2 ≤ n.minFac := hd_prime.two_le
  have hd_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hd_lt : n.minFac < 2 ^ k := by
    by_contra hge
    have hge' : 2 ^ k ≤ n.minFac := by omega
    have : 2 ^ k * 2 ^ k ≤ n.minFac * n.minFac := Nat.mul_le_mul hge' hge'
    omega
  have hmem := p418_allPow2_sound (fun d => d < 2 || n % d != 0) k 0 h n.minFac (Nat.zero_le _)
    (by simpa using hd_lt)
  have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  simp [hdvd, show ¬ n.minFac < 2 by omega] at hmem

private lemma p418_prime_509203 : Nat.Prime 509203 :=
  p418_prime_of_check (k := 10) (by norm_num) (by norm_num) (by decide +kernel)

private lemma p418_prime_127301 : Nat.Prime 127301 :=
  p418_prime_of_check (k := 9) (by norm_num) (by norm_num) (by decide +kernel)

private lemma p418_coprime_509203_2 : Nat.Coprime 509203 2 := by norm_num

private lemma p418_coprime_2_127301 : Nat.Coprime 2 127301 := by norm_num

private lemma p418_pow_two_mod_periodic {d m : ℕ} (hd1 : 1 < d) (hm : 2 ^ m % d = 1) (c : ℕ) :
    2 ^ c % d = 2 ^ (c % m) % d := by
  have hdiv : c = m * (c / m) + c % m := (Nat.div_add_mod c m).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hm]
  simp [Nat.mod_eq_of_lt hd1]

private lemma p418_dvd_riesel_of_mod {d m r c : ℕ} (hd1 : 1 < d) (hm : 2 ^ m % d = 1)
    (hc : c % m = r) (hr : (2 ^ r * 509203) % d = 1) : d ∣ 2 ^ c * 509203 - 1 := by
  have hmod : (2 ^ c * 509203) % d = 1 := by
    rw [Nat.mul_mod, p418_pow_two_mod_periodic hd1 hm c, hc, ← Nat.mul_mod, hr]
  refine ⟨(2 ^ c * 509203) / d, ?_⟩
  have hdiv := Nat.div_add_mod (2 ^ c * 509203) d
  omega

private lemma p418_not_prime_of_proper_dvd {d p : ℕ} (hd1 : 1 < d) (hdp : d < p) (hdvd : d ∣ p) :
    ¬ p.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma p418_not_prime_riesel {c : ℕ} (hc : 1 ≤ c) : ¬ (2 ^ c * 509203 - 1).Prime := by
  have hpow : 2 ≤ 2 ^ c := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have hge : 1018405 ≤ 2 ^ c * 509203 - 1 := by omega
  by_cases h2 : c % 2 = 0
  · exact p418_not_prime_of_proper_dvd (d := 3) (by norm_num) (by omega)
      (p418_dvd_riesel_of_mod (m := 2) (r := 0) (by norm_num) (by norm_num) h2 (by norm_num))
  by_cases h4 : c % 4 = 1
  · exact p418_not_prime_of_proper_dvd (d := 5) (by norm_num) (by omega)
      (p418_dvd_riesel_of_mod (m := 4) (r := 1) (by norm_num) (by norm_num) h4 (by norm_num))
  by_cases h3 : c % 3 = 2
  · exact p418_not_prime_of_proper_dvd (d := 7) (by norm_num) (by omega)
      (p418_dvd_riesel_of_mod (m := 3) (r := 2) (by norm_num) (by norm_num) h3 (by norm_num))
  by_cases h12 : c % 12 = 7
  · exact p418_not_prime_of_proper_dvd (d := 13) (by norm_num) (by omega)
      (p418_dvd_riesel_of_mod (m := 12) (r := 7) (by norm_num) (by norm_num) h12 (by norm_num))
  by_cases h8 : c % 8 = 7
  · exact p418_not_prime_of_proper_dvd (d := 17) (by norm_num) (by omega)
      (p418_dvd_riesel_of_mod (m := 8) (r := 7) (by norm_num) (by norm_num) h8 (by norm_num))
  have h24 : c % 24 = 3 := by omega
  exact p418_not_prime_of_proper_dvd (d := 241) (by norm_num) (by omega)
    (p418_dvd_riesel_of_mod (m := 24) (r := 3) (by norm_num) (by norm_num) h24 (by norm_num))

private lemma p418_decompose_squarefree (u : ℕ) (hu : 1 ≤ u) :
    ∃ d r : ℕ, 1 ≤ d ∧ 1 ≤ r ∧ u = d * r ∧ Squarefree r ∧
      (∀ p, p.Prime → p ∣ d → p ∣ r) ∧ u.totient = d * r.totient := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hsf : Squarefree u
    · refine ⟨1, u, le_rfl, hu, (one_mul u).symm, hsf, ?_, (one_mul _).symm⟩
      intro p hp hd1
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one hd1) (by have := hp.two_le; omega)
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨p, hp, hpp⟩
      rcases hpp with ⟨v, hv⟩
      have hu' : u = p * (p * v) := by rw [hv]; ring
      have hpv_pos : 1 ≤ p * v := by
        by_contra h0
        have : p * v = 0 := by omega
        rw [this, mul_zero] at hu'
        omega
      have hpv_lt : p * v < u := by
        rw [hu']
        exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      rcases ih (p * v) hpv_lt hpv_pos with ⟨d', r, hd', hr, hEq, hsf_r, hdvd_r, htot⟩
      refine ⟨p * d', r, Nat.mul_pos hp.pos hd', hr, ?_, hsf_r, ?_, ?_⟩
      · rw [hu', hEq, mul_assoc]
      · intro q hq hq_pd
        rcases hq.dvd_mul.mp hq_pd with hqp | hqd'
        · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          rw [hqp_eq]
          have hp_dr : p ∣ d' * r := by rw [← hEq]; exact dvd_mul_right p v
          rcases hp.dvd_mul.mp hp_dr with hpd' | hpr
          · exact hdvd_r p hp hpd'
          · exact hpr
        · exact hdvd_r q hq hqd'
      · rw [hu', Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p v), htot, mul_assoc]

private lemma p418_prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {L : List ℕ}, p ∣ L.prod → ∃ q ∈ L, p ∣ q
  | [], hdvd => by
    simp at hdvd
    have := hp.two_le
    omega
  | a :: as, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpas
    · exact ⟨a, by simp, hpa⟩
    · rcases p418_prime_dvd_list_prod hp hpas with ⟨q, hq, hpq⟩
      exact ⟨q, List.mem_cons_of_mem a hq, hpq⟩

private lemma p418_totient_prod_primes :
    ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) →
      L.prod.totient = (L.map (· - 1)).prod
  | [], _, _ => by simp
  | p :: ps, hpair, hpr => by
    rw [List.pairwise_cons] at hpair
    have hp : p.Prime := hpr p (by simp)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    have hndvd : ¬ p ∣ ps.prod := by
      intro hdvd
      rcases p418_prime_dvd_list_prod hp hdvd with ⟨q, hq, hpq⟩
      have hq_pr := hps_pr q hq
      have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
      have hlt : p < q := hpair.1 q hq
      omega
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      Nat.totient_mul_of_prime_of_not_dvd hp hndvd,
      p418_totient_prod_primes ps hpair.2 hps_pr]

private lemma p418_prod_pred_mod_three_ne_two :
    ∀ L : List ℕ, (∀ p ∈ L, p.Prime ∧ p ≠ 3) → (L.map (· - 1)).prod % 3 ≠ 2
  | [], _ => by norm_num
  | p :: ps, h => by
    have ⟨hp, hp3⟩ := h p (by simp)
    have hp_mod : p % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd
      omega
    have ih := p418_prod_pred_mod_three_ne_two ps (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [List.map_cons, List.prod_cons, Nat.mul_mod]
    have hp2 : 2 ≤ p := hp.two_le
    have ha : (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 := by omega
    have hb : (ps.map (· - 1)).prod % 3 = 0 ∨ (ps.map (· - 1)).prod % 3 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> norm_num

private lemma p418_primeFactorsList_pairwise_lt {r : ℕ} (hr0 : r ≠ 0) (hsf : Squarefree r) :
    r.primeFactorsList.Pairwise (· < ·) := by
  have hle : r.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted r).pairwise
  have hnd : r.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hr0).mp hsf
  exact (hle.and hnd).imp (fun ⟨hle', hne⟩ => lt_of_le_of_ne hle' hne)

private lemma p418_not_dvd_three_of_eq {r : ℕ} (hr1 : 1 < r) (hsf : Squarefree r)
    (heq : 2 * r - r.totient = 1018406) : ¬ 3 ∣ r := by
  intro h3
  rcases h3 with ⟨s, hs⟩
  have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; omega
  have h3_ndvd_s : ¬ 3 ∣ s := by
    intro h3s
    have h9 : 3 * 3 ∣ r := by rw [hs]; exact mul_dvd_mul_left 3 h3s
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf) 3 (by norm_num) h9
  have hsf_s : Squarefree s := hsf.squarefree_of_dvd ⟨3, by rw [hs, mul_comm]⟩
  have htot : r.totient = 2 * s.totient := by
    rw [hs, Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h3_ndvd_s]
  have hst : s.totient = (s.primeFactorsList.map (· - 1)).prod := by
    have hpair := p418_primeFactorsList_pairwise_lt hs0 hsf_s
    have hpr : ∀ p ∈ s.primeFactorsList, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
    have hprod := Nat.prod_primeFactorsList hs0
    conv_lhs => rw [← hprod]
    exact p418_totient_prod_primes s.primeFactorsList hpair hpr
  have hmod : s.totient % 3 ≠ 2 := by
    rw [hst]
    apply p418_prod_pred_mod_three_ne_two
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactorsList hp, ?_⟩
    intro hp3
    subst hp3
    exact h3_ndvd_s (Nat.dvd_of_mem_primeFactorsList hp)
  have hle : s.totient ≤ s := Nat.totient_le s
  rw [htot, hs] at heq
  omega

private def p418_primes451 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
   433, 439, 443, 449]

private lemma p418_primes451_pairwise : p418_primes451.Pairwise (· < ·) := by decide

private lemma p418_primes451_one_le : ∀ y ∈ p418_primes451, 1 ≤ y := by decide

private lemma p418_primes451_complete_check :
    p418_allPow2 (fun x =>
      x < 5 || 451 < x || p418_primes451.contains x ||
        [2, 3, 5, 7, 11, 13, 17, 19].any (fun d => d < x && x % d == 0)) 9 0 = true := by
  decide +kernel

private lemma p418_mem_primes451 {x : ℕ} (hx5 : 5 ≤ x) (hx451 : x ≤ 451) (hp : x.Prime) :
    x ∈ p418_primes451 := by
  have hmem := p418_allPow2_sound _ 9 0 p418_primes451_complete_check x (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hmem
  rcases hmem with ((hlt | hgt) | hcont) | ⟨d, hd_mem, hdx, hmod⟩
  · omega
  · omega
  · exact List.contains_iff_mem.mp hcont
  · have hd1 : 1 < d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact absurd hp (p418_not_prime_of_proper_dvd hd1 hdx (Nat.dvd_of_mod_eq_zero hmod))

private lemma p418_sublist_of_pairwise_lt :
    ∀ {A B : List ℕ}, A.Pairwise (· < ·) → B.Pairwise (· < ·) →
      (∀ x ∈ A, x ∈ B) → List.Sublist A B
  | [], _, _, _, _ => List.nil_sublist _
  | a :: as, [], _, _, hsub => by
    have := hsub a (by simp)
    simp at this
  | a :: as, b :: bs, hA, hB, hsub => by
    rw [List.pairwise_cons] at hA hB
    have ha_mem : a ∈ b :: bs := hsub a (by simp)
    rcases List.mem_cons.mp ha_mem with rfl | ha_bs
    · apply List.Sublist.cons_cons
      apply p418_sublist_of_pairwise_lt hA.2 hB.2
      intro x hx
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_bs
      · exact absurd (hA.1 x hx) (lt_irrefl _)
      · exact hx_bs
    · have hba : b < a := hB.1 a ha_bs
      apply List.Sublist.cons
      apply p418_sublist_of_pairwise_lt (List.pairwise_cons.mpr hA) hB.2
      intro x hx
      rcases List.mem_cons.mp (hsub x hx) with hxb | hx_bs
      · rcases List.mem_cons.mp hx with rfl | hx_as
        · omega
        · have := hA.1 x hx_as
          omega
      · exact hx_bs

private def p418_checkPair (s φ : ℕ) : Bool :=
  let num := 1018406 - φ
  let den := 2 * s - φ
  if num % den != 0 then true
  else
    let p := num / den
    (11 < p && p % 11 == 0) || (13 < p && p % 13 == 0)

private lemma p418_checkPair_sound {s φ p : ℕ} (h : p418_checkPair s φ = true)
    (hp : p.Prime) (hden : 0 < 2 * s - φ) (heq : p * (2 * s - φ) = 1018406 - φ) : False := by
  unfold p418_checkPair at h
  have hmod : (1018406 - φ) % (2 * s - φ) = 0 := by
    rw [← heq, Nat.mul_mod_left]
  have hdiv : (1018406 - φ) / (2 * s - φ) = p := by
    rw [← heq, Nat.mul_div_left p hden]
  simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨h11, hd11⟩ | ⟨h13, hd13⟩
  · exact p418_not_prime_of_proper_dvd (by norm_num) h11 (Nat.dvd_of_mod_eq_zero hd11) hp
  · exact p418_not_prime_of_proper_dvd (by norm_num) h13 (Nat.dvd_of_mod_eq_zero hd13) hp

private noncomputable def p418_checkRec : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], len, s, φ => len < 2 || p418_checkPair s φ
  | x :: xs, len, s, φ =>
    if s * x * x ≥ 1018406 then
      len < 2 || p418_checkPair s φ
    else
      p418_checkRec xs (len + 1) (s * x) (φ * (x - 1)) && p418_checkRec xs len s φ

private lemma p418_checkRec_ok : p418_checkRec p418_primes451 0 1 1 = true := by decide +kernel

private lemma p418_one_le_prod : ∀ {L : List ℕ}, (∀ y ∈ L, 1 ≤ y) → 1 ≤ L.prod
  | [], _ => le_rfl
  | a :: as, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (p418_one_le_prod (fun y hy => h y (List.mem_cons_of_mem a hy)))

private lemma p418_checkRec_sound :
    ∀ (rem : List ℕ), rem.Pairwise (· < ·) → (∀ y ∈ rem, 1 ≤ y) →
      ∀ (len s φ : ℕ) (T : List ℕ),
        p418_checkRec rem len s φ = true →
        List.Sublist T rem →
        2 ≤ len + T.length →
        ∀ p : ℕ, (∀ y ∈ T, y < p) →
          s * T.prod * p < 1018406 →
          p418_checkPair (s * T.prod) (φ * (T.map (· - 1)).prod) = true
  | [], _, _, len, s, φ, T, hchk, hT, hlen, p, _, _ => by
    have hTnil : T = [] := List.sublist_nil.mp hT
    subst hTnil
    simp only [List.length_nil, add_zero, List.prod_nil, mul_one, List.map_nil] at hlen ⊢
    simp only [p418_checkRec, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hcp
    · omega
    · exact hcp
  | x :: xs, hrem, hrem1, len, s, φ, T, hchk, hT, hlen, p, hp, hbound => by
    rw [List.pairwise_cons] at hrem
    have hxs1 : ∀ y ∈ xs, 1 ≤ y := fun y hy => hrem1 y (List.mem_cons_of_mem x hy)
    unfold p418_checkRec at hchk
    split_ifs at hchk with hcut
    · have hTnil : T = [] := by
        cases T with
        | nil => rfl
        | cons y T' =>
          have hy_mem : y ∈ x :: xs := hT.subset (by simp)
          have hxy : x ≤ y := by
            rcases List.mem_cons.mp hy_mem with rfl | hy_xs
            · exact le_rfl
            · exact le_of_lt (hrem.1 y hy_xs)
          have hT'1 : 1 ≤ T'.prod := p418_one_le_prod (fun z hz => hrem1 z (hT.subset (List.mem_cons_of_mem y hz)))
          have hy_le_prod : y ≤ (y :: T').prod := by
            rw [List.prod_cons]
            exact Nat.le_mul_of_pos_right y hT'1
          have hyp : y < p := hp y (by simp)
          have h1 : s * x ≤ s * (y :: T').prod := Nat.mul_le_mul_left s (le_trans hxy hy_le_prod)
          have h2 : s * x * x ≤ s * (y :: T').prod * p := Nat.mul_le_mul h1 (le_trans hxy (le_of_lt hyp))
          omega
      subst hTnil
      simp only [List.length_nil, add_zero, List.prod_nil, mul_one, List.map_nil] at hlen ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with hlt | hcp
      · omega
      · exact hcp
    · rw [Bool.and_eq_true] at hchk
      cases hT with
      | cons _ hT' =>
        exact p418_checkRec_sound xs hrem.2 hxs1 len s φ T hchk.2 hT' hlen p hp hbound
      | cons_cons _ hT' =>
        rename_i T'
        have hlen' : 2 ≤ (len + 1) + T'.length := by
          simp only [List.length_cons] at hlen
          omega
        have hp' : ∀ y ∈ T', y < p := fun y hy => hp y (List.mem_cons_of_mem x hy)
        have hbound' : (s * x) * T'.prod * p < 1018406 := by
          simp only [List.prod_cons] at hbound
          linarith
        have hres := p418_checkRec_sound xs hrem.2 hxs1 (len + 1) (s * x) (φ * (x - 1)) T'
          hchk.1 hT' hlen' p hp' hbound'
        simpa [List.prod_cons, List.map_cons, mul_assoc] using hres

private lemma p418_prod_pred_lt_prod :
    ∀ {S : List ℕ}, S ≠ [] → (∀ x ∈ S, 5 ≤ x) → (S.map (· - 1)).prod < S.prod
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by
    have ha := h a (by simp)
    simp; omega
  | a :: b :: bs, _, h => by
    have ha := h a (by simp)
    have ih := p418_prod_pred_lt_prod (S := b :: bs) (by simp)
      (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hpos : 0 < (b :: bs).prod :=
      p418_one_le_prod (fun x hx => by have := h x (List.mem_cons_of_mem a hx); omega)
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    have h1 : (a - 1) * ((b :: bs).map (· - 1)).prod ≤ a * ((b :: bs).map (· - 1)).prod :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : a * ((b :: bs).map (· - 1)).prod < a * (b :: bs).prod :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    exact lt_of_le_of_lt h1 h2

private lemma p418_five_mul_le_prod :
    ∀ {S : List ℕ}, 2 ≤ S.length → (∀ z ∈ S, 5 ≤ z) → ∀ x ∈ S, 5 * x ≤ S.prod
  | [], hlen, _, _, hx => by simp at hx
  | [_], hlen, _, _, _ => by simp at hlen
  | a :: b :: bs, _, h5, x, hx => by
    have ha5 : 5 ≤ a := h5 a (by simp)
    have hb5 : 5 ≤ b := h5 b (by simp)
    have hbs1 : 1 ≤ bs.prod := p418_one_le_prod (fun z hz => by
      have := h5 z (List.mem_cons_of_mem a (List.mem_cons_of_mem b hz)); omega)
    rcases List.mem_cons.mp hx with hxa | hx_tail
    · rw [hxa, List.prod_cons, List.prod_cons]
      have h5b : 5 ≤ b * bs.prod := by
        calc 5 ≤ b := hb5
          _ ≤ b * bs.prod := Nat.le_mul_of_pos_right b hbs1
      calc 5 * a = a * 5 := mul_comm 5 a
        _ ≤ a * (b * bs.prod) := Nat.mul_le_mul_left a h5b
    · have hle_tail : x ≤ (b :: bs).prod := by
        have : ∀ {M : List ℕ}, (∀ z ∈ M, 1 ≤ z) → ∀ y ∈ M, y ≤ M.prod := by
          intro M hM y hy
          induction M with
          | nil => simp at hy
          | cons c cs ih =>
            rcases List.mem_cons.mp hy with rfl | hycs
            · rw [List.prod_cons]
              exact Nat.le_mul_of_pos_right y (p418_one_le_prod (fun z hz => hM z (List.mem_cons_of_mem y hz)))
            · rw [List.prod_cons]
              calc y ≤ cs.prod := ih (fun z hz => hM z (List.mem_cons_of_mem c hz)) hycs
                _ ≤ c * cs.prod := Nat.le_mul_of_pos_left _ (hM c (by simp))
        exact this (fun z hz => by have := h5 z (List.mem_cons_of_mem a hz); omega) x hx_tail
      rw [List.prod_cons]
      exact Nat.mul_le_mul ha5 hle_tail

private lemma p418_no_two_primes {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂)
    (heq : 2 * (p₁ * p₂) - (p₁ - 1) * (p₂ - 1) = 1018406) : False := by
  have hle : (p₁ - 1) * (p₂ - 1) ≤ 2 * (p₁ * p₂) := by
    have : (p₁ - 1) * (p₂ - 1) ≤ p₁ * p₂ := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul : (p₁ + 1) * (p₂ + 1) = 8 * 127301 := by
    zify [hle, show 1 ≤ p₁ by omega, show 1 ≤ p₂ by omega] at heq
    zify
    linarith
  have hodd₁ : Odd p₁ := hp₁.odd_of_ne_two (by omega)
  have hodd₂ : Odd p₂ := hp₂.odd_of_ne_two (by omega)
  have heven₁ : 2 ∣ p₁ + 1 := by rcases hodd₁ with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have heven₂ : 2 ∣ p₂ + 1 := by rcases hodd₂ with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hdvd : 127301 ∣ (p₁ + 1) * (p₂ + 1) := ⟨8, by rw [hmul, mul_comm]⟩
  rcases p418_prime_127301.dvd_mul.mp hdvd with h1 | h2
  · have h2d : 2 * 127301 ∣ p₁ + 1 := p418_coprime_2_127301.mul_dvd_of_dvd_of_dvd heven₁ h1
    have hge : 2 * 127301 ≤ p₁ + 1 := Nat.le_of_dvd (Nat.succ_pos p₁) h2d
    have hbig : (2 * 127301) * 6 ≤ (p₁ + 1) * (p₂ + 1) := Nat.mul_le_mul hge (by omega)
    rw [hmul] at hbig
    omega
  · have h2d : 2 * 127301 ∣ p₂ + 1 := p418_coprime_2_127301.mul_dvd_of_dvd_of_dvd heven₂ h2
    have hge : 2 * 127301 ≤ p₂ + 1 := Nat.le_of_dvd (Nat.succ_pos p₂) h2d
    have hbig : 6 * (2 * 127301) ≤ (p₁ + 1) * (p₂ + 1) := Nat.mul_le_mul (by omega) hge
    rw [hmul] at hbig
    omega

private lemma p418_no_composite_squarefree {r : ℕ} (hr1 : 1 < r) (hodd : Odd r)
    (hsf : Squarefree r) (hcomp : ¬ r.Prime) (heq : 2 * r - r.totient = 1018406) : False := by
  have hr0 : r ≠ 0 := by omega
  have h3 : ¬ 3 ∣ r := p418_not_dvd_three_of_eq hr1 hsf heq
  set L := r.primeFactorsList
  have hpair : L.Pairwise (· < ·) := p418_primeFactorsList_pairwise_lt hr0 hsf
  have hpr : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hprod : L.prod = r := Nat.prod_primeFactorsList hr0
  have htot : r.totient = (L.map (· - 1)).prod := by
    conv_lhs => rw [← hprod]
    exact p418_totient_prod_primes L hpair hpr
  have h5 : ∀ p ∈ L, 5 ≤ p := by
    intro p hp
    have hpp := hpr p hp
    have hdvd : p ∣ r := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hodd with ⟨m, hm⟩
      rcases hdvd with ⟨t, ht⟩
      omega
    have hp3 : p ≠ 3 := by
      intro h3'
      subst h3'
      exact h3 hdvd
    rcases hpp.odd_of_ne_two hp2 with ⟨m, hm⟩
    have := hpp.two_le
    omega
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt
    have hle1 : L.length ≤ 1 := by omega
    cases hL : L with
    | nil =>
      rw [hL] at hprod
      simp at hprod
      omega
    | cons a t =>
      cases ht : t with
      | nil =>
        rw [hL, ht] at hprod
        simp at hprod
        have ha := hpr a (by rw [hL]; simp)
        rw [← hprod] at hcomp
        exact hcomp ha
      | cons b bs =>
        rw [hL, ht] at hle1
        simp at hle1
  by_cases hlen_eq : L.length = 2
  · cases hL : L with
    | nil => simp [hL] at hlen_eq
    | cons p₁ t =>
      cases ht : t with
      | nil => simp [hL, ht] at hlen_eq
      | cons p₂ u =>
        cases hu : u with
        | cons c cs => simp [hL, ht, hu] at hlen_eq
        | nil =>
          have hL' : L = [p₁, p₂] := by rw [hL, ht, hu]
          have hp₁ := hpr p₁ (by rw [hL']; simp)
          have hp₂ := hpr p₂ (by rw [hL']; simp)
          have h5₁ := h5 p₁ (by rw [hL']; simp)
          have h5₂ := h5 p₂ (by rw [hL']; simp)
          rw [hL'] at hprod htot
          simp at hprod htot
          rw [htot, ← hprod] at heq
          exact p418_no_two_primes hp₁ hp₂ h5₁ h5₂ heq
  · have hlen3 : 3 ≤ L.length := by omega
    have hLne : L ≠ [] := by intro h0; rw [h0] at hlen3; simp at hlen3
    set S := L.dropLast
    set p := L.getLast hLne
    have hSplit : S ++ [p] = L := List.dropLast_append_getLast hLne
    have hSlen : 2 ≤ S.length := by
      have : S.length + 1 = L.length := by
        have := congrArg List.length hSplit
        simpa using this
      omega
    have hpair_split : (S ++ [p]).Pairwise (· < ·) := by rw [hSplit]; exact hpair
    rw [List.pairwise_append] at hpair_split
    have hSpair : S.Pairwise (· < ·) := hpair_split.1
    have hS_lt_p : ∀ x ∈ S, x < p := fun x hx => hpair_split.2.2 x hx p (by simp)
    have hSpr : ∀ x ∈ S, x.Prime := fun x hx => hpr x (by rw [← hSplit]; exact List.mem_append_left _ hx)
    have hS5 : ∀ x ∈ S, 5 ≤ x := fun x hx => h5 x (by rw [← hSplit]; exact List.mem_append_left _ hx)
    have hp_pr : p.Prime := hpr p (by rw [← hSplit]; simp)
    have hp5 : 5 ≤ p := h5 p (by rw [← hSplit]; simp)
    set s := S.prod
    set φ := (S.map (· - 1)).prod
    have hr_eq : r = s * p := by
      rw [← hprod, ← hSplit, List.prod_append, List.prod_singleton]
    have htot_eq : r.totient = φ * (p - 1) := by
      rw [htot, ← hSplit, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hSne : S ≠ [] := by intro h0; rw [h0] at hSlen; simp at hSlen
    have hφ_lt_s : φ < s := p418_prod_pred_lt_prod hSne hS5
    have hsp_lt : s * p < 1018406 := by
      rw [htot_eq, hr_eq] at heq
      have hφp_lt : φ * (p - 1) < s * p := by
        calc φ * (p - 1) ≤ φ * p := Nat.mul_le_mul_left φ (by omega)
          _ < s * p := Nat.mul_lt_mul_of_pos_right hφ_lt_s (by omega)
      omega
    have hS_sub : List.Sublist S p418_primes451 := by
      apply p418_sublist_of_pairwise_lt hSpair p418_primes451_pairwise
      intro x hx
      have hx5 := hS5 x hx
      have hxp := hS_lt_p x hx
      have h5x : 5 * x ≤ s := p418_five_mul_le_prod hSlen hS5 x hx
      have hx451 : x ≤ 451 := by
        by_contra hgt
        have : 452 ≤ x := by omega
        have : 5 * x * x ≤ s * p := by
          calc 5 * x * x ≤ s * x := Nat.mul_le_mul_right x h5x
            _ ≤ s * p := Nat.mul_le_mul_left s (le_of_lt hxp)
        nlinarith
      exact p418_mem_primes451 hx5 hx451 (hSpr x hx)
    have hcp : p418_checkPair s φ = true := by
      have hres := p418_checkRec_sound p418_primes451 p418_primes451_pairwise
        p418_primes451_one_le 0 1 1 S p418_checkRec_ok hS_sub (by omega) p hS_lt_p (by simpa using hsp_lt)
      simpa using hres
    have hden_pos : 0 < 2 * s - φ := by omega
    have hmain : p * (2 * s - φ) = 1018406 - φ := by
      rw [htot_eq, hr_eq] at heq
      have hφp_le : φ * (p - 1) ≤ 2 * (s * p) := by
        calc φ * (p - 1) ≤ s * p := Nat.mul_le_mul (le_of_lt hφ_lt_s) (Nat.sub_le p 1)
          _ ≤ 2 * (s * p) := Nat.le_mul_of_pos_left _ (by omega)
      have hφ_le_1018406 : φ ≤ 1018406 := by
        calc φ ≤ s := le_of_lt hφ_lt_s
          _ ≤ s * p := Nat.le_mul_of_pos_right s (by omega)
          _ ≤ 1018406 := le_of_lt hsp_lt
      zify [hφp_le, hφ_le_1018406, show φ ≤ 2 * s by omega, show 1 ≤ p by omega] at heq ⊢
      linarith
    exact p418_checkPair_sound hcp hp_pr hden_pos hmain

private lemma p418_not_pow_two_509204 {c : ℕ} (h : 509204 = 2 ^ c) : False := by
  have hlt : 2 ^ 18 < 509204 := by norm_num
  have hgt : 509204 < 2 ^ 19 := by norm_num
  by_cases hc : c ≤ 18
  · have : 2 ^ c ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hc
    omega
  · have : 2 ^ 19 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma p418_mod4_two {r t : ℕ} (hodd : Odd r) (h4 : 4 ∣ t) (hle : t ≤ r) :
    (2 * r - t) % 4 = 2 := by
  rcases hodd with ⟨a, rfl⟩
  rcases h4 with ⟨c, rfl⟩
  omega

private lemma p418_case_d_eq_q {r c : ℕ} (hr_odd : Odd r) (hsf_r : Squarefree r)
    (hq_dvd_r : 509203 ∣ r) (hc_eq : 2 * r - r.totient = 2 ^ c) : False := by
  rcases hq_dvd_r with ⟨s, hs⟩
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    rw [this, mul_zero] at hs
    rcases hr_odd with ⟨a, ha⟩
    omega
  by_cases hs1 : s = 1
  · rw [hs1, mul_one] at hs
    subst hs
    rw [Nat.totient_prime p418_prime_509203] at hc_eq
    exact p418_not_pow_two_509204 (by simpa using hc_eq)
  · have hs_gt1 : 1 < s := by omega
    have hs_odd : Odd s := by rw [hs] at hr_odd; exact (Nat.odd_mul.mp hr_odd).2
    have h4_tot : 4 ∣ r.totient := by
      have hq_ndvd_s : ¬ 509203 ∣ s := by
        intro hqs
        have hqq : 509203 * 509203 ∣ r := by rw [hs]; exact mul_dvd_mul_left 509203 hqs
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf_r) 509203 p418_prime_509203 hqq
      rw [hs, Nat.totient_mul_of_prime_of_not_dvd p418_prime_509203 hq_ndvd_s]
      have hs3 : 2 < s := by rcases hs_odd with ⟨a, rfl⟩; omega
      rcases Nat.totient_even hs3 with ⟨t, ht⟩
      exact ⟨254601 * t, by rw [ht]; ring⟩
    have hle : r.totient ≤ r := Nat.totient_le r
    have hmod4 : (2 * r - r.totient) % 4 = 2 := p418_mod4_two hr_odd h4_tot hle
    have hge_r : 509203 ≤ 2 * r - r.totient := by
      have h1 : 509203 ≤ r := by rw [hs]; exact Nat.le_mul_of_pos_right _ hs_pos
      have h2 : r ≤ 2 * r - r.totient :=
        Nat.le_sub_of_add_le (by rw [two_mul]; exact Nat.add_le_add_left hle r)
      exact le_trans h1 h2
    have hge_pow : 509203 ≤ 2 ^ c := by rwa [← hc_eq]
    have hc2 : 2 ≤ c := by
      by_contra hlt
      have h01 : c = 0 ∨ c = 1 := by clear hsf_r hr_odd hs hs_odd h4_tot hmod4 hle hc_eq; omega
      rcases h01 with rfl | rfl <;> norm_num at hge_pow
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by clear hsf_r hr_odd hs hs_odd h4_tot hmod4 hle hc_eq hge_pow; omega⟩
    have h4_pow : 2 ^ (c' + 2) % 4 = 0 := by
      rw [pow_add]
      norm_num
    rw [hc_eq, h4_pow] at hmod4
    norm_num at hmod4

theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  rintro x ⟨k, rfl⟩ ⟨n, hn⟩
  have hpos : 0 < 2 ^ (k + 1) * 509203 := Nat.mul_pos (Nat.two_pow_pos _) (by norm_num)
  have heven_rhs : Even (2 ^ (k + 1) * 509203) := ⟨2 ^ k * 509203, by rw [pow_succ]; ring⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp at hn
  have heven_n : Even n := by
    by_contra hnot
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp hnot
    have hn3 : 2 < n := by rcases hodd_n with ⟨m, rfl⟩; omega
    have htot_even : Even n.totient := Nat.totient_even hn3
    have hle : n.totient ≤ n := Nat.totient_le n
    rcases hodd_n with ⟨a, ha⟩
    rcases htot_even with ⟨t, ht⟩
    rcases heven_rhs with ⟨w, hw⟩
    omega
  rcases Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0) with ⟨b, u, hu_odd, hnu⟩
  have hb1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero, one_mul] at hnu
    rw [hnu] at heven_n
    exact (Nat.not_even_iff_odd.mpr hu_odd) heven_n
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hcop : Nat.Coprime (2 ^ (b' + 1)) u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2
      rcases hu_odd with ⟨m, hm⟩
      rcases h2 with ⟨t, ht⟩
      omega)).pow_left _
  have htot_n : n.totient = 2 ^ b' * u.totient := by
    rw [hnu, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two b']
    simp
  have hEq1 : 2 ^ b' * (2 * u - u.totient) = 2 ^ (k + 1) * 509203 := by
    have hsub : n - n.totient = 2 ^ b' * (2 * u - u.totient) := by
      rw [htot_n, hnu, Nat.mul_sub_left_distrib, pow_succ]
      have : 2 ^ b' * 2 * u = 2 ^ b' * (2 * u) := by ring
      rw [this]
    rw [← hsub, hn]
  have hu_pos : 1 ≤ u := by rcases hu_odd with ⟨m, rfl⟩; omega
  have hu_gt1 : 1 < u := by
    by_contra hle1
    have hu1 : u = 1 := by omega
    rw [hu1] at hEq1
    simp at hEq1
    have hdvd : 509203 ∣ 2 ^ b' := ⟨2 ^ (k + 1), by rw [hEq1, mul_comm]⟩
    have hcop_q : Nat.Coprime 509203 (2 ^ b') := p418_coprime_509203_2.pow_right b'
    have h1 := Nat.coprime_iff_gcd_eq_one.mp hcop_q
    rw [Nat.gcd_eq_left hdvd] at h1
    omega
  rcases p418_decompose_squarefree u hu_pos with ⟨d, r, hd_pos, hr_pos, hu_dr, hsf_r, hdvd_r, htot_u⟩
  have hd_odd : Odd d := by
    rw [hu_dr] at hu_odd
    exact (Nat.odd_mul.mp hu_odd).1
  have hr_odd : Odd r := by
    rw [hu_dr] at hu_odd
    exact (Nat.odd_mul.mp hu_odd).2
  have hEq2 : 2 ^ b' * d * (2 * r - r.totient) = 2 ^ (k + 1) * 509203 := by
    have : 2 * u - u.totient = d * (2 * r - r.totient) := by
      rw [htot_u, hu_dr, Nat.mul_sub_left_distrib]
      have : 2 * (d * r) = d * (2 * r) := by ring
      rw [this]
    rw [this, ← mul_assoc] at hEq1
    exact hEq1
  have hd_dvd_q : d ∣ 509203 := by
    have hd_dvd_rhs : d ∣ 2 ^ (k + 1) * 509203 :=
      ⟨2 ^ b' * (2 * r - r.totient), by rw [← hEq2]; ring⟩
    have hcop_d : Nat.Coprime d (2 ^ (k + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2
        rcases hd_odd with ⟨m, hm⟩
        rcases h2 with ⟨t, ht⟩
        omega)).symm.pow_right _
    exact hcop_d.dvd_of_dvd_mul_left hd_dvd_rhs
  rcases p418_prime_509203.eq_one_or_self_of_dvd d hd_dvd_q with rfl | rfl
  · -- Case d = 1
    simp only [mul_one] at hEq2 hu_dr
    have hr_gt1 : 1 < r := by omega
    by_cases hr_pr : r.Prime
    · -- Subcase: r is prime
      rw [Nat.totient_prime hr_pr] at hEq2
      have h2r : 2 * r - (r - 1) = r + 1 := by have := hr_pr.two_le; omega
      rw [h2r] at hEq2
      have hq_dvd : 509203 ∣ r + 1 := by
        have hq_dvd_lhs : 509203 ∣ 2 ^ b' * (r + 1) := ⟨2 ^ (k + 1), by rw [hEq2, mul_comm]⟩
        have hcop_q : Nat.Coprime 509203 (2 ^ b') := p418_coprime_509203_2.pow_right b'
        exact hcop_q.dvd_of_dvd_mul_left hq_dvd_lhs
      rcases hq_dvd with ⟨m, hm⟩
      have hm_eq : 2 ^ b' * m = 2 ^ (k + 1) := by
        have : 2 ^ b' * m * 509203 = 2 ^ (k + 1) * 509203 := by
          calc 2 ^ b' * m * 509203 = 2 ^ b' * (509203 * m) := by ring
            _ = 2 ^ b' * (r + 1) := by rw [← hm]
            _ = 2 ^ (k + 1) * 509203 := hEq2
        exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 509203) this
      have hm_dvd : m ∣ 2 ^ (k + 1) := ⟨2 ^ b', by rw [← hm_eq, mul_comm]⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨c, _, rfl⟩
      have hc1 : 1 ≤ c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        rw [hc0, pow_zero, mul_one] at hm
        rcases hr_odd with ⟨t, ht⟩
        omega
      have hr_val : r = 2 ^ c * 509203 - 1 := by
        calc r = r + 1 - 1 := (Nat.add_sub_cancel r 1).symm
          _ = 2 ^ c * 509203 - 1 := by rw [hm, mul_comm]
      rw [hr_val] at hr_pr
      exact p418_not_prime_riesel hc1 hr_pr
    · -- Subcase: r is composite
      have hp_dvd : ∃ p, p.Prime ∧ p ∣ r := ⟨r.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd r⟩
      rcases hp_dvd with ⟨p, hp, hpr⟩
      rcases hpr with ⟨s, hs⟩
      have hs_gt1 : 1 < s := by
        by_contra hle1
        have : s = 0 ∨ s = 1 := by omega
        rcases this with rfl | rfl
        · rw [mul_zero] at hs; omega
        · rw [mul_one] at hs; rw [hs] at hr_pr; exact hr_pr hp
      have hp_ndvd_s : ¬ p ∣ s := by
        intro hps
        have hpp : p * p ∣ r := by rw [hs]; exact mul_dvd_mul_left p hps
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf_r) p hp hpp
      have hp_odd : Odd p := by rw [hs] at hr_odd; exact (Nat.odd_mul.mp hr_odd).1
      have hs_odd : Odd s := by rw [hs] at hr_odd; exact (Nat.odd_mul.mp hr_odd).2
      have h4_tot : 4 ∣ r.totient := by
        rw [hs, Nat.totient_mul_of_prime_of_not_dvd hp hp_ndvd_s]
        have h2p : 2 ∣ p - 1 := by rcases hp_odd with ⟨a, rfl⟩; exact ⟨a, by omega⟩
        have hs3 : 2 < s := by rcases hs_odd with ⟨a, rfl⟩; omega
        have h2s : 2 ∣ s.totient := by
          rcases Nat.totient_even hs3 with ⟨t, ht⟩
          exact ⟨t, by omega⟩
        rcases h2p with ⟨a, ha⟩
        rcases h2s with ⟨c, hc⟩
        exact ⟨a * c, by rw [ha, hc]; ring⟩
      have hle : r.totient ≤ r := Nat.totient_le r
      have hmod4 : (2 * r - r.totient) % 4 = 2 := p418_mod4_two hr_odd h4_tot hle
      set m := (2 * r - r.totient) / 2
      have hm_eq : 2 * r - r.totient = 2 * m := by omega
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        omega
      have h2m_eq : 2 ^ (b' + 1) * m = 2 ^ (k + 1) * 509203 := by
        calc 2 ^ (b' + 1) * m = 2 ^ b' * (2 * m) := by rw [pow_succ]; ring
          _ = 2 ^ b' * (2 * r - r.totient) := by rw [← hm_eq]
          _ = 2 ^ (k + 1) * 509203 := hEq2
      have hm_dvd_q : m ∣ 509203 := by
        have hcop_m : Nat.Coprime m (2 ^ (k + 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro h2
            rcases hm_odd with ⟨t, ht⟩
            rcases h2 with ⟨w, hw⟩
            omega)).symm.pow_right _
        exact hcop_m.dvd_of_dvd_mul_left ⟨2 ^ (b' + 1), by rw [← h2m_eq, mul_comm]⟩
      have hq_dvd_m : 509203 ∣ m := by
        have hcop_q : Nat.Coprime 509203 (2 ^ (b' + 1)) := p418_coprime_509203_2.pow_right _
        exact hcop_q.dvd_of_dvd_mul_left ⟨2 ^ (k + 1), by rw [h2m_eq, mul_comm]⟩
      have hm_val : m = 509203 := Nat.dvd_antisymm hm_dvd_q hq_dvd_m
      have h2r_eq : 2 * r - r.totient = 1018406 := by rw [hm_eq, hm_val]
      exact p418_no_composite_squarefree hr_gt1 hr_odd hsf_r hr_pr h2r_eq
  · -- Case d = 509203
    have hq_dvd_r : 509203 ∣ r := hdvd_r 509203 p418_prime_509203 dvd_rfl
    have hpow_eq : 2 ^ b' * (2 * r - r.totient) = 2 ^ (k + 1) := by
      have : 2 ^ b' * (2 * r - r.totient) * 509203 = 2 ^ (k + 1) * 509203 := by
        calc 2 ^ b' * (2 * r - r.totient) * 509203
            = 2 ^ b' * 509203 * (2 * r - r.totient) := by ring
          _ = 2 ^ (k + 1) * 509203 := hEq2
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 509203) this
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp ⟨2 ^ b', by rw [← hpow_eq, mul_comm]⟩ with
      ⟨c, _, hc_eq⟩
    exact p418_case_d_eq_q hr_odd hsf_r hq_dvd_r hc_eq

end OpenProofs.Erdos418
