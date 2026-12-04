import FormalConjectures.ErdosProblems.«413»

/-!
# `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k`

Upstream: `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k` (category research solved), `FormalConjectures/ErdosProblems/413.lean` line 81.
Proof idea: To show `99840` is an `Ω`-barrier, observe that `2 ^ Ω m ≤ m` for every positive `m`,
so every `m ≤ 99824` satisfies `m < 2 ^ 17`, hence `Ω m ≤ 16` and `m + Ω m ≤ 99840`. For the
remaining fifteen values `99825 ≤ m ≤ 99839`, we factor out tiny primes from `{2, 3, 5, 7, 11}`
and bound `Ω` of the cofactor `q` via `d ^ Ω q ≤ q` after verifying by odd trial division that
`q` has no prime divisor below `d`. To show no `n ∈ (99840, 100000)` is an `Ω`-barrier, we list
47 explicit factorizations into integers `≥ 2`; each factorization of `m` into `k` factors gives
`Ω m ≥ k`, so `m` rules out every `n` with `m < n < m + k`, and these intervals cover `[99841, 99999]`.
-/

open ArithmeticFunction
open scoped omega Omega
open Erdos413

namespace OpenProofs.Erdos413

private lemma isBarrier_bigOmega_iff (n : ℕ) :
    IsBarrier (fun m => (Ω m : ℝ)) n ↔ ∀ m < n, m + Ω m ≤ n := by
  simp only [IsBarrier]
  constructor <;> intro h m hm
  · exact_mod_cast h m hm
  · exact_mod_cast h m hm

private def natProd (l : List ℕ) : ℕ :=
  l.foldr (· * ·) 1

private lemma pow_length_le_prod {d : ℕ} :
    ∀ {l : List ℕ}, (∀ p ∈ l, d ≤ p) → d ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp))
      (pow_length_le_prod fun p hp => h p (by simp [hp]))

private lemma pow_cardFactors_le {n d : ℕ} (hn : n ≠ 0)
    (hd : ∀ p, p.Prime → p ∣ n → d ≤ p) : d ^ Ω n ≤ n := by
  rw [cardFactors_apply]
  calc d ^ n.primeFactorsList.length
      ≤ n.primeFactorsList.prod := pow_length_le_prod fun p hp =>
        hd p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    _ = n := Nat.prod_primeFactorsList hn

private lemma cardFactors_le_of_lt_pow {n d r : ℕ} (hn : n ≠ 0) (hd2 : 2 ≤ d)
    (hmin : ∀ p, p.Prime → p ∣ n → d ≤ p) (hlt : n < d ^ (r + 1)) :
    Ω n ≤ r := by
  by_contra h
  push Not at h
  have h1 : d ^ (r + 1) ≤ d ^ Ω n := Nat.pow_le_pow_right (by omega) h
  have h2 : d ^ Ω n ≤ n := pow_cardFactors_le hn hmin
  omega

private def noSmallPrimeDiv (q fuel : ℕ) : Bool :=
  decide (q % 2 ≠ 0) && (List.range fuel).all (fun i => decide (q % (3 + 2 * i) ≠ 0))

private lemma min_prime_ge_of_noSmallPrimeDiv {q fuel : ℕ}
    (h : noSmallPrimeDiv q fuel = true) :
    ∀ p, p.Prime → p ∣ q → 2 * fuel + 3 ≤ p := by
  simp only [noSmallPrimeDiv, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  intro p hp hdvd
  by_contra hlt
  push Not at hlt
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
  · have htwo := hp.two_le
    rcases hodd with ⟨k, hk⟩
    have hi : (p - 3) / 2 < fuel := by omega
    have hspec := h.2 ((p - 3) / 2) hi
    have heq : 3 + 2 * ((p - 3) / 2) = p := by omega
    rw [heq] at hspec
    exact hspec (Nat.mod_eq_zero_of_dvd hdvd)

private def isTinyPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11

private lemma prime_of_isTinyPrime {p : ℕ} (h : isTinyPrime p = true) : p.Prime := by
  simp only [isTinyPrime, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> norm_num

private lemma cardFactors_natProd_primes :
    ∀ {l : List ℕ}, (∀ p ∈ l, p.Prime) → Ω (natProd l) = l.length ∧ natProd l ≠ 0
  | [], _ => by simp [natProd]
  | p :: t, h => by
    have hp : p.Prime := h p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => h q (by simp [hq])
    have ⟨ih_om, ih_ne⟩ := cardFactors_natProd_primes ht
    refine ⟨?_, Nat.mul_ne_zero hp.ne_zero ih_ne⟩
    simp only [natProd, List.foldr_cons, List.length_cons]
    change Ω (p * natProd t) = t.length + 1
    rw [cardFactors_mul hp.ne_zero ih_ne, cardFactors_apply_prime hp, ih_om]
    omega

private def checkUpperEntry (m : ℕ) (ps : List ℕ) (q fuel r : ℕ) : Bool :=
  ps.all isTinyPrime &&
  decide (natProd ps * q = m) &&
  decide (0 < q) &&
  noSmallPrimeDiv q fuel &&
  decide (q < (2 * fuel + 3) ^ (r + 1)) &&
  decide (m + ps.length + r ≤ 99840)

private lemma checkUpperEntry_spec {m : ℕ} {ps : List ℕ} {q fuel r : ℕ}
    (h : checkUpperEntry m ps q fuel r = true) : m + Ω m ≤ 99840 := by
  simp only [checkUpperEntry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hps, hmul⟩, hqpos⟩, hnodiv⟩, hqlt⟩, hsum⟩
  have ⟨hprod_om, hprod_ne⟩ := cardFactors_natProd_primes fun p hp =>
    prime_of_isTinyPrime (hps p hp)
  have hq_om : Ω q ≤ r :=
    cardFactors_le_of_lt_pow (by omega) (by omega)
      (min_prime_ge_of_noSmallPrimeDiv hnodiv) hqlt
  have hm_om : Ω m = ps.length + Ω q := by
    rw [← hmul, cardFactors_mul hprod_ne (by omega), hprod_om]
  omega

private def upperStep (c : List ℕ × ℕ × ℕ × ℕ) (f : ℕ → Bool) (start : ℕ) : Bool :=
  checkUpperEntry start c.1 c.2.1 c.2.2.1 c.2.2.2 && f (start + 1)

private def checkUpperRange (start : ℕ) (certs : List (List ℕ × ℕ × ℕ × ℕ)) : Bool :=
  certs.foldr upperStep (fun s => decide (s = 99840)) start

private lemma checkUpperRange_spec :
    ∀ (certs : List (List ℕ × ℕ × ℕ × ℕ)) (start : ℕ),
      checkUpperRange start certs = true →
      ∀ m, start ≤ m → m < 99840 → m + Ω m ≤ 99840
  | [], start, h, m, hsm, hm => by
    simp only [checkUpperRange, List.foldr_nil, decide_eq_true_eq] at h
    omega
  | (ps, q, fuel, r) :: rest, start, h, m, hsm, hm => by
    simp only [checkUpperRange, List.foldr_cons, upperStep, Bool.and_eq_true] at h
    by_cases heq : m = start
    · subst heq
      exact checkUpperEntry_spec h.1
    · exact checkUpperRange_spec rest (start + 1) h.2 m (by omega) hm

private def upperCerts : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([3, 5, 5, 11, 11, 11], 1, 0, 9),
  ([2], 49913, 0, 13),
  ([7], 14261, 0, 12),
  ([2, 2, 3, 3], 2773, 0, 8),
  ([], 99829, 0, 11),
  ([2, 5], 9983, 0, 8),
  ([3], 33277, 1, 8),
  ([2, 2, 2], 12479, 1, 5),
  ([], 99833, 1, 7),
  ([2, 3, 7], 2377, 2, 3),
  ([5], 19967, 3, 4),
  ([2, 2, 11], 2269, 23, 1),
  ([3, 3], 11093, 52, 1),
  ([2], 49919, 111, 1),
  ([], 99839, 157, 1)
]

private lemma checkUpperRange_99825 : checkUpperRange 99825 upperCerts = true := by
  decide

private lemma isBarrier_99840 : IsBarrier (fun m => (Ω m : ℝ)) 99840 := by
  rw [isBarrier_bigOmega_iff]
  intro m hm
  by_cases h0 : m = 0
  · subst h0
    simp
  · by_cases hsmall : m ≤ 99824
    · have hom : Ω m ≤ 16 :=
        cardFactors_le_of_lt_pow h0 (by omega) (fun p hp _ => hp.two_le) (by omega)
      omega
    · exact checkUpperRange_spec upperCerts 99825 checkUpperRange_99825 m (by omega) hm

private lemma length_le_cardFactors_natProd :
    ∀ {l : List ℕ}, (∀ a ∈ l, 2 ≤ a) → l.length ≤ Ω (natProd l) ∧ natProd l ≠ 0
  | [], _ => by simp [natProd]
  | a :: t, h => by
    have ha : 2 ≤ a := h a (by simp)
    have ht : ∀ b ∈ t, 2 ≤ b := fun b hb => h b (by simp [hb])
    have ⟨ih_le, ih_ne⟩ := length_le_cardFactors_natProd ht
    have ha_pos : 0 < Ω a := cardFactors_pos_iff_one_lt.mpr (by omega)
    refine ⟨?_, Nat.mul_ne_zero (by omega) ih_ne⟩
    simp only [natProd, List.foldr_cons, List.length_cons]
    change t.length + 1 ≤ Ω (a * natProd t)
    rw [cardFactors_mul (by omega) ih_ne]
    omega

private def coverStep (l : List ℕ) (f : ℕ → Bool) (cur : ℕ) : Bool :=
  l.all (fun a => decide (2 ≤ a)) &&
  decide (natProd l < cur) &&
  f (max cur (natProd l + l.length))

private def checkCover (cur : ℕ) (ws : List (List ℕ)) : Bool :=
  ws.foldr coverStep (fun c => decide (100000 ≤ c)) cur

private lemma checkCover_spec :
    ∀ (ws : List (List ℕ)) (cur : ℕ),
      checkCover cur ws = true →
      ∀ n, cur ≤ n → n < 100000 → ∃ m < n, n < m + Ω m
  | [], cur, h, n, hcn, hn => by
    simp only [checkCover, List.foldr_nil, decide_eq_true_eq] at h
    omega
  | l :: rest, cur, h, n, hcn, hn => by
    simp only [checkCover, List.foldr_cons, coverStep, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨hall, hlt⟩, hrest⟩
    by_cases hcov : n < natProd l + l.length
    · refine ⟨natProd l, by omega, ?_⟩
      have hlen : l.length ≤ Ω (natProd l) := (length_le_cardFactors_natProd hall).1
      omega
    · exact checkCover_spec rest (max cur (natProd l + l.length)) hrest n (by omega) hn

private def lowerWitnesses : List (List ℕ) := [
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13],
  [2, 5, 5, 1997],
  [2, 2, 3, 53, 157],
  [2, 2, 2, 2, 79, 79],
  [2, 2, 5, 4993],
  [2, 7, 7, 1019],
  [2, 2, 2, 3, 3, 19, 73],
  [2, 3, 5, 3329],
  [3, 3, 3, 3, 3, 3, 137],
  [3, 13, 13, 197],
  [2, 3, 3, 31, 179],
  [3, 5, 6659],
  [59, 1693],
  [2, 2, 2, 2, 3, 2081],
  [2, 2, 13, 17, 113],
  [2, 2, 2, 12487],
  [3, 7, 67, 71],
  [2, 2, 3, 3, 3, 5, 5, 37],
  [2, 2, 2, 2, 2, 2, 7, 223],
  [2, 5, 97, 103],
  [2, 2, 2, 3, 23, 181],
  [2, 2, 24979],
  [2, 3, 3, 7, 13, 61],
  [2, 2, 2, 2, 5, 1249],
  [2, 2, 3, 11, 757],
  [2, 2, 2, 12491],
  [2, 3, 5, 3331],
  [2, 2, 7, 43, 83],
  [2, 2, 2, 2, 2, 3, 3, 347],
  [2, 2, 5, 19, 263],
  [2, 2, 2, 13, 31, 31],
  [2, 2, 3, 8329],
  [2, 5, 5, 1999],
  [2, 2, 2, 2, 6247],
  [2, 3, 3, 3, 3, 617],
  [2, 23, 41, 53],
  [2, 2, 2, 3, 5, 7, 7, 17],
  [2, 3, 16661],
  [2, 2, 2, 2, 2, 2, 2, 11, 71],
  [3, 5, 5, 31, 43],
  [2, 3, 19, 877],
  [3, 3, 3, 7, 23, 23],
  [2, 2, 2, 2, 3, 2083],
  [2, 2, 7, 3571],
  [2, 3, 3, 5, 11, 101],
  [2, 17, 17, 173],
  [2, 2, 3, 13, 641]
]

private lemma checkCover_99841 : checkCover 99841 lowerWitnesses = true := by
  decide

theorem erdos_413.variants.bigOmega_largest_barrier_lt_100k :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840 := by
  refine ⟨⟨by norm_num, isBarrier_99840⟩, ?_⟩
  intro n hn
  rcases hn with ⟨hn_lt, hn_bar⟩
  by_contra hgt
  push Not at hgt
  rw [isBarrier_bigOmega_iff] at hn_bar
  have ⟨m, hm_lt, hm_gt⟩ :=
    checkCover_spec lowerWitnesses 99841 checkCover_99841 n (by omega) (by omega)
  have := hn_bar m hm_lt
  omega

end OpenProofs.Erdos413
