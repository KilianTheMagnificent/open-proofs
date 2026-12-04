import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

/-!
# Base prime-counting bound `Nat.primeCounting' 100000 < 10000`

Helper module for `OpenProofs.OeisA100475.conjecture_false`, proving `Nat.primeCounting' 100000 < 10000`
via a 210-wheel sieve over primes `≤ 313` split into 24 shallow kernel-verified chunks.
-/

open scoped BigOperators

namespace OpenProofs.Lib

/- ## Section 2: Base case `Nat.primeCounting' 100000 < 10000` -/

private def o100475_cop210 : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139,
   143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

private def o100475_ps313 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283, 293, 307, 311, 313]

private def o100475_smallPrimes : List ℕ :=
  [2, 3, 5, 7] ++ o100475_ps313

private def o100475_survBlock (q : ℕ) : List ℕ :=
  (o100475_cop210.map (fun r => 210 * q + r)).filter
    (fun n => decide (n < 100000) && o100475_ps313.all (fun d => n % d != 0))

private def o100475_chunk20 (a : ℕ) : ℕ :=
  ((List.range 20).map (fun i => (o100475_survBlock (a + i)).length)).sum

private lemma o100475_smallPrimes_len : o100475_smallPrimes.length = 65 := by decide +kernel

private lemma o100475_ps313_bounds :
    o100475_ps313.all (fun d => decide (11 ≤ d) && decide (d < 314)) = true := by decide +kernel

private lemma o100475_cop210_complete :
    (List.range 7).all (fun a => (List.range 30).all (fun b =>
      let r := 30 * a + b
      decide (r % 2 = 0) || decide (r % 3 = 0) || decide (r % 5 = 0) || decide (r % 7 = 0) ||
        decide (r ∈ o100475_cop210))) = true := by decide +kernel

private lemma o100475_smallPrimes_complete :
    (List.range 11).all (fun a => (List.range 30).all (fun b =>
      let n := 30 * a + b
      decide (314 ≤ n) || decide (n < 2) || decide (n ∈ o100475_smallPrimes) ||
        [2, 3, 5, 7, 11, 13, 17].any (fun d => decide (d < n) && n % d == 0))) = true := by
  decide +kernel

private lemma o100475_c0 : o100475_chunk20 0 ≤ 510 := by decide +kernel
private lemma o100475_c1 : o100475_chunk20 20 ≤ 477 := by decide +kernel
private lemma o100475_c2 : o100475_chunk20 40 ≤ 453 := by decide +kernel
private lemma o100475_c3 : o100475_chunk20 60 ≤ 435 := by decide +kernel
private lemma o100475_c4 : o100475_chunk20 80 ≤ 421 := by decide +kernel
private lemma o100475_c5 : o100475_chunk20 100 ≤ 421 := by decide +kernel
private lemma o100475_c6 : o100475_chunk20 120 ≤ 413 := by decide +kernel
private lemma o100475_c7 : o100475_chunk20 140 ≤ 404 := by decide +kernel
private lemma o100475_c8 : o100475_chunk20 160 ≤ 400 := by decide +kernel
private lemma o100475_c9 : o100475_chunk20 180 ≤ 394 := by decide +kernel
private lemma o100475_c10 : o100475_chunk20 200 ≤ 388 := by decide +kernel
private lemma o100475_c11 : o100475_chunk20 220 ≤ 392 := by decide +kernel
private lemma o100475_c12 : o100475_chunk20 240 ≤ 384 := by decide +kernel
private lemma o100475_c13 : o100475_chunk20 260 ≤ 392 := by decide +kernel
private lemma o100475_c14 : o100475_chunk20 280 ≤ 372 := by decide +kernel
private lemma o100475_c15 : o100475_chunk20 300 ≤ 375 := by decide +kernel
private lemma o100475_c16 : o100475_chunk20 320 ≤ 376 := by decide +kernel
private lemma o100475_c17 : o100475_chunk20 340 ≤ 376 := by decide +kernel
private lemma o100475_c18 : o100475_chunk20 360 ≤ 366 := by decide +kernel
private lemma o100475_c19 : o100475_chunk20 380 ≤ 377 := by decide +kernel
private lemma o100475_c20 : o100475_chunk20 400 ≤ 365 := by decide +kernel
private lemma o100475_c21 : o100475_chunk20 420 ≤ 371 := by decide +kernel
private lemma o100475_c22 : o100475_chunk20 440 ≤ 376 := by decide +kernel
private lemma o100475_c23 : o100475_chunk20 460 ≤ 290 := by decide +kernel

private lemma o100475_sum_range_eq_list (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

private lemma o100475_sum_range_mul20 (f : ℕ → ℕ) (k : ℕ) :
    ∑ q ∈ Finset.range (20 * k), f q =
      ∑ j ∈ Finset.range k, ((List.range 20).map (fun i => f (20 * j + i))).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (n := k)]
    rw [o100475_sum_range_eq_list (fun i => f (20 * k + i)) 20]

private lemma o100475_prime_not_dvd_of_lt {p d : ℕ} (hp : p.Prime) (hd2 : 2 ≤ d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma o100475_prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (hlt : p < 314) :
    p ∈ o100475_smallPrimes := by
  have h1 := List.all_eq_true.mp o100475_smallPrimes_complete (p / 30) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (p % 30) (List.mem_range.mpr (Nat.mod_lt p (by omega)))
  rw [Nat.div_add_mod] at h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h2
  rcases h2 with ((hge | hlt2) | hmem) | ⟨d, hd, hdp, hdmod⟩
  · omega
  · have := hp.two_le; omega
  · exact hmem
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    exact absurd hdmod (o100475_prime_not_dvd_of_lt hp hd2 hdp)

private lemma o100475_prime_mem_survBlock {p : ℕ} (hp : p.Prime) (hge : 314 ≤ p) (hlt : p < 100000) :
    p ∈ o100475_survBlock (p / 210) := by
  have hq : 210 * (p / 210) + p % 210 = p := Nat.div_add_mod p 210
  have hmod_eq : ∀ d : ℕ, d ∣ 210 → (p % 210) % d = p % d := fun d hd =>
    Nat.mod_mod_of_dvd p hd
  set r := p % 210
  have hr_lt : r < 210 := Nat.mod_lt p (by decide)
  have hr_cop : r ∈ o100475_cop210 := by
    have h1 := List.all_eq_true.mp o100475_cop210_complete (r / 30) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (r % 30) (List.mem_range.mpr (Nat.mod_lt r (by omega)))
    rw [Nat.div_add_mod] at h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with (((h2m | h3m) | h5m) | h7m) | hmem
    · rw [hmod_eq 2 (by decide)] at h2m
      exact absurd h2m (o100475_prime_not_dvd_of_lt hp (by omega) (by omega))
    · rw [hmod_eq 3 (by decide)] at h3m
      exact absurd h3m (o100475_prime_not_dvd_of_lt hp (by omega) (by omega))
    · rw [hmod_eq 5 (by decide)] at h5m
      exact absurd h5m (o100475_prime_not_dvd_of_lt hp (by omega) (by omega))
    · rw [hmod_eq 7 (by decide)] at h7m
      exact absurd h7m (o100475_prime_not_dvd_of_lt hp (by omega) (by omega))
    · exact hmem
  rw [o100475_survBlock, List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨r, hr_cop, hq⟩, ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hlt, fun d hd => ?_⟩
  have hdb := List.all_eq_true.mp o100475_ps313_bounds d hd
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hdb
  rw [bne_iff_ne]
  exact o100475_prime_not_dvd_of_lt hp (by omega) (by omega)

theorem o100475_primeCounting'_100000_lt : Nat.primeCounting' 100000 < 10000 := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  have hsub : Nat.primesBelow 100000 ⊆
      o100475_smallPrimes.toFinset ∪
        (Finset.range 480).biUnion (fun q => (o100475_survBlock q).toFinset) := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    rw [Finset.mem_union]
    by_cases hlt : p < 314
    · exact Or.inl (List.mem_toFinset.mpr (o100475_prime_mem_smallPrimes hp.2 hlt))
    · right
      rw [Finset.mem_biUnion]
      refine ⟨p / 210, Finset.mem_range.mpr (by omega), ?_⟩
      exact List.mem_toFinset.mpr (o100475_prime_mem_survBlock hp.2 (by omega) hp.1)
  have hcard : (Nat.primesBelow 100000).card ≤
      o100475_smallPrimes.length + ∑ q ∈ Finset.range 480, (o100475_survBlock q).length := by
    calc (Nat.primesBelow 100000).card
        ≤ (o100475_smallPrimes.toFinset ∪
            (Finset.range 480).biUnion (fun q => (o100475_survBlock q).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ o100475_smallPrimes.toFinset.card +
            ((Finset.range 480).biUnion (fun q => (o100475_survBlock q).toFinset)).card :=
          Finset.card_union_le _ _
      _ ≤ o100475_smallPrimes.length +
            ∑ q ∈ Finset.range 480, (o100475_survBlock q).toFinset.card :=
          Nat.add_le_add (List.toFinset_card_le _) Finset.card_biUnion_le
      _ ≤ o100475_smallPrimes.length +
            ∑ q ∈ Finset.range 480, (o100475_survBlock q).length :=
          Nat.add_le_add_left (Finset.sum_le_sum fun q _ => List.toFinset_card_le _) _
  have hsum480 : ∑ q ∈ Finset.range 480, (o100475_survBlock q).length ≤ 9862 := by
    rw [show (480 : ℕ) = 20 * 24 by rfl, o100475_sum_range_mul20]
    let bounds : List ℕ :=
      [510, 477, 453, 435, 421, 421, 413, 404, 400, 394, 388, 392,
       384, 392, 372, 375, 376, 376, 366, 377, 365, 371, 376, 290]
    have hbound : ∑ j ∈ Finset.range 24, o100475_chunk20 (20 * j) ≤
        ∑ j ∈ Finset.range 24, bounds.getD j 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      interval_cases j
      · exact o100475_c0
      · exact o100475_c1
      · exact o100475_c2
      · exact o100475_c3
      · exact o100475_c4
      · exact o100475_c5
      · exact o100475_c6
      · exact o100475_c7
      · exact o100475_c8
      · exact o100475_c9
      · exact o100475_c10
      · exact o100475_c11
      · exact o100475_c12
      · exact o100475_c13
      · exact o100475_c14
      · exact o100475_c15
      · exact o100475_c16
      · exact o100475_c17
      · exact o100475_c18
      · exact o100475_c19
      · exact o100475_c20
      · exact o100475_c21
      · exact o100475_c22
      · exact o100475_c23
    exact hbound.trans (by decide)
  have hs := o100475_smallPrimes_len
  omega


end OpenProofs.Lib
