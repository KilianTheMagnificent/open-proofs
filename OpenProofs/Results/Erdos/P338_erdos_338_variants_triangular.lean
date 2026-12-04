import FormalConjectures.ErdosProblems.«338»
import OpenProofs.Lib.SiegelTheorem
import OpenProofs.Lib.TernaryQuadraticReduction
import OpenProofs.Lib.BinaryQuadForms

/-!
# `Erdos338.erdos_338.variants.triangular`

Upstream: `Erdos338.erdos_338.variants.triangular` (category research solved), `FormalConjectures/ErdosProblems/338.lean` line 198.
Proof idea: Writing a natural number `n` as a sum of three (distinct) triangular numbers is
equivalent to writing `8 n + 3` as a sum of three (distinct) odd squares. For the lower bound
`≥ 3`, any integer `n ≡ 8 (mod 9)` satisfies `8 n + 1 ≡ 2 (mod 9)` (never a square) and
`8 n + 2 ≡ 3 (mod 9)` (never a sum of two squares), so infinitely many integers are not sums of at
most two triangular numbers, forcing both `basisOrder` and `restrictedOrder` to be at least `3`.
For the upper bound `restrictedOrder ≤ 3` (hence also `basisOrder ≤ 3`), we combine our library
proofs of Siegel's lower bound `L(1, χ_m) ≫ m^(-1/10)` (`OpenProofs.Lib.SiegelTheorem`), the
hyperbola-and-box lower bound `|𝒢₀(m)| ≫ (φ(m)/m) (√m / 2^ω(m)) L(1, χ_m)` on genus-0 reduced
binary quadratic forms of discriminant `-m` (`OpenProofs.Lib.BinaryQuadForms`), and the
Minkowski-Hermite ternary embedding showing that every genus-0 form yields a sum of three odd
squares and `|𝒢₀(m)| > 2 · 2^ω(m)` forces a representation by three distinct odd squares
(`OpenProofs.Lib.TernaryQuadraticReduction`). Together these yield Gauss's Eureka theorem for all
`N ≡ 3 (mod 8)` and distinctness for all square-free `m ≥ M₀` with `m ≡ 3 (mod 8)`. For arbitrary
large `8 n + 3 = m f²` with `m` square-free and `f` odd, either `m ≥ M₀` (scale the distinct
representation of `m` by `f`) or `m < M₀` and `f` is large, in which case we decompose `f = p² + q² + r² + s²`
with `p` near `√f` (via Gauss's Eureka theorem on `(f - p²) / 4^e ≡ 3 (mod 8)`) and apply an integer
Euler-Rodrigues quaternion rotation of norm `f²` to a representation of `m` to separate any
repeated coordinates into three strictly distinct positive odd squares.
-/

open Filter
open Erdos338
open OpenProofs.Lib

namespace OpenProofs.Erdos338

private abbrev e338Tri : Set ℕ := Set.range fun k : ℕ ↦ k * (k + 1) / 2

/- ### Part A: Lower bound (`basisOrder ≥ 3` and `restrictedOrder ≥ 3`) -/

private lemma e338Tri_mul_eight_add_one {t : ℕ} (ht : t ∈ e338Tri) :
    ∃ u : ℕ, u ^ 2 = 8 * t + 1 := by
  obtain ⟨k, rfl⟩ := ht
  refine ⟨2 * k + 1, ?_⟩
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  have h2t : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' heven
  have h8t : 8 * (k * (k + 1) / 2) = 4 * (k * (k + 1)) := by omega
  rw [h8t]; ring

private lemma e338Tri_sq_mod_nine (u : ℕ) :
    u ^ 2 % 9 = 0 ∨ u ^ 2 % 9 = 1 ∨ u ^ 2 % 9 = 4 ∨ u ^ 2 % 9 = 7 := by
  have h : u ^ 2 % 9 = (u % 9) ^ 2 % 9 := by rw [sq, sq, Nat.mul_mod]
  rw [h]
  have hu : u % 9 < 9 := Nat.mod_lt u (by decide)
  interval_cases (u % 9) <;> decide

private lemma e338Tri_not_sum_le_two (S : Multiset ℕ)
    (hS : ∀ x ∈ S, x ∈ e338Tri) (hcard : S.card ≤ 2) :
    S.sum % 9 ≠ 8 := by
  rcases Quotient.exists_rep S with ⟨L, rfl⟩
  change L.length ≤ 2 at hcard
  change L.sum % 9 ≠ 8
  have hL : ∀ x ∈ L, x ∈ e338Tri := fun x hx => hS x (Multiset.mem_coe.mpr hx)
  match L with
  | [] => simp
  | [x] =>
    obtain ⟨u, hu⟩ := e338Tri_mul_eight_add_one (hL x (by simp))
    have hmod := e338Tri_sq_mod_nine u
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  | [x, y] =>
    obtain ⟨u, hu⟩ := e338Tri_mul_eight_add_one (hL x (by simp))
    obtain ⟨v, hv⟩ := e338Tri_mul_eight_add_one (hL y (by simp))
    have hmu := e338Tri_sq_mod_nine u
    have hmv := e338Tri_sq_mod_nine v
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  | _ :: _ :: _ :: _ =>
    simp at hcard

/- ### Part B: Square-free factorization and Gauss's Eureka theorem for all `N ≡ 3 (mod 8)` -/

private lemma e338Tri_sqfree_factor (N : ℕ) (hN : N ≠ 0) :
    ∃ m f : ℕ, Squarefree m ∧ 0 < f ∧ N = m * f ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsf : Squarefree N
    · exact ⟨N, 1, hsf, one_pos, by ring⟩
    · simp only [Squarefree, not_forall] at hsf
      obtain ⟨p, hp2, hnu⟩ := hsf
      have hp0 : p ≠ 0 := fun h0 => by
        rw [h0, mul_zero, zero_dvd_iff] at hp2; exact hN hp2
      have hp1 : p ≠ 1 := fun h1 => hnu (by rw [h1]; exact isUnit_one)
      have hp_ge2 : 2 ≤ p := by omega
      let N' := N / (p * p)
      have hN_eq : N = N' * (p * p) := (Nat.div_mul_cancel hp2).symm
      have hN'_ne : N' ≠ 0 := fun h0 => by rw [h0, zero_mul] at hN_eq; exact hN hN_eq
      have hN'_lt : N' < N := by
        have h4 : 4 ≤ p * p := by nlinarith
        have hpos : 0 < N' := Nat.pos_of_ne_zero hN'_ne
        nlinarith
      obtain ⟨m, f', hmsf, hf'pos, hN'eq⟩ := ih N' hN'_lt hN'_ne
      refine ⟨m, f' * p, hmsf, mul_pos hf'pos (by omega), ?_⟩
      rw [hN_eq, hN'eq]; ring

private lemma e338Tri_odd_sq_mod_eight {f : ℕ} (hf : Odd f) : f ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hf
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self k).two_dvd
  omega

private lemma e338Tri_sqfree_mod_eight {N m f : ℕ} (hN : N % 8 = 3) (heq : N = m * f ^ 2) :
    Odd f ∧ m % 8 = 3 := by
  have hf_odd : Odd f := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ f := by omega
    obtain ⟨k, rfl⟩ := h2
    have : N = 4 * (m * k ^ 2) := by rw [heq]; ring
    omega
  have hf2 : f ^ 2 % 8 = 1 := e338Tri_odd_sq_mod_eight hf_odd
  have hm8 : m % 8 = 3 := by
    have h1 : N % 8 = (m % 8 * (f ^ 2 % 8)) % 8 := by rw [heq, Nat.mul_mod]
    rw [hN, hf2, mul_one, Nat.mod_mod] at h1
    omega
  exact ⟨hf_odd, hm8⟩

private lemma e338Tri_gauss_eureka_sqfree {m : ℕ} (hm8 : m % 8 = 3) (hsf : Squarefree m) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  by_cases hm3 : m = 3
  · subst hm3
    exact ⟨1, 1, 1, odd_one, odd_one, odd_one, by norm_num⟩
  · have hm3_lt : 3 < m := by omega
    have : NeZero m := ⟨by omega⟩
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hLpos : 0 < (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re :=
      LFunction_jacobiChar_one_pos m hm_odd hsf (by omega)
    have hcard := card_genusZeroFinset_ge hm3_lt hm8 hsf
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have htot_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hLHS_pos : 0 < (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) *
        (Real.sqrt m / (2 : ℝ) ^ m.primeFactors.card) *
        (DirichletCharacter.LFunction (jacobiChar m hm_odd) 1).re := by positivity
    have hcard_posR : (0 : ℝ) < ((genusZeroFinset m).card : ℝ) := hLHS_pos.trans_le hcard
    have hcard_pos : 0 < (genusZeroFinset m).card := by exact_mod_cast hcard_posR
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hcard_pos
    exact exists_three_odd_sq_of_genusZero hm8 (mem_genusZeroFinset.mp hf)

private lemma e338Tri_gauss_eureka (N : ℕ) (hN : N % 8 = 3) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 = N := by
  obtain ⟨m, f, hmsf, _, hNeq⟩ := e338Tri_sqfree_factor N (by omega)
  obtain ⟨hf_odd, hm8⟩ := e338Tri_sqfree_mod_eight hN hNeq
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := e338Tri_gauss_eureka_sqfree hm8 hmsf
  refine ⟨a * f, b * f, c * f, ha.mul hf_odd, hb.mul hf_odd, hc.mul hf_odd, ?_⟩
  calc
    (a * f) ^ 2 + (b * f) ^ 2 + (c * f) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) * f ^ 2 := by ring
    _ = m * f ^ 2 := by rw [habc]
    _ = N := hNeq.symm

/- ### Part C: Distinct odd squares for large square-free `m ≡ 3 (mod 8)` -/

private lemma e338Tri_prime_prod_aux :
    ∀ m : ℕ, m ≠ 0 → Squarefree m →
      (4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) / (m.totient : ℝ)) ≤
        (8 : ℝ) ^ (m.primeFactors.filter (· < 69)).card * (m : ℝ) ^ (1 / 3 : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0 hsf
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      let q := m / p
      have hmq : m = p * q := (Nat.mul_div_cancel' hpm).symm
      have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmq; exact hm0 hmq
      have hcop : Nat.Coprime p q := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hpdvd
        exact hp.not_isUnit (hsf p (by rw [hmq]; exact mul_dvd_mul_left p hpdvd))
      have hq_sf : Squarefree q := hsf.squarefree_of_dvd (by rw [hmq]; exact dvd_mul_left q p)
      have hq_lt : q < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        rw [hmq]; nlinarith
      have hih := ih q hq_lt hq0 hq_sf
      have hp_not_mem : p ∉ q.primeFactors := by
        rw [Nat.mem_primeFactors]; rintro ⟨_, hpd, _⟩
        exact hp.not_isUnit (hsf p (by rw [hmq]; exact mul_dvd_mul_left p hpd))
      have hpf : m.primeFactors = insert p q.primeFactors := by
        rw [hmq, Nat.Coprime.primeFactors_mul hcop, hp.primeFactors, Finset.singleton_union]
      have hpf_card : m.primeFactors.card = q.primeFactors.card + 1 := by
        rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
      have htot : m.totient = (p - 1) * q.totient := by
        rw [hmq, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hp.two_le; omega)
      have hqtot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0))
      have hLHS : (4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) / (m.totient : ℝ)) =
          (4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            ((4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) / (q.totient : ℝ))) := by
        rw [hpf_card, pow_succ, htot, hmq]
        push_cast
        field_simp [hp1_pos.ne', hqtot_pos.ne']
      have hrpow : (m : ℝ) ^ (1 / 3 : ℝ) = (p : ℝ) ^ (1 / 3 : ℝ) * (q : ℝ) ^ (1 / 3 : ℝ) := by
        rw [hmq, Nat.cast_mul, Real.mul_rpow hp_pos.le hq_pos.le]
      rw [hLHS, hrpow]
      by_cases hp69 : p < 69
      · have hfilt : (m.primeFactors.filter (· < 69)).card =
            (q.primeFactors.filter (· < 69)).card + 1 := by
          rw [hpf, Finset.filter_insert, if_pos hp69,
            Finset.card_insert_of_notMem (fun h => hp_not_mem (Finset.mem_filter.mp h).1)]
        have hp_le8 : 4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 8 * (p : ℝ) ^ (1 / 3 : ℝ) := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            have := hp.two_le; rw [Nat.cast_sub (by omega), Nat.cast_one]
          have h1 : 4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 8 := by
            rw [div_le_iff₀ hp1_pos, hp1_eq]; linarith
          have h2 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          nlinarith
        rw [hfilt, pow_succ]
        calc
          (4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
              ((4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) / (q.totient : ℝ)))
              ≤ (8 * (p : ℝ) ^ (1 / 3 : ℝ)) *
                  ((8 : ℝ) ^ (q.primeFactors.filter (· < 69)).card * (q : ℝ) ^ (1 / 3 : ℝ)) :=
                mul_le_mul hp_le8 hih (by positivity) (by positivity)
          _ = (8 : ℝ) ^ (q.primeFactors.filter (· < 69)).card * 8 *
                ((p : ℝ) ^ (1 / 3 : ℝ) * (q : ℝ) ^ (1 / 3 : ℝ)) := by ring
      · have hfilt : (m.primeFactors.filter (· < 69)).card =
            (q.primeFactors.filter (· < 69)).card := by
          rw [hpf, Finset.filter_insert, if_neg hp69]
        have hp_le_rpow : 4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := by
          have hp_ge69 : (69 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 69 ≤ p)
          have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            have := hp.two_le; rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hcube : (4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 3 ≤ ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
            have hr3 : ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (p : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
            rw [hr3, div_pow, div_le_iff₀ (pow_pos hp1_pos 3), hp1_eq]
            have hpoly : 0 ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 67) + 3 * (p : ℝ) - 1 := by nlinarith
            have hdiff : (p : ℝ) * ((p : ℝ) - 1) ^ 3 - (4 * (p : ℝ)) ^ 3 =
                (p : ℝ) * ((p : ℝ) ^ 2 * ((p : ℝ) - 67) + 3 * (p : ℝ) - 1) := by ring
            nlinarith
          exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hp_pos.le _)
            (by norm_num : 3 ≠ 0)).mp hcube
        rw [hfilt]
        calc
          (4 * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
              ((4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) / (q.totient : ℝ)))
              ≤ (p : ℝ) ^ (1 / 3 : ℝ) *
                  ((8 : ℝ) ^ (q.primeFactors.filter (· < 69)).card * (q : ℝ) ^ (1 / 3 : ℝ)) :=
                mul_le_mul hp_le_rpow hih (by positivity) (by positivity)
          _ = (8 : ℝ) ^ (q.primeFactors.filter (· < 69)).card *
                ((p : ℝ) ^ (1 / 3 : ℝ) * (q : ℝ) ^ (1 / 3 : ℝ)) := by ring

private lemma e338Tri_prime_prod_bound {m : ℕ} (hm0 : m ≠ 0) (hsf : Squarefree m) :
    (4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) / (m.totient : ℝ)) ≤
      (8 : ℝ) ^ 69 * (m : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 := e338Tri_prime_prod_aux m hm0 hsf
  have hcard : (m.primeFactors.filter (· < 69)).card ≤ 69 := by
    have hsub : m.primeFactors.filter (· < 69) ⊆ Finset.range 69 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hpow : (8 : ℝ) ^ (m.primeFactors.filter (· < 69)).card ≤ (8 : ℝ) ^ 69 :=
    pow_le_pow_right₀ (by norm_num) hcard
  exact h1.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma e338Tri_exists_M0 :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → m % 8 = 3 → Squarefree m →
      ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨c, hc_pos, hSiegel⟩ := siegel_jacobiChar_lower_bound
  let B : ℝ := (8 : ℝ) ^ 70 / c + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let M₀ : ℕ := max 4 (Nat.ceil (B ^ 15) + 1)
  refine ⟨M₀, le_max_left _ _, fun m hm_ge hm8 hsf => ?_⟩
  have hm3 : 3 < m := by have := le_max_left 4 (Nat.ceil (B ^ 15) + 1); omega
  have : NeZero m := ⟨by omega⟩
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot_posR : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hL := hSiegel m hm_odd hsf (by omega)
  have hcard := card_genusZeroFinset_ge hm3 hm8 hsf
  have hprod := e338Tri_prime_prod_bound (by omega : m ≠ 0) hsf
  have hB_lt : B < (m : ℝ) ^ (1 / 15 : ℝ) := by
    have hceil : B ^ 15 < (m : ℝ) := by
      have h1 : Nat.ceil (B ^ 15) + 1 ≤ m := (le_max_right 4 _).trans hm_ge
      have h2 : B ^ 15 ≤ (Nat.ceil (B ^ 15) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (B ^ 15) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hpow : B ^ 15 < ((m : ℝ) ^ (1 / 15 : ℝ)) ^ 15 := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hm_posR.le]
      simpa using hceil
    exact (pow_lt_pow_iff_left₀ hB_pos.le (Real.rpow_nonneg hm_posR.le _)
      (by norm_num : 15 ≠ 0)).mp hpow
  have h870 : (8 : ℝ) ^ 70 / c < (m : ℝ) ^ (1 / 15 : ℝ) := by dsimp [B] at hB_lt; linarith
  have hcmp1 : (8 : ℝ) ^ 70 * (m : ℝ) ^ (1 / 3 : ℝ) < c * (m : ℝ) ^ (2 / 5 : ℝ) := by
    have h1 : (8 : ℝ) ^ 70 < c * (m : ℝ) ^ (1 / 15 : ℝ) := by
      have := (div_lt_iff₀ hc_pos).mp h870; linarith
    have h2 : (8 : ℝ) ^ 70 * (m : ℝ) ^ (1 / 3 : ℝ) <
        (c * (m : ℝ) ^ (1 / 15 : ℝ)) * (m : ℝ) ^ (1 / 3 : ℝ) :=
      mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hm_posR _)
    have hexp : (m : ℝ) ^ (1 / 15 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add hm_posR]; congr 1; norm_num
    linarith [show (c * (m : ℝ) ^ (1 / 15 : ℝ)) * (m : ℝ) ^ (1 / 3 : ℝ) =
        c * (m : ℝ) ^ (2 / 5 : ℝ) by rw [mul_assoc, hexp]]
  have hcmp2 : 8 * (4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) / (m.totient : ℝ)) <
      c * (m : ℝ) ^ (2 / 5 : ℝ) := by
    have hmul8 : 8 * ((4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) / (m.totient : ℝ))) ≤
        8 * ((8 : ℝ) ^ 69 * (m : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    have h8eq : 8 * ((8 : ℝ) ^ 69 * (m : ℝ) ^ (1 / 3 : ℝ)) =
        (8 : ℝ) ^ 70 * (m : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith
  have hsq_exp : Real.sqrt m * (m : ℝ) ^ (-(1 / 10 : ℝ)) = (m : ℝ) ^ (2 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_posR]; congr 1; norm_num
  have h4eq : ((2 : ℝ) ^ m.primeFactors.card) * ((2 : ℝ) ^ m.primeFactors.card) =
      (4 : ℝ) ^ m.primeFactors.card := by
    rw [← mul_pow]; norm_num
  have hcard_gtR : ((2 * 2 ^ m.primeFactors.card : ℕ) : ℝ) < ((genusZeroFinset m).card : ℝ) := by
    have hstep1 : 2 * (2 : ℝ) ^ m.primeFactors.card <
        (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) *
          (Real.sqrt m / (2 : ℝ) ^ m.primeFactors.card) * (c * (m : ℝ) ^ (-(1 / 10 : ℝ))) := by
      have hpos_fac : 0 < (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) / (2 : ℝ) ^ m.primeFactors.card := by
        positivity
      have hmul := mul_lt_mul_of_pos_left hcmp2 hpos_fac
      have hL_eq : (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) / (2 : ℝ) ^ m.primeFactors.card *
          (8 * (4 : ℝ) ^ m.primeFactors.card * ((m : ℝ) / (m.totient : ℝ))) =
          2 * (2 : ℝ) ^ m.primeFactors.card := by
        rw [← h4eq]
        have h2ne : (2 : ℝ) ^ m.primeFactors.card ≠ 0 := by positivity
        field_simp [hm_posR.ne', htot_posR.ne', h2ne]; ring
      have hR_eq : (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) / (2 : ℝ) ^ m.primeFactors.card *
          (c * (m : ℝ) ^ (2 / 5 : ℝ)) =
          (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) *
            (Real.sqrt m / (2 : ℝ) ^ m.primeFactors.card) * (c * (m : ℝ) ^ (-(1 / 10 : ℝ))) := by
        rw [← hsq_exp]; ring
      rw [hL_eq, hR_eq] at hmul
      exact hmul
    have hstep2 : (1 / 4 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) *
        (Real.sqrt m / (2 : ℝ) ^ m.primeFactors.card) * (c * (m : ℝ) ^ (-(1 / 10 : ℝ))) ≤
        ((genusZeroFinset m).card : ℝ) :=
      (mul_le_mul_of_nonneg_left hL (by positivity)).trans hcard
    push_cast
    exact hstep1.trans_le hstep2
  have hcard_gt : 2 * 2 ^ m.primeFactors.card < (genusZeroFinset m).card := by exact_mod_cast hcard_gtR
  exact exists_three_distinct_odd_sq_of_genusZero_card hm3 hm8 hsf (genusZeroFinset m)
    (fun f hf => mem_genusZeroFinset.mp hf) hcard_gt

/- ### Part D: Quaternion distinctness for `m * f²` with large odd `f` -/

private def e338Tri_shift_p0 (r : ℕ) : ℕ :=
  if r % 8 = 3 then 0
  else if r % 8 = 7 then 2
  else if r % 8 = 5 then
    match r % 32 with
    | 13 => 1 | 21 => 3 | 5 => 5 | _ => 7
  else
    match r % 128 with
    | 1 => 9 | 9 => 27 | 17 => 15 | 25 => 19
    | 33 => 25 | 41 => 11 | 49 => 1 | 57 => 3
    | 65 => 23 | 73 => 5 | 81 => 17 | 89 => 13
    | 97 => 7 | 105 => 21 | 113 => 31 | _ => 29

private def e338Tri_shift_e (r : ℕ) : ℕ :=
  if r % 8 = 3 ∨ r % 8 = 7 then 0
  else if r % 8 = 5 then 1
  else 2

private lemma e338Tri_mod128_shift_aux :
    ∀ r : Fin 128, r.1 % 2 = 1 →
      e338Tri_shift_p0 r.1 < 128 ∧ e338Tri_shift_e r.1 ≤ 2 ∧
        ((r.1 + 128 - (e338Tri_shift_p0 r.1) ^ 2 % 128) % 128) % (4 ^ e338Tri_shift_e r.1) = 0 ∧
        (((r.1 + 128 - (e338Tri_shift_p0 r.1) ^ 2 % 128) % 128) / (4 ^ e338Tri_shift_e r.1)) % 8 = 3 := by
  decide

private lemma e338Tri_mod128_shift :
    ∀ r < 128, r % 2 = 1 →
      ∃ p₀ < 128, ∃ e ≤ 2,
        ((r + 128 - p₀ ^ 2 % 128) % 128) % (4 ^ e) = 0 ∧
        (((r + 128 - p₀ ^ 2 % 128) % 128) / (4 ^ e)) % 8 = 3 := by
  intro r hr hodd
  obtain ⟨h1, h2, h3, h4⟩ := e338Tri_mod128_shift_aux ⟨r, hr⟩ hodd
  exact ⟨e338Tri_shift_p0 r, h1, e338Tri_shift_e r, h2, h3, h4⟩

private lemma e338Tri_near_sqrt_four_sq {f : ℕ} (hf_odd : Odd f) (hf_big : 1000000 ≤ f) :
    ∃ p q r s : ℕ,
      p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = f ∧
      s ≤ r ∧ r ≤ q ∧
      0 < q ^ 2 + r ^ 2 + s ^ 2 ∧
      q ^ 2 + r ^ 2 + s ^ 2 ≤ 1028 * p ∧
      Nat.sqrt f - 256 ≤ p := by
  let sqf := Nat.sqrt f
  have hsqf_ge : 1000 ≤ sqf := Nat.le_sqrt.mpr (by omega)
  have hsqf_le : sqf ^ 2 ≤ f := by simpa [sq, sqf] using Nat.sqrt_le f
  have hf_lt : f < (sqf + 1) ^ 2 := by simpa [sq, sqf] using Nat.lt_succ_sqrt f
  have hr_odd : (f % 128) % 2 = 1 := by
    have hfo : f % 2 = 1 := Nat.odd_iff.mp hf_odd; omega
  obtain ⟨p₀, hp₀_lt, e, he_le, hdiv, hmod8⟩ :=
    e338Tri_mod128_shift (f % 128) (Nat.mod_lt f (by decide)) hr_odd
  let base := sqf - 256
  let p := base + (p₀ + 128 - base % 128) % 128
  have hp_lo : sqf - 256 ≤ p := by dsimp [p, base]; omega
  have hp_hi : p ≤ sqf - 129 := by dsimp [p, base]; omega
  have hp_mod : p % 128 = p₀ := by dsimp [p]; omega
  have hp2_lt : p ^ 2 < f := by
    have : p ^ 2 < sqf ^ 2 := Nat.pow_lt_pow_left (by omega) two_ne_zero
    omega
  let D := f - p ^ 2
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hD_add : p ^ 2 + D = f := Nat.add_sub_of_le hp2_lt.le
  have hD_le : D ≤ 1028 * p := by
    have h1 : (sqf - 256) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo 2
    have h2 : sqf = (sqf - 256) + 256 := by omega
    have h3 : (sqf + 1) ^ 2 = (sqf - 256) ^ 2 + 514 * (sqf - 256) + 257 ^ 2 := by
      conv_lhs => rw [h2]
      ring
    have h4 : p ^ 2 + D < (sqf + 1) ^ 2 := by rw [hD_add]; exact hf_lt
    have h5 : D ≤ 514 * (sqf - 256) + 257 ^ 2 := by omega
    have h6 : 257 ^ 2 ≤ 514 * (sqf - 256) := by omega
    have h7 : 514 * (sqf - 256) ≤ 514 * p := Nat.mul_le_mul_left 514 hp_lo
    omega
  have hp2_mod : p ^ 2 % 128 = p₀ ^ 2 % 128 := by
    rw [sq, sq, Nat.mul_mod, hp_mod]
  have hD_mod : D % 128 = (f % 128 + 128 - p₀ ^ 2 % 128) % 128 := by
    have h1 : (p ^ 2 + D) % 128 = f % 128 := by rw [hD_add]
    have h2 : (p ^ 2 % 128 + D % 128) % 128 = f % 128 := by
      rw [← Nat.add_mod, h1]
    rw [hp2_mod] at h2
    have h3 : D % 128 < 128 := Nat.mod_lt D (by decide)
    have h4 : p₀ ^ 2 % 128 < 128 := Nat.mod_lt _ (by decide)
    have h5 : f % 128 < 128 := Nat.mod_lt _ (by decide)
    omega
  have h4e_dvd_D : 4 ^ e ∣ D ∧ (D / 4 ^ e) % 8 = 3 := by
    have h4e_dvd_128 : 8 * 4 ^ e ∣ 128 := by
      interval_cases e <;> decide
    obtain ⟨t, ht⟩ := h4e_dvd_128
    set rem := (f % 128 + 128 - p₀ ^ 2 % 128) % 128
    have hD_split : D = 128 * (D / 128) + rem := by
      rw [← hD_mod]; exact (Nat.div_add_mod D 128).symm
    have h128_eq : 128 = 4 ^ e * (8 * t) := by linarith
    have hd_eq : rem = 4 ^ e * (rem / 4 ^ e) := by
      have := Nat.div_add_mod rem (4 ^ e)
      omega
    have hD_fac : D = 4 ^ e * (8 * t * (D / 128) + rem / 4 ^ e) := by
      calc
        D = 128 * (D / 128) + rem := hD_split
        _ = 4 ^ e * (8 * t) * (D / 128) + 4 ^ e * (rem / 4 ^ e) :=
            congrArg₂ (· + ·) (congrArg (· * (D / 128)) h128_eq) hd_eq
        _ = 4 ^ e * (8 * t * (D / 128) + rem / 4 ^ e) := by ring
    have h4e_pos : 0 < 4 ^ e := pow_pos (by decide) e
    have hquot : D / 4 ^ e = 8 * t * (D / 128) + rem / 4 ^ e := by
      conv_lhs => rw [hD_fac]
      exact Nat.mul_div_cancel_left _ h4e_pos
    refine ⟨⟨_, hD_fac⟩, ?_⟩
    have hrearr : 8 * t * (D / 128) + rem / 4 ^ e = rem / 4 ^ e + 8 * (t * (D / 128)) := by ring
    rw [hquot, hrearr, Nat.add_mul_mod_self_left]
    exact hmod8
  obtain ⟨u, v, w, _, _, _, huvw⟩ := e338Tri_gauss_eureka (D / 4 ^ e) h4e_dvd_D.2
  have hD_sum : (2 ^ e * u) ^ 2 + (2 ^ e * v) ^ 2 + (2 ^ e * w) ^ 2 = D := by
    have h4 : (2 ^ e) ^ 2 = 4 ^ e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc
      (2 ^ e * u) ^ 2 + (2 ^ e * v) ^ 2 + (2 ^ e * w) ^ 2
          = (2 ^ e) ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2) := by ring
      _ = 4 ^ e * (D / 4 ^ e) := by rw [h4, huvw]
      _ = D := Nat.mul_div_cancel' h4e_dvd_D.1
  let t := sort3 (2 ^ e * u) (2 ^ e * v) (2 ^ e * w)
  obtain ⟨h12, h23, hsq_t, _⟩ := sort3_spec (2 ^ e * u) (2 ^ e * v) (2 ^ e * w)
  have ht_sum : t.2.2 ^ 2 + t.2.1 ^ 2 + t.1 ^ 2 = D := by
    have := hsq_t.trans hD_sum; linarith
  refine ⟨p, t.2.2, t.2.1, t.1, ?_, h12, h23, ?_, ?_, hp_lo⟩
  · linarith
  · linarith
  · linarith

private lemma e338Tri_euler_rodrigues (p x₁ x₂ x₃ a b c : ℤ) :
    ((p ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) * a + 2 * (x₁ * x₂ - p * x₃) * b +
        2 * (x₁ * x₃ + p * x₂) * c) ^ 2 +
    (2 * (x₁ * x₂ + p * x₃) * a + (p ^ 2 - x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) * b +
        2 * (x₂ * x₃ - p * x₁) * c) ^ 2 +
    (2 * (x₁ * x₃ - p * x₂) * a + 2 * (x₂ * x₃ + p * x₁) * b +
        (p ^ 2 - x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2) * c) ^ 2 =
    (p ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  ring

private lemma e338Tri_distinct_of_three_sq_pos {X Y Z : ℤ} {N : ℕ}
    (hN : N % 8 = 3) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = (N : ℤ)) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = N := by
  let a := X.natAbs
  let b := Y.natAbs
  let c := Z.natAbs
  have ha : (a : ℤ) = X := Int.natAbs_of_nonneg hX.le
  have hb : (b : ℤ) = Y := Int.natAbs_of_nonneg hY.le
  have hc : (c : ℤ) = Z := Int.natAbs_of_nonneg hZ.le
  have hab : a ≠ b := fun h => hXY (by omega)
  have hac : a ≠ c := fun h => hXZ (by omega)
  have hbc : b ≠ c := fun h => hYZ (by omega)
  have hsumN : a ^ 2 + b ^ 2 + c ^ 2 = N := by
    have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (N : ℤ) := by rw [ha, hb, hc]; exact hsum
    exact_mod_cast this
  let t := sort3 a b c
  obtain ⟨h12, h23, hsq_t, σ, hσ⟩ := sort3_spec a b c
  have ht_sum : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = N := hsq_t.trans hsumN
  obtain ⟨hx, hy, hz⟩ := odd_of_sum_three_sq_mod_eight hN ht_sum
  have hne12 : t.1 ≠ t.2.1 := by
    intro heq
    have h0 := congrFun hσ 0
    have h1 := congrFun hσ 1
    have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; exact absurd this (by decide)
    dsimp only [Function.comp_apply] at h0 h1
    have h01 : (match σ 0 with | 0 => a | 1 => b | 2 => c) =
               (match σ 1 with | 0 => a | 1 => b | 2 => c) := by
      have : t.1 = (match σ 0 with | 0 => a | 1 => b | 2 => c) := h0
      have : t.2.1 = (match σ 1 with | 0 => a | 1 => b | 2 => c) := h1
      omega
    generalize hσ0 : σ 0 = i at hne h01
    generalize hσ1 : σ 1 = j at hne h01
    fin_cases i <;> fin_cases j <;> simp_all
  have hne23 : t.2.1 ≠ t.2.2 := by
    intro heq
    have h1 := congrFun hσ 1
    have h2 := congrFun hσ 2
    have hne : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
    dsimp only [Function.comp_apply] at h1 h2
    have h12' : (match σ 1 with | 0 => a | 1 => b | 2 => c) =
                (match σ 2 with | 0 => a | 1 => b | 2 => c) := by
      have : t.2.1 = (match σ 1 with | 0 => a | 1 => b | 2 => c) := h1
      have : t.2.2 = (match σ 2 with | 0 => a | 1 => b | 2 => c) := h2
      omega
    generalize hσ1 : σ 1 = i at hne h12'
    generalize hσ2 : σ 2 = j at hne h12'
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨t.1, t.2.1, t.2.2, hx, hy, hz, lt_of_le_of_ne h12 hne12, lt_of_le_of_ne h23 hne23, ht_sum⟩

private lemma e338Tri_quad_err_bound (x₁ x₂ x₃ : ℤ) :
    let D := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
    |x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2| ≤ D ∧
    |-x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2| ≤ D ∧
    |-x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2| ≤ D ∧
    |2 * x₁ * x₂| ≤ D ∧ |2 * x₁ * x₃| ≤ D ∧ |2 * x₂ * x₃| ≤ D := by
  dsimp only
  have h12 : 2 * x₁ * x₂ ≤ x₁ ^ 2 + x₂ ^ 2 := by nlinarith [sq_nonneg (x₁ - x₂)]
  have h12' : -(x₁ ^ 2 + x₂ ^ 2) ≤ 2 * x₁ * x₂ := by nlinarith [sq_nonneg (x₁ + x₂)]
  have h13 : 2 * x₁ * x₃ ≤ x₁ ^ 2 + x₃ ^ 2 := by nlinarith [sq_nonneg (x₁ - x₃)]
  have h13' : -(x₁ ^ 2 + x₃ ^ 2) ≤ 2 * x₁ * x₃ := by nlinarith [sq_nonneg (x₁ + x₃)]
  have h23 : 2 * x₂ * x₃ ≤ x₂ ^ 2 + x₃ ^ 2 := by nlinarith [sq_nonneg (x₂ - x₃)]
  have h23' : -(x₂ ^ 2 + x₃ ^ 2) ≤ 2 * x₂ * x₃ := by nlinarith [sq_nonneg (x₂ + x₃)]
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma e338Tri_er_case_eq
    {pZ qZ rZ sZ aZ mZ fZ DZ : ℤ}
    (hpZ_pos : 0 < pZ) (haZ_pos : 1 ≤ aZ)
    (hqZ_nn : 0 ≤ qZ) (hrZ_nn : 0 ≤ rZ) (hsZ_nn : 0 ≤ sZ)
    (hsrZ : sZ ≤ rZ) (hrqZ : rZ ≤ qZ)
    (hDZ_def : DZ = qZ ^ 2 + rZ ^ 2 + sZ ^ 2) (hDZ_pos : 0 < DZ)
    (h4sqZ : pZ ^ 2 + qZ ^ 2 + rZ ^ 2 + sZ ^ 2 = fZ)
    (habcZ : aZ ^ 2 + aZ ^ 2 + aZ ^ 2 = mZ)
    (h_pq_gt : 24 * (aZ + aZ) * DZ < 2 * pZ * qZ)
    (h_p2_gt : 16 * (aZ + aZ) * (pZ * qZ + DZ) < pZ ^ 2) :
    ∃ X Y Z : ℤ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      X ^ 2 + Y ^ 2 + Z ^ 2 = mZ * fZ ^ 2 := by
  have hsum_sign : ∀ (x₁ x₂ x₃ : ℤ), x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = DZ →
      |x₁| ≤ qZ → |x₂| ≤ qZ → |x₃| ≤ qZ →
      qZ ≤ 3 * |(x₂ - x₃) - (x₃ - x₁)| →
      qZ ≤ 3 * |(x₃ - x₁) - (x₁ - x₂)| →
      qZ ≤ 3 * |(x₁ - x₂) - (x₂ - x₃)| →
      ∃ X Y Z : ℤ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
        X ^ 2 + Y ^ 2 + Z ^ 2 = mZ * fZ ^ 2 := by
    intro x₁ x₂ x₃ hxsq hx1 hx2 hx3 hg1 hg2 hg3
    let X : ℤ := (pZ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) * aZ +
        2 * (x₁ * x₂ - pZ * x₃) * aZ + 2 * (x₁ * x₃ + pZ * x₂) * aZ
    let Y : ℤ := 2 * (x₁ * x₂ + pZ * x₃) * aZ +
        (pZ ^ 2 - x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) * aZ + 2 * (x₂ * x₃ - pZ * x₁) * aZ
    let Z : ℤ := 2 * (x₁ * x₃ - pZ * x₂) * aZ +
        2 * (x₂ * x₃ + pZ * x₁) * aZ + (pZ ^ 2 - x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2) * aZ
    have hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = mZ * fZ ^ 2 := by
      have hER := e338Tri_euler_rodrigues pZ x₁ x₂ x₃ aZ aZ aZ
      change X ^ 2 + Y ^ 2 + Z ^ 2 = _ at hER
      rw [hER, show pZ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = fZ by linarith, habcZ]; ring
    obtain ⟨hb1, hb2, hb3, hb12, hb13, hb23⟩ := e338Tri_quad_err_bound x₁ x₂ x₃
    rw [hxsq] at hb1 hb2 hb3 hb12 hb13 hb23
    have hb1' := abs_le.mp hb1; have hb2' := abs_le.mp hb2; have hb3' := abs_le.mp hb3
    have hb12' := abs_le.mp hb12; have hb13' := abs_le.mp hb13; have hb23' := abs_le.mp hb23
    have hX_lin : |X - (pZ ^ 2 * aZ + 2 * pZ * aZ * (x₂ - x₃))| ≤ 3 * aZ * DZ := by
      have hdiff : X - (pZ ^ 2 * aZ + 2 * pZ * aZ * (x₂ - x₃)) =
          (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) * aZ + (2 * x₁ * x₂) * aZ + (2 * x₁ * x₃) * aZ := by
        dsimp [X]; ring
      rw [hdiff]; exact abs_le.mpr ⟨by nlinarith only [hb1', hb12', hb13', haZ_pos, hDZ_pos],
        by nlinarith only [hb1', hb12', hb13', haZ_pos, hDZ_pos]⟩
    have hY_lin : |Y - (pZ ^ 2 * aZ + 2 * pZ * aZ * (x₃ - x₁))| ≤ 3 * aZ * DZ := by
      have hdiff : Y - (pZ ^ 2 * aZ + 2 * pZ * aZ * (x₃ - x₁)) =
          (-x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) * aZ + (2 * x₁ * x₂) * aZ + (2 * x₂ * x₃) * aZ := by
        dsimp [Y]; ring
      rw [hdiff]; exact abs_le.mpr ⟨by nlinarith only [hb2', hb12', hb23', haZ_pos, hDZ_pos],
        by nlinarith only [hb2', hb12', hb23', haZ_pos, hDZ_pos]⟩
    have hZ_lin : |Z - (pZ ^ 2 * aZ + 2 * pZ * aZ * (x₁ - x₂))| ≤ 3 * aZ * DZ := by
      have hdiff : Z - (pZ ^ 2 * aZ + 2 * pZ * aZ * (x₁ - x₂)) =
          (-x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2) * aZ + (2 * x₁ * x₃) * aZ + (2 * x₂ * x₃) * aZ := by
        dsimp [Z]; ring
      rw [hdiff]; exact abs_le.mpr ⟨by nlinarith only [hb3', hb13', hb23', haZ_pos, hDZ_pos],
        by nlinarith only [hb3', hb13', hb23', haZ_pos, hDZ_pos]⟩
    have hpos_of_lin : ∀ u d : ℤ,
        |u - (pZ ^ 2 * aZ + 2 * pZ * aZ * d)| ≤ 3 * aZ * DZ → |d| ≤ 2 * qZ → 0 < u := by
      intro u d hu hd
      have hu' := abs_le.mp hu; have hd' := abs_le.mp hd
      have h1 : -(4 * aZ * (pZ * qZ)) ≤ 2 * pZ * aZ * d := by
        have hpa : 0 ≤ 2 * pZ * aZ := by positivity
        have hmul := mul_le_mul_of_nonneg_left hd'.1 hpa
        linarith
      have h2 : 4 * aZ * (pZ * qZ) + 3 * aZ * DZ < pZ ^ 2 * aZ := by
        have h16 : 32 * aZ * (pZ * qZ + DZ) < pZ ^ 2 := by linarith
        have hp2a : pZ ^ 2 ≤ pZ ^ 2 * aZ := le_mul_of_one_le_right (sq_nonneg pZ) haZ_pos
        have hnn1 : 0 ≤ aZ * (pZ * qZ) := by positivity
        have hnn2 : 0 ≤ aZ * DZ := by positivity
        linarith
      linarith
    have hx1' := abs_le.mp hx1; have hx2' := abs_le.mp hx2; have hx3' := abs_le.mp hx3
    have hX_pos : 0 < X := hpos_of_lin X (x₂ - x₃) hX_lin (abs_le.mpr ⟨by omega, by omega⟩)
    have hY_pos : 0 < Y := hpos_of_lin Y (x₃ - x₁) hY_lin (abs_le.mpr ⟨by omega, by omega⟩)
    have hZ_pos : 0 < Z := hpos_of_lin Z (x₁ - x₂) hZ_lin (abs_le.mpr ⟨by omega, by omega⟩)
    have hsep : ∀ u v d₁ d₂ : ℤ,
        |u - (pZ ^ 2 * aZ + 2 * pZ * aZ * d₁)| ≤ 3 * aZ * DZ →
        |v - (pZ ^ 2 * aZ + 2 * pZ * aZ * d₂)| ≤ 3 * aZ * DZ →
        qZ ≤ 3 * |d₁ - d₂| → u ≠ v := by
      intro u v d₁ d₂ hu hv hd
      have hu' := abs_le.mp hu; have hv' := abs_le.mp hv
      have hgap_DZ : 18 * aZ * DZ < 2 * pZ * aZ * qZ := by
        have h1 : 48 * aZ * DZ < 2 * pZ * qZ := by linarith
        have h2 : 2 * pZ * qZ ≤ (2 * pZ * qZ) * aZ := le_mul_of_one_le_right (by positivity) haZ_pos
        have h3 : 0 ≤ aZ * DZ := by positivity
        linarith
      rcases le_or_gt 0 (d₁ - d₂) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hd
        have hmul : 2 * pZ * aZ * qZ ≤ 3 * (2 * pZ * aZ * (d₁ - d₂)) := by
          have : 2 * pZ * aZ * qZ ≤ 2 * pZ * aZ * (3 * (d₁ - d₂)) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          linarith
        have : 3 * v < 3 * u := by linarith
        omega
      · rw [abs_of_neg hneg] at hd
        have hmul : 2 * pZ * aZ * qZ ≤ 3 * (2 * pZ * aZ * (d₂ - d₁)) := by
          have : 2 * pZ * aZ * qZ ≤ 2 * pZ * aZ * (3 * (d₂ - d₁)) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          linarith
        have : 3 * u < 3 * v := by linarith
        omega
    exact ⟨X, Y, Z, hX_pos, hY_pos, hZ_pos,
      hsep X Y _ _ hX_lin hY_lin hg1, hsep X Z _ _ hX_lin hZ_lin (by rw [abs_sub_comm]; exact hg3),
      hsep Y Z _ _ hY_lin hZ_lin hg2, hsum⟩
  by_cases hbranch : qZ ≤ 3 * (qZ - rZ + 2 * sZ)
  · -- Subcase 2a: `(qZ, -rZ, -sZ)`
    refine hsum_sign qZ (-rZ) (-sZ) (by linarith [hDZ_def])
      (by rw [abs_of_nonneg hqZ_nn]) (by rw [abs_neg, abs_of_nonneg hrZ_nn]; exact hrqZ)
      (by rw [abs_neg, abs_of_nonneg hsZ_nn]; omega) ?_ ?_ ?_
    · have : -rZ - -sZ - (-sZ - qZ) = qZ - rZ + 2 * sZ := by ring
      rw [this, abs_of_nonneg (by omega)]; exact hbranch
    · have : -sZ - qZ - (qZ - -rZ) = -(2 * qZ + rZ + sZ) := by ring
      rw [this, abs_neg, abs_of_nonneg (by omega)]; omega
    · have : qZ - -rZ - (-rZ - -sZ) = qZ + 2 * rZ - sZ := by ring
      rw [this, abs_of_nonneg (by omega)]; omega
  · -- Subcase 2b: `(qZ, rZ, -sZ)` where `3 * rZ > 2 * qZ`
    refine hsum_sign qZ rZ (-sZ) (by linarith [hDZ_def])
      (by rw [abs_of_nonneg hqZ_nn]) (by rw [abs_of_nonneg hrZ_nn]; exact hrqZ)
      (by rw [abs_neg, abs_of_nonneg hsZ_nn]; omega) ?_ ?_ ?_
    · have : rZ - -sZ - (-sZ - qZ) = qZ + rZ + 2 * sZ := by ring
      rw [this, abs_of_nonneg (by omega)]; omega
    · have : -sZ - qZ - (qZ - rZ) = -(2 * qZ - rZ + sZ) := by ring
      rw [this, abs_neg, abs_of_nonneg (by omega)]; omega
    · have : qZ - rZ - (rZ - -sZ) = -(2 * rZ + sZ - qZ) := by ring
      rw [this, abs_neg, abs_of_nonneg (by omega)]; omega

private lemma e338Tri_euler_rodrigues_sep
    {pZ qZ rZ sZ aZ cZ mZ fZ DZ : ℤ}
    (hpZ_ge : 5000000 * (mZ + 1) ^ 2 ≤ pZ)
    (haZ_pos : 1 ≤ aZ) (hcZ_pos : 1 ≤ cZ) (ham : aZ ≤ mZ) (hcm : cZ ≤ mZ)
    (hqZ_nn : 0 ≤ qZ) (hrZ_nn : 0 ≤ rZ) (hsZ_nn : 0 ≤ sZ)
    (hsrZ : sZ ≤ rZ) (hrqZ : rZ ≤ qZ)
    (hDZ_def : DZ = qZ ^ 2 + rZ ^ 2 + sZ ^ 2)
    (hDZ_pos : 0 < DZ) (hDZ_le : DZ ≤ 1028 * pZ)
    (h4sqZ : pZ ^ 2 + qZ ^ 2 + rZ ^ 2 + sZ ^ 2 = fZ)
    (habcZ : aZ ^ 2 + aZ ^ 2 + cZ ^ 2 = mZ) :
    ∃ X Y Z : ℤ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      X ^ 2 + Y ^ 2 + Z ^ 2 = mZ * fZ ^ 2 := by
  have hmZ_pos : 1 ≤ mZ := by omega
  have hm1_pos : 0 < (mZ + 1) ^ 2 := by nlinarith only [hmZ_pos]
  have hpZ_pos : 0 < pZ := by nlinarith only [hpZ_ge, hm1_pos]
  have h3q2 : DZ ≤ 3 * qZ ^ 2 := by
    have hr2 : rZ ^ 2 ≤ qZ ^ 2 := by nlinarith only [hrZ_nn, hrqZ]
    have hs2 : sZ ^ 2 ≤ qZ ^ 2 := by nlinarith only [hsZ_nn, hsrZ, hrqZ]
    linarith
  have hq2_le : qZ ^ 2 ≤ DZ := by nlinarith only [hDZ_def, sq_nonneg rZ, sq_nonneg sZ]
  have hqZ_pos : 0 < qZ := by nlinarith only [hDZ_pos, h3q2, hqZ_nn]
  have h_pq_gt : 24 * (aZ + cZ) * DZ < 2 * pZ * qZ := by
    have hac_le : aZ + cZ ≤ 2 * mZ := by omega
    have hac2 : (aZ + cZ) ^ 2 ≤ 4 * (mZ + 1) ^ 2 := by
      have : aZ + cZ ≤ 2 * (mZ + 1) := by omega
      nlinarith only [this, haZ_pos, hcZ_pos, hmZ_pos]
    have hstep1 : 1728 * (aZ + cZ) ^ 2 * DZ ≤ 1728 * (4 * (mZ + 1) ^ 2) * (1028 * pZ) := by
      have hmul := mul_le_mul hac2 hDZ_le hDZ_pos.le (by positivity)
      linarith
    have hstep2 : 1728 * (4 * (mZ + 1) ^ 2) * (1028 * pZ) < 4 * (5000000 * (mZ + 1) ^ 2) * pZ := by
      nlinarith only [hm1_pos, hpZ_pos]
    have hstep3 : 4 * (5000000 * (mZ + 1) ^ 2) * pZ ≤ 4 * pZ ^ 2 := by
      nlinarith only [hpZ_ge, hpZ_pos]
    have h4 : 1728 * (aZ + cZ) ^ 2 * DZ < 4 * pZ ^ 2 := by linarith
    have h3 : 4 * pZ ^ 2 * DZ ≤ 4 * pZ ^ 2 * (3 * qZ ^ 2) :=
      mul_le_mul_of_nonneg_left h3q2 (by positivity)
    have hsq_lt : (24 * (aZ + cZ) * DZ) ^ 2 < (2 * pZ * qZ) ^ 2 := by
      have h1 : 3 * (24 * (aZ + cZ) * DZ) ^ 2 = 1728 * (aZ + cZ) ^ 2 * DZ * DZ := by ring
      have h2 : 3 * (2 * pZ * qZ) ^ 2 = 4 * pZ ^ 2 * (3 * qZ ^ 2) := by ring
      have hmul : 1728 * (aZ + cZ) ^ 2 * DZ * DZ < 4 * pZ ^ 2 * DZ :=
        mul_lt_mul_of_pos_right h4 hDZ_pos
      linarith
    have hpos1 : 0 ≤ 24 * (aZ + cZ) * DZ := by positivity
    have hpos2 : 0 ≤ 2 * pZ * qZ := by positivity
    nlinarith only [hsq_lt, hpos1, hpos2]
  have h_p2_gt : 16 * (aZ + cZ) * (pZ * qZ + DZ) < pZ ^ 2 := by
    have hac_le : aZ + cZ ≤ 2 * mZ := by omega
    have hac2 : (aZ + cZ) ^ 2 ≤ 4 * (mZ + 1) ^ 2 := by
      have : aZ + cZ ≤ 2 * (mZ + 1) := by omega
      nlinarith only [this, haZ_pos, hcZ_pos, hmZ_pos]
    have hq_bound : 32 * (aZ + cZ) * qZ < pZ := by
      have hq2p : qZ ^ 2 ≤ 1028 * pZ := hq2_le.trans hDZ_le
      have h1 : (32 * (aZ + cZ) * qZ) ^ 2 = 1024 * (aZ + cZ) ^ 2 * qZ ^ 2 := by ring
      have h2 : 1024 * (aZ + cZ) ^ 2 * qZ ^ 2 ≤ 1024 * (4 * (mZ + 1) ^ 2) * (1028 * pZ) := by
        have hmul := mul_le_mul hac2 hq2p (sq_nonneg qZ) (by positivity)
        linarith
      have h3 : 1024 * (4 * (mZ + 1) ^ 2) * (1028 * pZ) < (5000000 * (mZ + 1) ^ 2) * pZ := by
        nlinarith only [hm1_pos, hpZ_pos]
      have h4 : (5000000 * (mZ + 1) ^ 2) * pZ ≤ pZ ^ 2 := by nlinarith only [hpZ_ge, hpZ_pos]
      have hsq : (32 * (aZ + cZ) * qZ) ^ 2 < pZ ^ 2 := by linarith
      nlinarith only [hsq, haZ_pos, hcZ_pos, hqZ_nn, hpZ_pos]
    have h1 : 32 * (aZ + cZ) * (pZ * qZ) < pZ ^ 2 := by
      have : 32 * (aZ + cZ) * (pZ * qZ) = (32 * (aZ + cZ) * qZ) * pZ := by ring
      nlinarith only [this, hq_bound, hpZ_pos]
    have h2 : 32 * (aZ + cZ) * DZ < pZ ^ 2 := by
      have hac_m2 : aZ + cZ ≤ 2 * (mZ + 1) ^ 2 := by nlinarith only [hac_le, hmZ_pos]
      have hstep : 32 * (aZ + cZ) * DZ ≤ 32 * (2 * (mZ + 1) ^ 2) * (1028 * pZ) := by
        have hmul := mul_le_mul hac_m2 hDZ_le hDZ_pos.le (by positivity)
        linarith
      have hstep2 : 32 * (2 * (mZ + 1) ^ 2) * (1028 * pZ) < (5000000 * (mZ + 1) ^ 2) * pZ := by
        nlinarith only [hm1_pos, hpZ_pos]
      have hstep3 : (5000000 * (mZ + 1) ^ 2) * pZ ≤ pZ ^ 2 := by nlinarith only [hpZ_ge, hpZ_pos]
      linarith
    linarith
  by_cases hac : aZ ≠ cZ
  · -- Case 1: `aZ ≠ cZ`, choose `(x₁, x₂, x₃) = (qZ, rZ, -sZ)`
    let x₁ : ℤ := qZ; let x₂ : ℤ := rZ; let x₃ : ℤ := -sZ
    let X : ℤ := (pZ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) * aZ +
        2 * (x₁ * x₂ - pZ * x₃) * aZ + 2 * (x₁ * x₃ + pZ * x₂) * cZ
    let Y : ℤ := 2 * (x₁ * x₂ + pZ * x₃) * aZ +
        (pZ ^ 2 - x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) * aZ + 2 * (x₂ * x₃ - pZ * x₁) * cZ
    let Z : ℤ := 2 * (x₁ * x₃ - pZ * x₂) * aZ +
        2 * (x₂ * x₃ + pZ * x₁) * aZ + (pZ ^ 2 - x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2) * cZ
    have hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = mZ * fZ ^ 2 := by
      have hER := e338Tri_euler_rodrigues pZ x₁ x₂ x₃ aZ aZ cZ
      have hxsq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = qZ ^ 2 + rZ ^ 2 + sZ ^ 2 := by dsimp [x₁, x₂, x₃]; ring
      change X ^ 2 + Y ^ 2 + Z ^ 2 = _ at hER
      rw [hER, show pZ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = fZ by linarith, habcZ]; ring
    have hD_eq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = DZ := by dsimp [x₁, x₂, x₃]; linarith [hDZ_def]
    obtain ⟨hb1, hb2, hb3, hb12, hb13, hb23⟩ := e338Tri_quad_err_bound x₁ x₂ x₃
    rw [hD_eq] at hb1 hb2 hb3 hb12 hb13 hb23
    have hb1' := abs_le.mp hb1; have hb2' := abs_le.mp hb2; have hb3' := abs_le.mp hb3
    have hb12' := abs_le.mp hb12; have hb13' := abs_le.mp hb13; have hb23' := abs_le.mp hb23
    have hX_lin : |X - (pZ ^ 2 * aZ + 2 * pZ * (rZ * cZ + sZ * aZ))| ≤ 2 * (aZ + cZ) * DZ := by
      have hdiff : X - (pZ ^ 2 * aZ + 2 * pZ * (rZ * cZ + sZ * aZ)) =
          (x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) * aZ + (2 * x₁ * x₂) * aZ + (2 * x₁ * x₃) * cZ := by
        dsimp [X, x₁, x₂, x₃]; ring
      rw [hdiff]; exact abs_le.mpr ⟨by nlinarith only [hb1', hb12', hb13', haZ_pos, hcZ_pos, hDZ_pos],
        by nlinarith only [hb1', hb12', hb13', haZ_pos, hcZ_pos, hDZ_pos]⟩
    have hY_lin : |Y - (pZ ^ 2 * aZ + 2 * pZ * (-sZ * aZ - qZ * cZ))| ≤ 2 * (aZ + cZ) * DZ := by
      have hdiff : Y - (pZ ^ 2 * aZ + 2 * pZ * (-sZ * aZ - qZ * cZ)) =
          (-x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) * aZ + (2 * x₁ * x₂) * aZ + (2 * x₂ * x₃) * cZ := by
        dsimp [Y, x₁, x₂, x₃]; ring
      rw [hdiff]; exact abs_le.mpr ⟨by nlinarith only [hb2', hb12', hb23', haZ_pos, hcZ_pos, hDZ_pos],
        by nlinarith only [hb2', hb12', hb23', haZ_pos, hcZ_pos, hDZ_pos]⟩
    have hZ_lin : |Z - (pZ ^ 2 * cZ + 2 * pZ * ((qZ - rZ) * aZ))| ≤ 2 * (aZ + cZ) * DZ := by
      have hdiff : Z - (pZ ^ 2 * cZ + 2 * pZ * ((qZ - rZ) * aZ)) =
          (-x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2) * cZ + (2 * x₁ * x₃) * aZ + (2 * x₂ * x₃) * aZ := by
        dsimp [Z, x₁, x₂, x₃]; ring
      rw [hdiff]; exact abs_le.mpr ⟨by nlinarith only [hb3', hb13', hb23', haZ_pos, hcZ_pos, hDZ_pos],
        by nlinarith only [hb3', hb13', hb23', haZ_pos, hcZ_pos, hDZ_pos]⟩
    have hX' := abs_le.mp hX_lin; have hY' := abs_le.mp hY_lin; have hZ' := abs_le.mp hZ_lin
    have hrc : rZ * cZ ≤ qZ * (aZ + cZ) := by nlinarith only [hrqZ, hcZ_pos, haZ_pos, hqZ_nn]
    have hsa : sZ * aZ ≤ qZ * (aZ + cZ) := by nlinarith only [hsrZ, hrqZ, haZ_pos, hcZ_pos, hqZ_nn]
    have hqc : qZ * cZ ≤ qZ * (aZ + cZ) := by nlinarith only [haZ_pos, hqZ_nn]
    have hqa : qZ * aZ ≤ qZ * (aZ + cZ) := by nlinarith only [hcZ_pos, hqZ_nn]
    have hX_pos : 0 < X := by
      have h1 : 0 ≤ 2 * pZ * (rZ * cZ + sZ * aZ) := by positivity
      have h2 : pZ ^ 2 ≤ pZ ^ 2 * aZ := by nlinarith only [haZ_pos, hpZ_pos]
      have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
      have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
      have h3 : 2 * (aZ + cZ) * DZ < pZ ^ 2 := by linarith
      linarith
    have hY_pos : 0 < Y := by
      have h1 : 2 * pZ * (sZ * aZ + qZ * cZ) ≤ 4 * (aZ + cZ) * (pZ * qZ) := by
        have : sZ * aZ + qZ * cZ ≤ 2 * (aZ + cZ) * qZ := by nlinarith only [hsa, hqc]
        nlinarith only [this, hpZ_pos]
      have h2 : pZ ^ 2 ≤ pZ ^ 2 * aZ := by nlinarith only [haZ_pos, hpZ_pos]
      have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
      have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
      have h3 : 4 * (aZ + cZ) * (pZ * qZ) + 2 * (aZ + cZ) * DZ < pZ ^ 2 := by linarith
      linarith
    have hZ_pos : 0 < Z := by
      have hqr_nn : 0 ≤ qZ - rZ := by omega
      have h1 : 0 ≤ 2 * pZ * ((qZ - rZ) * aZ) := by positivity
      have h2 : pZ ^ 2 ≤ pZ ^ 2 * cZ := by nlinarith only [hcZ_pos, hpZ_pos]
      have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
      have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
      have h3 : 2 * (aZ + cZ) * DZ < pZ ^ 2 := by linarith
      linarith
    have hXY : X ≠ Y := by
      have hgap : 2 * pZ * qZ ≤ 2 * pZ * ((qZ + rZ) * cZ + 2 * sZ * aZ) := by
        have : qZ ≤ (qZ + rZ) * cZ + 2 * sZ * aZ := by nlinarith only [hqZ_nn, hrZ_nn, hsZ_nn, haZ_pos, hcZ_pos]
        nlinarith only [this, hpZ_pos]
      have hlt : Y < X := by linarith
      exact hlt.ne'
    have hacZ : aZ + 1 ≤ cZ ∨ cZ + 1 ≤ aZ := by omega
    have hXZ : X ≠ Z := by
      have hXerr : |X - pZ ^ 2 * aZ| ≤ 4 * (aZ + cZ) * (pZ * qZ + DZ) := by
        have h1 : 0 ≤ 2 * pZ * (rZ * cZ + sZ * aZ) := by positivity
        have h2 : 2 * pZ * (rZ * cZ + sZ * aZ) ≤ 4 * (aZ + cZ) * (pZ * qZ) := by
          have : rZ * cZ + sZ * aZ ≤ 2 * (aZ + cZ) * qZ := by nlinarith only [hrc, hsa]
          nlinarith only [this, hpZ_pos]
        have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
        have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hZerr : |Z - pZ ^ 2 * cZ| ≤ 4 * (aZ + cZ) * (pZ * qZ + DZ) := by
        have hqr_nn : 0 ≤ qZ - rZ := by omega
        have h1 : 0 ≤ 2 * pZ * ((qZ - rZ) * aZ) := by positivity
        have h2 : 2 * pZ * ((qZ - rZ) * aZ) ≤ 2 * (aZ + cZ) * (pZ * qZ) := by
          have : (qZ - rZ) * aZ ≤ (aZ + cZ) * qZ := by nlinarith only [hrZ_nn, hqZ_nn, haZ_pos, hcZ_pos]
          nlinarith only [this, hpZ_pos]
        have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
        have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hXerr' := abs_le.mp hXerr; have hZerr' := abs_le.mp hZerr
      rcases hacZ with h | h
      · have hdiff : pZ ^ 2 ≤ pZ ^ 2 * cZ - pZ ^ 2 * aZ := by nlinarith only [h, hpZ_pos]
        have : X < Z := by linarith
        exact this.ne
      · have hdiff : pZ ^ 2 ≤ pZ ^ 2 * aZ - pZ ^ 2 * cZ := by nlinarith only [h, hpZ_pos]
        have : Z < X := by linarith
        exact this.ne'
    have hYZ : Y ≠ Z := by
      have hYerr : |Y - pZ ^ 2 * aZ| ≤ 4 * (aZ + cZ) * (pZ * qZ + DZ) := by
        have h1 : 0 ≤ 2 * pZ * (sZ * aZ + qZ * cZ) := by positivity
        have h2 : 2 * pZ * (sZ * aZ + qZ * cZ) ≤ 4 * (aZ + cZ) * (pZ * qZ) := by
          have : sZ * aZ + qZ * cZ ≤ 2 * (aZ + cZ) * qZ := by nlinarith only [hsa, hqc]
          nlinarith only [this, hpZ_pos]
        have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
        have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hZerr : |Z - pZ ^ 2 * cZ| ≤ 4 * (aZ + cZ) * (pZ * qZ + DZ) := by
        have hqr_nn : 0 ≤ qZ - rZ := by omega
        have h1 : 0 ≤ 2 * pZ * ((qZ - rZ) * aZ) := by positivity
        have h2 : 2 * pZ * ((qZ - rZ) * aZ) ≤ 2 * (aZ + cZ) * (pZ * qZ) := by
          have : (qZ - rZ) * aZ ≤ (aZ + cZ) * qZ := by nlinarith only [hrZ_nn, hqZ_nn, haZ_pos, hcZ_pos]
          nlinarith only [this, hpZ_pos]
        have hnn1 : 0 ≤ (aZ + cZ) * (pZ * qZ) := by positivity
        have hnn2 : 0 ≤ (aZ + cZ) * DZ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hYerr' := abs_le.mp hYerr; have hZerr' := abs_le.mp hZerr
      rcases hacZ with h | h
      · have hdiff : pZ ^ 2 ≤ pZ ^ 2 * cZ - pZ ^ 2 * aZ := by nlinarith only [h, hpZ_pos]
        have : Y < Z := by linarith
        exact this.ne
      · have hdiff : pZ ^ 2 ≤ pZ ^ 2 * aZ - pZ ^ 2 * cZ := by nlinarith only [h, hpZ_pos]
        have : Z < Y := by linarith
        exact this.ne'
    exact ⟨X, Y, Z, hX_pos, hY_pos, hZ_pos, hXY, hXZ, hYZ, hsum⟩
  · -- Case 2: `aZ = cZ` (all three equal: `(aZ, aZ, aZ)`), delegate to `e338Tri_er_case_eq`
    push Not at hac
    subst hac
    exact e338Tri_er_case_eq hpZ_pos haZ_pos hqZ_nn hrZ_nn hsZ_nn hsrZ hrqZ
      hDZ_def hDZ_pos h4sqZ habcZ h_pq_gt h_p2_gt

private lemma e338Tri_distinct_of_equal_pair {m f a c : ℕ}
    (hm8 : m % 8 = 3) (hf_odd : Odd f)
    (ha_pos : 0 < a) (hc_pos : 0 < c) (heq : a ^ 2 + a ^ 2 + c ^ 2 = m)
    (hf_big : (10 ^ 7 * (m + 1) ^ 2) ^ 2 ≤ f) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x < y ∧ y < z ∧
      x ^ 2 + y ^ 2 + z ^ 2 = m * f ^ 2 := by
  have hf_1e6 : 1000000 ≤ f := by
    have h1 : 1000 ≤ 10 ^ 7 * (m + 1) ^ 2 := by
      have hm1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
      have h10 : 1000 ≤ 10 ^ 7 := by norm_num
      exact h10.trans (Nat.le_mul_of_pos_right _ hm1)
    have h2 : 1000 ^ 2 ≤ (10 ^ 7 * (m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    exact (by norm_num : 1000000 ≤ 1000 ^ 2).trans (h2.trans hf_big)
  obtain ⟨p, q, r, s, h4sq, hsr, hrq, hD_pos, hD_le, hp_lo⟩ :=
    e338Tri_near_sqrt_four_sq hf_odd hf_1e6
  have hsqf_ge : 10000000 * (m + 1) ^ 2 ≤ Nat.sqrt f := by
    have hbig' : (10000000 * (m + 1) ^ 2) ^ 2 ≤ f := by simpa only [show (10 : ℕ) ^ 7 = 10000000 by norm_num] using hf_big
    exact Nat.le_sqrt.mpr (by simpa only [sq] using hbig')
  have hp_ge : 5000000 * (m + 1) ^ 2 ≤ p := by
    have hm1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    omega
  have hN8 : (m * f ^ 2) % 8 = 3 := by
    rw [Nat.mul_mod, hm8, e338Tri_odd_sq_mod_eight hf_odd]
  have ham : a ≤ m := by
    have ha2 : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
    omega
  have hcm : c ≤ m := by
    have hc2 : c ≤ c ^ 2 := Nat.le_self_pow two_ne_zero c
    omega
  obtain ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ, hsum⟩ :=
    e338Tri_euler_rodrigues_sep
      (pZ := (p : ℤ)) (qZ := (q : ℤ)) (rZ := (r : ℤ)) (sZ := (s : ℤ))
      (aZ := (a : ℤ)) (cZ := (c : ℤ)) (mZ := (m : ℤ)) (fZ := (f : ℤ))
      (DZ := ((q : ℤ) ^ 2 + (r : ℤ) ^ 2 + (s : ℤ) ^ 2))
      (by exact_mod_cast hp_ge)
      (Int.ofNat_le.mpr ha_pos) (Int.ofNat_le.mpr hc_pos)
      (Int.ofNat_le.mpr ham) (Int.ofNat_le.mpr hcm)
      (Int.natCast_nonneg q) (Int.natCast_nonneg r) (Int.natCast_nonneg s)
      (Int.ofNat_le.mpr hsr) (Int.ofNat_le.mpr hrq)
      rfl (by exact_mod_cast hD_pos) (by exact_mod_cast hD_le)
      (by exact_mod_cast h4sq) (by exact_mod_cast heq)
  exact e338Tri_distinct_of_three_sq_pos hN8 hX hY hZ hXY hXZ hYZ (by push_cast; exact hsum)

private lemma e338Tri_distinct_of_large_f {m f : ℕ} (hm8 : m % 8 = 3) (hf_odd : Odd f)
    (hf_big : (10 ^ 7 * (m + 1) ^ 2) ^ 2 ≤ f) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x < y ∧ y < z ∧
      x ^ 2 + y ^ 2 + z ^ 2 = m * f ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := e338Tri_gauss_eureka m hm8
  have ha_pos : 0 < a := ha.pos
  have hb_pos : 0 < b := hb.pos
  have hc_pos : 0 < c := hc.pos
  have hf_pos : 0 < f := hf_odd.pos
  by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · -- Already pairwise distinct: simply scale `(a, b, c)` by `f` and sort!
    have hN8 : (m * f ^ 2) % 8 = 3 := by
      rw [Nat.mul_mod, hm8, e338Tri_odd_sq_mod_eight hf_odd]
    refine e338Tri_distinct_of_three_sq_pos (X := (a * f : ℕ)) (Y := (b * f : ℕ)) (Z := (c * f : ℕ))
      hN8 (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_
    · intro h; exact hdist.1 (Nat.eq_of_mul_eq_mul_right hf_pos (by exact_mod_cast h))
    · intro h; exact hdist.2.1 (Nat.eq_of_mul_eq_mul_right hf_pos (by exact_mod_cast h))
    · intro h; exact hdist.2.2 (Nat.eq_of_mul_eq_mul_right hf_pos (by exact_mod_cast h))
    · have : (a * f) ^ 2 + (b * f) ^ 2 + (c * f) ^ 2 = m * f ^ 2 := by
        rw [← habc]; ring
      exact_mod_cast this
  · by_cases hab : a = b
    · subst hab
      exact e338Tri_distinct_of_equal_pair hm8 hf_odd ha_pos hc_pos habc hf_big
    · by_cases hac : a = c
      · subst hac
        exact e338Tri_distinct_of_equal_pair hm8 hf_odd ha_pos hb_pos (by linarith) hf_big
      · have hbc : b = c := by tauto
        subst hbc
        exact e338Tri_distinct_of_equal_pair hm8 hf_odd hb_pos ha_pos (by linarith) hf_big

/- ### Part E: Assemble `HasRestrictedOrder`, `HasOrder`, and main theorem -/

private lemma e338Tri_rep_of_distinct_odd_sq {n x y z : ℕ}
    (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hxy : x < y) (hyz : y < z) (hsum : x ^ 2 + y ^ 2 + z ^ 2 = 8 * n + 3) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ e338Tri) ∧ S.card ≤ 3 ∧ ∑ s ∈ S, s = n := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := hz
  have hab : a < b := by omega
  have hbc : b < c := by omega
  let ta := a * (a + 1) / 2
  let tb := b * (b + 1) / 2
  let tc := c * (c + 1) / 2
  have h2ta : 2 * ta = a * (a + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have h2tb : 2 * tb = b * (b + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
  have h2tc : 2 * tc = c * (c + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self c).two_dvd
  have htab : ta < tb := by nlinarith
  have htbc : tb < tc := by nlinarith
  have htsum : ta + tb + tc = n := by
    have h1 : (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 =
        4 * (a * (a + 1) + b * (b + 1) + c * (c + 1)) + 3 := by ring
    omega
  refine ⟨{ta, tb, tc}, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact ⟨c, rfl⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega

private lemma e338Tri_hasRestrictedOrder_three : HasRestrictedOrder e338Tri 3 := by
  obtain ⟨M₀, hM₀_ge4, hSqfree⟩ := e338Tri_exists_M0
  let F₀ : ℕ := (10 ^ 7 * (M₀ + 1) ^ 2) ^ 2
  let N₀ : ℕ := M₀ * F₀ ^ 2
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  let N := 8 * n + 3
  have hN8 : N % 8 = 3 := by dsimp [N]; omega
  obtain ⟨m, f, hmsf, hf_pos, hNeq⟩ := e338Tri_sqfree_factor N (by dsimp [N]; omega)
  obtain ⟨hf_odd, hm8⟩ := e338Tri_sqfree_mod_eight hN8 hNeq
  by_cases hm_big : M₀ ≤ m
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxyz⟩ := hSqfree m hm_big hm8 hmsf
    have hxf : Odd (x * f) := hx.mul hf_odd
    have hyf : Odd (y * f) := hy.mul hf_odd
    have hzf : Odd (z * f) := hz.mul hf_odd
    have hsum : (x * f) ^ 2 + (y * f) ^ 2 + (z * f) ^ 2 = 8 * n + 3 := by
      calc
        (x * f) ^ 2 + (y * f) ^ 2 + (z * f) ^ 2 = (x ^ 2 + y ^ 2 + z ^ 2) * f ^ 2 := by ring
        _ = m * f ^ 2 := by rw [hxyz]
        _ = 8 * n + 3 := hNeq.symm
    exact e338Tri_rep_of_distinct_odd_sq hxf hyf hzf
      (Nat.mul_lt_mul_of_pos_right hxy hf_pos) (Nat.mul_lt_mul_of_pos_right hyz hf_pos) hsum
  · have hm_lt : m < M₀ := by omega
    have hf_ge_F0 : F₀ ≤ f := by
      have hsq : F₀ ^ 2 ≤ f ^ 2 := by
        have h1 : M₀ * F₀ ^ 2 ≤ m * f ^ 2 := by
          have : N₀ ≤ N := by dsimp [N₀, N]; omega
          omega
        nlinarith
      nlinarith
    have hf_big : (10 ^ 7 * (m + 1) ^ 2) ^ 2 ≤ f := by
      have h1 : (10 ^ 7 * (m + 1) ^ 2) ^ 2 ≤ F₀ := by
        dsimp [F₀]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) 2
      exact h1.trans hf_ge_F0
    obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxyz⟩ :=
      e338Tri_distinct_of_large_f hm8 hf_odd hf_big
    exact e338Tri_rep_of_distinct_odd_sq hx hy hz hxy hyz (hxyz.trans hNeq.symm)

theorem erdos_338.variants.triangular :
    basisOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 := by
  have hRes3 : HasRestrictedOrder e338Tri 3 := e338Tri_hasRestrictedOrder_three
  have hOrd3 : HasOrder e338Tri 3 := by
    filter_upwards [hRes3] with n ⟨S, hS, hcard, hsum⟩
    exact ⟨S.val, hS, hcard, by rw [← Multiset.map_id' S.val]; exact hsum⟩
  have hNotLt3 : ∀ h : ℕ, HasOrder e338Tri h → 3 ≤ h := by
    intro h hh
    by_contra hlt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hh
    let m := 9 * N + 8
    obtain ⟨S, hS, hcard, hsum⟩ := hN m (by dsimp [m]; omega)
    have hne := e338Tri_not_sum_le_two S hS (by omega)
    rw [hsum] at hne
    dsimp [m] at hne
    omega
  constructor
  · apply le_antisymm
    · exact iInf₂_le (3 : ℕ) hOrd3
    · refine le_iInf₂ fun h hh => ?_
      change ((3 : ℕ) : ℕ∞) ≤ (h : ℕ∞)
      exact Nat.cast_le.mpr (hNotLt3 h hh)
  · apply le_antisymm
    · exact iInf₂_le (3 : ℕ) hRes3
    · refine le_iInf₂ fun t ht => ?_
      change ((3 : ℕ) : ℕ∞) ≤ (t : ℕ∞)
      refine Nat.cast_le.mpr (hNotLt3 t ?_)
      filter_upwards [ht] with n ⟨S, hS, hcard, hsum⟩
      exact ⟨S.val, hS, hcard, by rw [← Multiset.map_id' S.val]; exact hsum⟩

end OpenProofs.Erdos338
