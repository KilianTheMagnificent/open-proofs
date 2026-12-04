import FormalConjectures.OEIS.«108569»
import Mathlib.NumberTheory.LucasPrimality

/-!
# Disproof of `OeisA108569.conjecture` (variant, tier b)

Reference: `OpenProofs.Statements.OeisA108569Neg.conjecture_false`, the negation of the open
upstream statement `OeisA108569.conjecture : ∀ n, 0 < n → Even (OeisA108569.a n)`
(Farideh Firoozbakht, Dec 2005).

Counterexample: `k = 3 * 1033 * 1644193 = 5095354107` (odd, `> 1`).
Since `3`, `1033`, and `1644193` are distinct primes (certified via `lucas_primality` using
primitive-root witnesses `5` for `1033` and `5` for `1644193`),
`φ(k) = 2 * 1032 * 1644192 = 3393612288`.
Then `k + φ(k) = 8488966395 = 3 * 5 * 7 * 13 * 19 * 327317`, where `327317` is prime
(certified via `lucas_primality` with witness `2`), giving
`φ(k + φ(k)) = 2 * 4 * 6 * 12 * 18 * 327316 = 3393612288 = φ(k)`.
Thus `OeisA108569.A 5095354107` holds. Since `OeisA108569.A 1` also holds and `1 < 5095354107`,
`n = Nat.count OeisA108569.A 5095354107 > 0` satisfies `OeisA108569.a n = 5095354107`, which is odd.
-/

open scoped Nat

namespace OpenProofs.OeisA108569

private def o108569_powMod (a e m k : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 1 % m)
    (fun _ ih a e =>
      if e = 0 then 1 % m
      else
        let half := ih ((a * a) % m) (e / 2)
        if e % 2 = 0 then half else (a * half) % m)
    k) a e

private lemma o108569_powMod_cast (p : ℕ) :
    ∀ k a e, e < 2 ^ k → ((o108569_powMod a e p k : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  intro k
  induction k with
  | zero =>
    intro a e he
    have he0 : e = 0 := by omega
    subst he0
    simp [o108569_powMod, ZMod.natCast_mod]
  | succ k ih =>
    intro a e he
    change (if e = 0 then 1 % p else
      let half := o108569_powMod ((a * a) % p) (e / 2) p k
      if e % 2 = 0 then half else (a * half) % p : ℕ) = (a : ZMod p) ^ e
    by_cases he0 : e = 0
    · subst he0
      simp [ZMod.natCast_mod]
    · simp only [he0, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hih := ih ((a * a) % p) (e / 2) hhalf_lt
      have hsq : (((a * a) % p : ℕ) : ZMod p) = (a : ZMod p) ^ 2 := by
        rw [ZMod.natCast_mod]
        push_cast
        ring
      rw [hsq, ← pow_mul] at hih
      split_ifs with hmod
      · rw [hih]
        congr 1
        omega
      · rw [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_succ']
        congr 1
        omega

private lemma o108569_zmod_pow_eq_one {p a e k : ℕ} (hlt : e < 2 ^ k)
    (h : o108569_powMod a e p k % p = 1 % p) : (a : ZMod p) ^ e = 1 := by
  rw [← o108569_powMod_cast p k a e hlt]
  simpa using (ZMod.natCast_eq_natCast_iff' _ 1 p).mpr h

private lemma o108569_zmod_pow_ne_one {p a e k : ℕ} (hlt : e < 2 ^ k)
    (h : o108569_powMod a e p k % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [← o108569_powMod_cast p k a e hlt]
  intro heq
  exact h ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using heq))

private lemma o108569_prime_1033 : Nat.Prime 1033 := by
  refine lucas_primality 1033 (5 : ZMod 1033)
    (o108569_zmod_pow_eq_one (k := 22) (by decide) (by decide)) ?_
  intro q hq hdvd
  have hfac : (1033 - 1 : ℕ) = 2 ^ 3 * (3 * 43) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hrest
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst hq2; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
  · rcases hq.dvd_mul.mp hrest with h3 | h43
    · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      subst hq3; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
    · have hq43 : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h43
      subst hq43; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)

private lemma o108569_prime_327317 : Nat.Prime 327317 := by
  refine lucas_primality 327317 (2 : ZMod 327317)
    (o108569_zmod_pow_eq_one (k := 22) (by decide) (by decide)) ?_
  intro q hq hdvd
  have hfac : (327317 - 1 : ℕ) = 2 ^ 2 * (11 * (43 * 173)) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hrest1
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst hq2; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
  · rcases hq.dvd_mul.mp hrest1 with h11 | hrest2
    · have hq11 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
      subst hq11; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
    · rcases hq.dvd_mul.mp hrest2 with h43 | h173
      · have hq43 : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h43
        subst hq43; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
      · have hq173 : q = 173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h173
        subst hq173; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)

private lemma o108569_prime_1644193 : Nat.Prime 1644193 := by
  refine lucas_primality 1644193 (5 : ZMod 1644193)
    (o108569_zmod_pow_eq_one (k := 22) (by decide) (by decide)) ?_
  intro q hq hdvd
  have hfac : (1644193 - 1 : ℕ) = 2 ^ 5 * (3 ^ 3 * (11 * 173)) := by norm_num
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | hrest1
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst hq2; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
  · rcases hq.dvd_mul.mp hrest1 with h3 | hrest2
    · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3)
      subst hq3; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
    · rcases hq.dvd_mul.mp hrest2 with h11 | h173
      · have hq11 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
        subst hq11; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)
      · have hq173 : q = 173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h173
        subst hq173; exact o108569_zmod_pow_ne_one (k := 22) (by decide) (by decide)

private lemma o108569_totient_5095354107 : φ 5095354107 = 3393612288 := by
  have hfac : (5095354107 : ℕ) = 3 * (1033 * 1644193) := by norm_num
  rw [hfac,
    Nat.totient_mul (by decide : Nat.Coprime 3 (1033 * 1644193)),
    Nat.totient_mul (by decide : Nat.Coprime 1033 1644193),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime o108569_prime_1033,
    Nat.totient_prime o108569_prime_1644193]

private lemma o108569_totient_8488966395 : φ 8488966395 = 3393612288 := by
  have hfac : (8488966395 : ℕ) = 3 * (5 * (7 * (13 * (19 * 327317)))) := by norm_num
  rw [hfac,
    Nat.totient_mul (by decide : Nat.Coprime 3 (5 * (7 * (13 * (19 * 327317))))),
    Nat.totient_mul (by decide : Nat.Coprime 5 (7 * (13 * (19 * 327317)))),
    Nat.totient_mul (by decide : Nat.Coprime 7 (13 * (19 * 327317))),
    Nat.totient_mul (by decide : Nat.Coprime 13 (19 * 327317)),
    Nat.totient_mul (by decide : Nat.Coprime 19 327317),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 7),
    Nat.totient_prime (by norm_num : Nat.Prime 13),
    Nat.totient_prime (by norm_num : Nat.Prime 19),
    Nat.totient_prime o108569_prime_327317]

private lemma o108569_mem_A : OeisA108569.A 5095354107 := by
  refine ⟨by norm_num, ?_⟩
  rw [o108569_totient_5095354107]
  norm_num [o108569_totient_8488966395]

theorem conjecture_false : ¬ ∀ n, 0 < n → Even (OeisA108569.a n) := by
  intro h
  have hN : OeisA108569.A 5095354107 := o108569_mem_A
  have hcnt : 0 < Nat.count OeisA108569.A 5095354107 := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_pos.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩⟩
  have heven : Even (OeisA108569.a (Nat.count OeisA108569.A 5095354107)) :=
    h (Nat.count OeisA108569.A 5095354107) hcnt
  have heq : OeisA108569.a (Nat.count OeisA108569.A 5095354107) = 5095354107 :=
    Nat.nth_count (p := OeisA108569.A) hN
  rw [heq] at heven
  obtain ⟨m, hm⟩ := heven
  omega

end OpenProofs.OeisA108569
