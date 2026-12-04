import FormalConjectures.ErdosProblems.«399»
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Basic
import OpenProofs.Lib.Chi4PsiUpper

/-!
# `Erdos399.erdos_399.variants.sum_two_squares`

Upstream: `Erdos399.erdos_399.variants.sum_two_squares` (category research solved), `FormalConjectures/ErdosProblems/399.lean` line 130.
Proof idea: If `n ! = x ^ 2 + y ^ 2`, then by descent using the fact that `-1` is not a square
modulo any prime `p ≡ 3 (mod 4)`, the `p`-adic valuation `(n !).factorization p` must be even for
every prime `p ≡ 3 (mod 4)`. For `n < 6`, small cases fail directly (`n ≤ 2` gives `n ! ≤ 2 < 5`,
while `n ∈ {3, 4, 5}` has `v_3(n !) = 1`). For `n = 6`, `720 = x ^ 2 + y ^ 2` with `1 < x * y`
uniquely forces `{x, y} = {12, 24}`. For `7 ≤ n ≤ 2.44 × 10^{12}`, a verified chain of 44
`7`-smooth-`(p - 1)` primes `p_i ≡ 3 (mod 4)` (each certified prime by Lucas's primality test
with `p_{i+1} < 2 p_i`) supplies a prime `p ≡ 3 (mod 4)` with `p ≤ n < 2 p`, contradicting even
`v_p(n !) = 1`. Finally, for `n ≥ 1.2 × 10^{12}`, every prime `p ≡ 3 (mod 4)` above `√n` has
even `n / p`, so `n / p - 2 ((n / 2) / p) = 0`, forcing
`(log 2) n - O(log n) ≤ log(n !) - 2 log((n / 2)!) ≤ (1/2) ψ₁(n) + O(√n log n)`, contradicting
the explicit upper bound `ψ₁(n) ≤ 1.33 n + 10 n^(4/5)` from `OpenProofs.Lib.Chi4PsiUpper`.
-/

open Nat Finset Real ArithmeticFunction
open Erdos399
open OpenProofs.Lib.Chi4DivisorSum (chi4 chi4Int one_add_chi4_nonneg chi4_eq_one_of_mod_four_eq_one)
open OpenProofs.Lib.ChebyshevExplicit (logFacReal logFacReal_nat logFacReal_eq_log_factorial
  logFacReal_nat_ge logFacReal_le psi_le_113_mul)
open OpenProofs.Lib.Chi4PsiUpper (psi1 psi1_nat psi1_le)

namespace OpenProofs.Erdos399

/- ## Section 1: Valuation parity of primes `≡ 3 (mod 4)` in sums of two squares -/

private lemma e399s2_dvd_both_of_dvd_sq_add_sq {p x y : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hdvd : p ∣ x ^ 2 + y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hy : p ∣ y := by
    by_contra hny
    have hy0 : (y : ZMod p) ≠ 0 := fun h0 => hny ((ZMod.natCast_eq_zero_iff y p).mp h0)
    have hsum0 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hsum0
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
      have h1 : (x : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
      calc (-1 : ZMod p) = -((y : ZMod p) ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by
            rw [neg_mul, ← mul_pow, mul_inv_cancel₀ hy0, one_pow]
        _ = (x : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 := by rw [← h1]
        _ = ((x : ZMod p) * (y : ZMod p)⁻¹) * ((x : ZMod p) * (y : ZMod p)⁻¹) := by ring
    exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hp3
  have hx : p ∣ x := by
    have hy2 : p ∣ y ^ 2 := dvd_pow hy (by norm_num)
    have hx2 : p ∣ x ^ 2 := (Nat.dvd_add_left hy2).mp hdvd
    exact hp.dvd_of_dvd_pow hx2
  exact ⟨hx, hy⟩

private lemma e399s2_even_factorization {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ {m x y : ℕ}, m ≠ 0 → m = x ^ 2 + y ^ 2 → Even (m.factorization p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x y hm0 hm
    by_cases hdvd : p ∣ m
    · rw [hm] at hdvd
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := e399s2_dvd_both_of_dvd_sq_add_sq hp hp3 hdvd
      let m' := x' ^ 2 + y' ^ 2
      have hm_eq : m = p ^ 2 * m' := by rw [hm]; dsimp only [m']; ring
      have hm'_ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_eq; exact hm0 hm_eq
      have hp2_gt1 : 1 < p ^ 2 := by have := hp.two_le; nlinarith
      have hm'_lt : m' < m := by
        rw [hm_eq]
        have hm'_pos : 0 < m' := Nat.pos_of_ne_zero hm'_ne
        nlinarith
      have hev' : Even (m'.factorization p) := ih m' hm'_lt hm'_ne rfl
      rw [hm_eq, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm'_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow hp,
        Finsupp.single_eq_same]
      exact (even_two).add hev'
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩

private lemma e399s2_no_prime_in_half_interval {n x y p : ℕ}
    (heq : n ! = x ^ 2 + y ^ 2) (hp : p.Prime) (hp3 : p % 4 = 3)
    (hlo : p ≤ n) (hhi : n < 2 * p) : False := by
  have hev := e399s2_even_factorization hp hp3 (Nat.factorial_ne_zero n) heq
  have hp3_ge : 3 ≤ p := by have := hp.two_le; omega
  have hlt_sq : n < p ^ 2 := by nlinarith
  have hlog_lt : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hlt_sq
  have hfac := Nat.factorization_factorial hp (n := n) (b := 2) hlog_lt
  have hsum1 : ∑ i ∈ Ico 1 2, n / p ^ i = n / p := by
    rw [show Ico 1 2 = {1} from by decide, Finset.sum_singleton, pow_one]
  rw [hsum1] at hfac
  have hdiv1 : n / p = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))
    · exact Nat.div_pos hlo hp.pos
  rw [hfac, hdiv1] at hev
  exact Nat.not_even_one hev

/- ## Section 2: 7-smooth Lucas primality certificate and 44-prime chain covering `[7, 2.44 × 10^{12}]` -/

/-- Fast binary modular exponentiation with explicit fuel (via `Nat.rec`). -/
def powModFuel (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then ih ((b * b) % m) (e / 2) m
      else (b * ih ((b * b) % m) (e / 2) m) % m) k

private lemma powModFuel_zmod (k : ℕ) :
    ∀ b e m : ℕ, e < 2 ^ k → ((powModFuel k b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction k with
  | zero =>
    intro b e m he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powModFuel, ZMod.natCast_mod]
  | succ k ih =>
    intro b e m he
    change ((if e = 0 then 1 % m
      else if e % 2 = 0 then powModFuel k ((b * b) % m) (e / 2) m
      else (b * powModFuel k ((b * b) % m) (e / 2) m) % m : ℕ) : ZMod m) = (b : ZMod m) ^ e
    split_ifs with h0 hev
    · subst h0; simp [ZMod.natCast_mod]
    · have hhalf : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      have hih := ih ((b * b) % m) (e / 2) m hhalf
      rw [hih, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      congr 1; omega
    · have hhalf : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      have hih := ih ((b * b) % m) (e / 2) m hhalf
      rw [ZMod.natCast_mod, Nat.cast_mul, hih, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul,
        ← _root_.pow_succ']
      congr 1; omega

private lemma e399s2_lucas_prime_7smooth {p a b c w : ℕ}
    (hp_eq : p = 2 * 3 ^ a * 5 ^ b * 7 ^ c + 1)
    (hlt : p - 1 < 2 ^ 45)
    (hfull : powModFuel 45 w (p - 1) p = 1)
    (h2 : powModFuel 45 w ((p - 1) / 2) p ≠ 1)
    (h3 : a = 0 ∨ powModFuel 45 w ((p - 1) / 3) p ≠ 1)
    (h5 : b = 0 ∨ powModFuel 45 w ((p - 1) / 5) p ≠ 1)
    (h7 : c = 0 ∨ powModFuel 45 w ((p - 1) / 7) p ≠ 1) :
    p.Prime := by
  have hp3 : 3 ≤ p := by
    have hpos : 0 < 3 ^ a * 5 ^ b * 7 ^ c :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)))
        (Nat.pow_pos (by norm_num))
    rw [hp_eq]
    have : 2 * 3 ^ a * 5 ^ b * 7 ^ c = 2 * (3 ^ a * 5 ^ b * 7 ^ c) := by ring
    omega
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hpow_full : (w : ZMod p) ^ (p - 1) = 1 := by
    rw [← powModFuel_zmod 45 w (p - 1) p hlt, hfull, Nat.cast_one]
  have hu_ex : IsUnit (w : ZMod p) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨(w : ZMod p) ^ (p - 2), ?_⟩
    rw [← _root_.pow_succ', show p - 2 + 1 = p - 1 by omega, hpow_full]
  obtain ⟨u, hu⟩ := hu_ex
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext; push_cast; rw [hu]; exact hpow_full
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    apply le_antisymm (Nat.le_of_dvd (by omega) hord_dvd)
    by_contra hlt_ord
    push Not at hlt_ord
    obtain ⟨k, hk⟩ := hord_dvd
    have hk_gt1 : 1 < k := by
      have hpos : 0 < orderOf u := orderOf_pos u
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; omega
      · omega
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd_pm1 : q ∣ p - 1 := hk ▸ dvd_mul_of_dvd_right hq_dvd_k _
    have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
      obtain ⟨t, ht⟩ := hq_dvd_k
      refine ⟨t, ?_⟩
      have h1 : p - 1 = q * (orderOf u * t) := by rw [hk, ht]; ring
      rw [h1, Nat.mul_div_cancel_left _ hq_prime.pos]
    have hu_q : (w : ZMod p) ^ ((p - 1) / q) = 1 := by
      rw [← hu]
      have h1 : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hmod_q : powModFuel 45 w ((p - 1) / q) p = 1 := by
      have hlt_q : (p - 1) / q < 2 ^ 45 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
      have hz := powModFuel_zmod 45 w ((p - 1) / q) p hlt_q
      rw [hu_q] at hz
      have hlt_p : powModFuel 45 w ((p - 1) / q) p < p := by
        have hlt_mod : ∀ fuel b e, powModFuel fuel b e p < p := by
          intro fuel; induction fuel with
          | zero => intro _ _; exact Nat.mod_lt _ (by omega)
          | succ f ihf =>
            intro b e
            change (if e = 0 then 1 % p
              else if e % 2 = 0 then powModFuel f ((b * b) % p) (e / 2) p
              else (b * powModFuel f ((b * b) % p) (e / 2) p) % p) < p
            split_ifs
            · exact Nat.mod_lt _ (by omega)
            · exact ihf _ _
            · exact Nat.mod_lt _ (by omega)
        exact hlt_mod _ _ _
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_p, ZMod.val_one] at hval
      exact hval
    have hpm1 : p - 1 = 2 * 3 ^ a * 5 ^ b * 7 ^ c := by omega
    rw [hpm1] at hq_dvd_pm1
    have hcase : q = 2 ∨ (q = 3 ∧ a ≠ 0) ∨ (q = 5 ∧ b ≠ 0) ∨ (q = 7 ∧ c ≠ 0) := by
      have hdiv7 : q ∣ 2 * 3 ^ a * 5 ^ b ∨ q ∣ 7 ^ c := hq_prime.dvd_mul.mp hq_dvd_pm1
      rcases hdiv7 with h235 | h7d
      · have hdiv5 : q ∣ 2 * 3 ^ a ∨ q ∣ 5 ^ b := hq_prime.dvd_mul.mp h235
        rcases hdiv5 with h23 | h5d
        · have hdiv3 : q ∣ 2 ∨ q ∣ 3 ^ a := hq_prime.dvd_mul.mp h23
          rcases hdiv3 with h2d | h3d
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2d)
          · have ha0 : a ≠ 0 := by rintro rfl; simp at h3d; exact hq_prime.ne_one h3d
            have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 3)).mp
              (hq_prime.dvd_of_dvd_pow h3d)
            exact Or.inr (Or.inl ⟨hq3, ha0⟩)
        · have hb0 : b ≠ 0 := by rintro rfl; simp at h5d; exact hq_prime.ne_one h5d
          have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 5)).mp
            (hq_prime.dvd_of_dvd_pow h5d)
          exact Or.inr (Or.inr (Or.inl ⟨hq5, hb0⟩))
      · have hc0 : c ≠ 0 := by rintro rfl; simp at h7d; exact hq_prime.ne_one h7d
        have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 7)).mp
          (hq_prime.dvd_of_dvd_pow h7d)
        exact Or.inr (Or.inr (Or.inr ⟨hq7, hc0⟩))
    rcases hcase with rfl | ⟨rfl, ha0⟩ | ⟨rfl, hb0⟩ | ⟨rfl, hc0⟩
    · exact h2 hmod_q
    · exact h3.elim ha0 (fun h3' => h3' hmod_q)
    · exact h5.elim hb0 (fun h5' => h5' hmod_q)
    · exact h7.elim hc0 (fun h7' => h7' hmod_q)
  have hdvd_tot : p - 1 ∣ Nat.totient p := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have htot_ge : p - 1 ≤ Nat.totient p := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  have htot_le : Nat.totient p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt p (by omega))
  have htot_eq : Nat.totient p = p - 1 := le_antisymm htot_le htot_ge
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

/-- 44 primes `p = 2 * 3^a * 5^b * 7^c + 1 ≡ 3 (mod 4)` with `p_{i+1} < 2 p_i` covering `[7, 2.44 × 10^{12}]`. -/
private def primeChain : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (7, 1, 0, 0, 3),
    (11, 0, 1, 0, 2),
    (19, 2, 0, 0, 2),
    (31, 1, 1, 0, 3),
    (43, 1, 0, 1, 3),
    (71, 0, 1, 1, 7),
    (127, 2, 0, 1, 3),
    (251, 0, 3, 0, 6),
    (491, 0, 1, 2, 2),
    (883, 2, 0, 2, 2),
    (1471, 1, 1, 2, 6),
    (2647, 3, 0, 2, 3),
    (4051, 4, 2, 0, 10),
    (7351, 1, 2, 2, 6),
    (14407, 1, 0, 4, 19),
    (28351, 4, 2, 1, 6),
    (51031, 6, 1, 1, 3),
    (85751, 0, 3, 3, 14),
    (168071, 0, 1, 5, 7),
    (328051, 8, 2, 0, 2),
    (595351, 5, 2, 2, 7),
    (1093751, 0, 7, 1, 7),
    (1968751, 2, 6, 1, 6),
    (3543751, 4, 5, 1, 6),
    (5834431, 5, 1, 4, 3),
    (10588411, 2, 1, 6, 3),
    (20837251, 5, 3, 3, 7),
    (40841011, 5, 1, 5, 12),
    (73811251, 10, 4, 0, 2),
    (145860751, 5, 3, 4, 3),
    (287043751, 8, 5, 1, 3),
    (516678751, 10, 4, 1, 6),
    (1021025251, 5, 3, 5, 2),
    (1562793751, 6, 5, 3, 3),
    (2871093751, 1, 10, 2, 3),
    (5627343751, 1, 8, 4, 3),
    (10850253751, 11, 4, 2, 14),
    (21618003751, 1, 4, 8, 12),
    (41682334807, 11, 0, 6, 5),
    (81358302691, 19, 1, 1, 3),
    (162097968691, 9, 1, 7, 7),
    (313810596091, 22, 1, 0, 3),
    (625235022091, 12, 1, 6, 7),
    (1220374540351, 20, 2, 1, 13) ]

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, a, b, c, w) := row
  decide (p = 2 * 3 ^ a * 5 ^ b * 7 ^ c + 1) &&
  decide (p % 4 = 3) &&
  decide (p - 1 < 2 ^ 45) &&
  decide (powModFuel 45 w (p - 1) p = 1) &&
  decide (powModFuel 45 w ((p - 1) / 2) p ≠ 1) &&
  (decide (a = 0) || decide (powModFuel 45 w ((p - 1) / 3) p ≠ 1)) &&
  (decide (b = 0) || decide (powModFuel 45 w ((p - 1) / 5) p ≠ 1)) &&
  (decide (c = 0) || decide (powModFuel 45 w ((p - 1) / 7) p ≠ 1))

private def checkChain (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun lo hi => decide (hi < lo))
    (fun row _ ih lo hi => checkRow row && decide (row.1 ≤ lo) && ih (2 * row.1) hi) L

private lemma checkRow_sound {row : ℕ × ℕ × ℕ × ℕ × ℕ} (h : checkRow row = true) :
    row.1.Prime ∧ row.1 % 4 = 3 := by
  rcases row with ⟨p, a, b, c, w⟩
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp_eq, hp3⟩, hlt⟩, hfull⟩, h2⟩, h3⟩, h5⟩, h7⟩ := h
  exact ⟨e399s2_lucas_prime_7smooth hp_eq hlt hfull h2 h3 h5 h7, hp3⟩

private lemma checkChain_sound (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    ∀ lo hi n : ℕ, checkChain L lo hi = true → lo ≤ n → n ≤ hi →
      ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ≤ n ∧ n < 2 * p := by
  induction L with
  | nil =>
    intro lo hi n h hlo hhi
    simp only [checkChain, decide_eq_true_eq] at h
    omega
  | cons row rest ih =>
    intro lo hi n h hlo hhi
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hrow, hle⟩, hrest⟩ := h
    by_cases hlt : n < 2 * row.1
    · obtain ⟨hp, hp3⟩ := checkRow_sound hrow
      exact ⟨row.1, hp, hp3, by omega, hlt⟩
    · exact ih (2 * row.1) hi n hrest (by omega) hhi

private lemma checkChain_ok : checkChain primeChain 7 1200000000000 = true := by decide

private lemma e399s2_medium_impossible {n x y : ℕ}
    (heq : n ! = x ^ 2 + y ^ 2) (hlo : 7 ≤ n) (hhi : n ≤ 1200000000000) : False := by
  obtain ⟨p, hp, hp3, hpn, hnp⟩ := checkChain_sound primeChain 7 1200000000000 n checkChain_ok hlo hhi
  exact e399s2_no_prime_in_half_interval heq hp hp3 hpn hnp

/- ## Section 3: Analytic contradiction for `n ≥ 1.2 × 10^{12}` via `Chi4PsiUpper` -/

private lemma log_factorial_eq_sum_vonMangoldt (m : ℕ) :
    Real.log ((m ! : ℕ) : ℝ) = ∑ q ∈ Icc 1 m, Λ q * ((m / q : ℕ) : ℝ) := by
  rw [← logFacReal_eq_log_factorial m, logFacReal_nat]
  have h1 : ∑ k ∈ Icc 1 m, Real.log (k : ℝ) =
      ∑ k ∈ Icc 1 m, ∑ q ∈ k.divisors, Λ q := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ArithmeticFunction.vonMangoldt_sum]
  rw [h1, Finset.sum_sigma']
  have h2 : ∑ q ∈ Icc 1 m, Λ q * ((m / q : ℕ) : ℝ) =
      ∑ q ∈ Icc 1 m, ∑ _t ∈ Icc 1 (m / q), Λ q := by
    refine Finset.sum_congr rfl fun q _ => by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h2, Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.2, a.1 / a.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, q⟩ ha
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha ⊢
    obtain ⟨⟨hk1, hkm⟩, ⟨hqk, _⟩⟩ := ha
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqk (by omega)
    have hqm : q ≤ m := (Nat.le_of_dvd (by omega) hqk).trans hkm
    have hk_div_pos : 1 ≤ k / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq_pos
    have hk_div_le : k / q ≤ m / q := Nat.div_le_div_right hkm
    exact ⟨⟨hq_pos, hqm⟩, ⟨hk_div_pos, hk_div_le⟩⟩
  · intro ⟨k₁, q₁⟩ ha₁ ⟨k₂, q₂⟩ ha₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    obtain ⟨hq, hdiv⟩ := heq
    subst hq
    simp only [heq_eq_eq] at hdiv
    simp only [mem_sigma, Nat.mem_divisors] at ha₁ ha₂
    have hk1 := Nat.mul_div_cancel' ha₁.2.1
    have hk2 := Nat.mul_div_cancel' ha₂.2.1
    have : k₁ = k₂ := by rw [← hk1, ← hk2, hdiv]
    subst this; rfl
  · intro ⟨q, t⟩ hb
    simp only [mem_sigma, mem_Icc] at hb
    obtain ⟨⟨hq1, _⟩, ⟨ht1, htm⟩⟩ := hb
    have hqt : q * t ≤ m := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp htm
      linarith [Nat.mul_comm t q]
    refine ⟨⟨q * t, q⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨by nlinarith, hqt⟩, ⟨dvd_mul_right q t, by positivity⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_cancel_left t (by omega)
  · intro ⟨_, _⟩ _; rfl

private lemma e399s2_large_impossible {n x y : ℕ}
    (heq : n ! = x ^ 2 + y ^ 2) (hn : 1200000000000 ≤ n) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  -- Step 1: Lower bound `log (n !) - 2 log ((n / 2)!) ≥ (log 2) * n - 2 * log n - 2`.
  have hLB : Real.log 2 * (n : ℝ) - 2 * Real.log (n : ℝ) - 2 ≤
      Real.log ((n ! : ℕ) : ℝ) - 2 * Real.log (((n / 2)! : ℕ) : ℝ) := by
    have h1 : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log ((n ! : ℕ) : ℝ) := by
      rw [← logFacReal_eq_log_factorial n]; exact logFacReal_nat_ge n (by omega)
    have h2 : Real.log (((n / 2)! : ℕ) : ℝ) ≤
        ((n : ℝ) / 2 + 1 / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2 + 1 := by
      have hfl : logFacReal ((n : ℝ) / 2) = Real.log (((n / 2)! : ℕ) : ℝ) := by
        rw [← logFacReal_eq_log_factorial (n / 2)]
        unfold logFacReal
        congr 1
        have : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
          rw [Nat.floor_eq_iff (by positivity)]
          constructor
          · rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
          · rw [div_lt_iff₀ (by norm_num)]
            have := Nat.lt_div_mul_add (a := n) (b := 2) (by norm_num)
            have hcast : (n : ℝ) < ((n / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast this
            linarith
        rw [this, Nat.floor_natCast]
      rw [← hfl]
      exact logFacReal_le (by rw [one_le_div (by norm_num)]; exact_mod_cast (by omega : 2 ≤ n))
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h2
    have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have h2_exp : ((n : ℝ) / 2 + 1 / 2) * (Real.log (n : ℝ) - Real.log 2) - (n : ℝ) / 2 + 1 =
        (n : ℝ) / 2 * Real.log (n : ℝ) - (n : ℝ) / 2 * Real.log 2 + 1 / 2 * Real.log (n : ℝ) -
          1 / 2 * Real.log 2 - (n : ℝ) / 2 + 1 := by ring
    linarith
  -- Step 2: Upper bound `log (n !) - 2 log ((n / 2)!) ≤ (1/2) * psi1 n + psi (√n) + (psi n - theta n)`.
  have hUB : Real.log ((n ! : ℕ) : ℝ) - 2 * Real.log (((n / 2)! : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * psi1 (n : ℝ) + Chebyshev.psi (√(n : ℝ)) +
        (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) := by
    rw [log_factorial_eq_sum_vonMangoldt n, log_factorial_eq_sum_vonMangoldt (n / 2)]
    have hext : ∑ q ∈ Icc 1 (n / 2), Λ q * (((n / 2) / q : ℕ) : ℝ) =
        ∑ q ∈ Icc 1 n, Λ q * (((n / 2) / q : ℕ) : ℝ) := by
      refine Finset.sum_subset (Icc_subset_Icc_right (Nat.div_le_self n 2)) fun q hq hqnot => ?_
      simp only [mem_Icc] at hq hqnot
      rw [Nat.div_eq_of_lt (by omega : n / 2 < q)]; simp
    rw [hext, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hrew : ∑ q ∈ Icc 1 n, (Λ q * ((n / q : ℕ) : ℝ) - 2 * (Λ q * (((n / 2) / q : ℕ) : ℝ))) =
        ∑ q ∈ Icc 1 n, Λ q * (((n / q : ℕ) : ℝ) - 2 * (((n / 2) / q : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    -- Compare termwise on `Icc 1 n`:
    have hpsi_sn : Chebyshev.psi (√(n : ℝ)) = ∑ q ∈ Icc 1 (Nat.sqrt n), Λ q := by
      rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add]
      have hfl : ⌊√(n : ℝ)⌋₊ = Nat.sqrt n := by
        rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
        constructor
        · rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : (Nat.sqrt n) ^ 2 ≤ n)
        · rw [Real.sqrt_lt' (by positivity)]
          exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n : n < (Nat.sqrt n + 1) ^ 2)
      rw [hfl]
    have hpsi_diff : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) =
        ∑ q ∈ (Icc 1 n).filter (fun q => ¬ q.Prime), Λ q := by
      have hpsi : Chebyshev.psi (n : ℝ) = ∑ q ∈ Icc 1 n, Λ q := by
        rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add]
      have htheta : Chebyshev.theta (n : ℝ) = ∑ q ∈ (Icc 1 n).filter Nat.Prime, Λ q := by
        rw [Chebyshev.theta, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add]
        refine Finset.sum_congr rfl fun p hp => ?_
        exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
      rw [hpsi, htheta]
      have hsp := Finset.sum_filter_add_sum_filter_not (Icc 1 n) Nat.Prime (fun q => Λ q)
      linarith
    have hsum_rhs : (1 / 2 : ℝ) * psi1 (n : ℝ) + Chebyshev.psi (√(n : ℝ)) +
        (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) =
        ∑ q ∈ Icc 1 n, ((1 / 2 : ℝ) * ((1 + chi4 q) * Λ q) +
          (if q ≤ Nat.sqrt n then Λ q else 0) + (if ¬ q.Prime then Λ q else 0)) := by
      rw [psi1_nat, Finset.mul_sum, hpsi_sn, hpsi_diff]
      have hsn_sub : Icc 1 (Nat.sqrt n) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.sqrt_le_self n)
      have h1 : ∑ q ∈ Icc 1 (Nat.sqrt n), Λ q =
          ∑ q ∈ Icc 1 n, (if q ≤ Nat.sqrt n then Λ q else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext q; simp only [mem_filter, mem_Icc]
        have := Nat.sqrt_le_self n; omega
      have h2 : ∑ q ∈ (Icc 1 n).filter (fun q => ¬ q.Prime), Λ q =
          ∑ q ∈ Icc 1 n, (if ¬ q.Prime then Λ q else 0) := by
        rw [Finset.sum_filter]
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hsum_rhs]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hlam_nn : 0 ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
    have hterm1_nn : 0 ≤ (1 / 2 : ℝ) * ((1 + chi4 q) * Λ q) :=
      mul_nonneg (by norm_num) (mul_nonneg (one_add_chi4_nonneg q) hlam_nn)
    have hbit_le : ((n / q : ℕ) : ℝ) - 2 * (((n / 2) / q : ℕ) : ℝ) ≤ 1 := by
      have hdiv2 : (n / 2) / q = (n / q) / 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2 q]
      rw [hdiv2]
      have hnat : n / q ≤ 2 * ((n / q) / 2) + 1 := by omega
      have hR : ((n / q : ℕ) : ℝ) ≤ 2 * (((n / q) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    by_cases hqp : q.Prime
    · by_cases hq_le : q ≤ Nat.sqrt n
      · simp only [hq_le, hqp, ↓reduceIte, not_true_eq_false, add_zero]
        nlinarith
      · push Not at hq_le
        by_cases hq2 : q = 2
        · exfalso; have : 2 ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by omega); omega
        · have hodd : q % 2 = 1 := by
            obtain ⟨k, hk⟩ := hqp.odd_of_ne_two hq2; omega
          have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases hmod4 with hq1_4 | hq3_4
          · have hc : chi4 q = 1 := chi4_eq_one_of_mod_four_eq_one hq1_4
            have hite1 : (0 : ℝ) ≤ if q ≤ Nat.sqrt n then Λ q else 0 := by split_ifs <;> linarith
            have hite2 : (0 : ℝ) ≤ if ¬ q.Prime then Λ q else 0 := by
              rw [if_neg (not_not.mpr hqp)]
            rw [hc]
            nlinarith
          · -- `q > √n` and `q % 4 = 3`: `(n !).factorization q = n / q` is EVEN, so term = 0!
            have hlt_sq : n < q ^ 2 := by
              have h1 : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
              have h2 : Nat.sqrt n + 1 ≤ q := hq_le
              exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
            have hlog_lt : Nat.log q n < 2 := Nat.log_lt_of_lt_pow (by omega) hlt_sq
            have hfac := Nat.factorization_factorial hqp (n := n) (b := 2) hlog_lt
            have hsum1 : ∑ i ∈ Ico 1 2, n / q ^ i = n / q := by
              rw [show Ico 1 2 = {1} from by decide, Finset.sum_singleton, pow_one]
            rw [hsum1] at hfac
            have hev := e399s2_even_factorization hqp hq3_4 (Nat.factorial_ne_zero n) heq
            rw [hfac] at hev
            obtain ⟨k, hk⟩ := hev
            have hdiv2 : (n / 2) / q = k := by
              rw [Nat.div_div_eq_div_mul, mul_comm 2 q, ← Nat.div_div_eq_div_mul, hk]
              omega
            have hzero : ((n / q : ℕ) : ℝ) - 2 * (((n / 2) / q : ℕ) : ℝ) = 0 := by
              rw [hk, hdiv2]; push_cast; ring
            rw [hzero, mul_zero]
            have hite1 : (0 : ℝ) ≤ if q ≤ Nat.sqrt n then Λ q else 0 := by split_ifs <;> linarith
            have hite2 : (0 : ℝ) ≤ if ¬ q.Prime then Λ q else 0 := by
              rw [if_neg (not_not.mpr hqp)]
            linarith
    · simp only [hqp, not_false_eq_true, ↓reduceIte]
      have hite1 : (0 : ℝ) ≤ if q ≤ Nat.sqrt n then Λ q else 0 := by split_ifs <;> linarith
      nlinarith
  -- Step 3: Plug in `psi1_le`, `psi_le_113_mul`, `Chebyshev.psi_sub_theta_le`, and close!
  have hpsi1 := psi1_le n
  have hpsi_sn := psi_le_113_mul (Real.sqrt_nonneg (n : ℝ))
  have hpsi_th := Chebyshev.psi_sub_theta_le hn_ge1
  have hn_geR : (1200000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- `n^(1/5) ≥ 260` (since `260^5 = 1188137600000 < 1200000000000`), so `n^(4/5) ≤ n / 260`!
  have hn45_le : (n : ℝ) ^ (4 / 5 : ℝ) ≤ (n : ℝ) / 260 := by
    have h15 : (260 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      have h5 : (260 : ℝ) ^ (5 : ℕ) ≤ ((n : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hn_pos.le]
        norm_num; linarith
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 5 ≠ 0)
      linarith
    have hmul : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h45_nn : 0 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by positivity
    nlinarith
  -- `√n ≥ 10^6`, so `√n ≤ n / 10^6` and `log n ≤ 30 + √n / 10^6`, hence `√n log n ≤ 31 / 10^6 * n`!
  have hsn_ge : (1000000 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith [show (1000000 : ℝ) ^ 2 ≤ 1200000000000 by norm_num]
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := by linarith
  have hsn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsn_le_n : √(n : ℝ) ≤ (1 / 1000000 : ℝ) * (n : ℝ) := by nlinarith
  have hlog_sn : Real.log (n : ℝ) ≤ 28 + (2 / 1000000 : ℝ) * √(n : ℝ) := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos (div_pos hsn_pos (by norm_num : (0 : ℝ) < 1000000))
    rw [Real.log_div hsn_pos.ne' (by norm_num)] at h2
    have hlog106 : Real.log 1000000 < 15 := by
      have hpow : (1000000 : ℝ) < (2 : ℝ) ^ 20 := by norm_num
      have h := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow] at h; push_cast at h
      linarith [Real.log_two_lt_d9]
    linarith
  have hsn_log_le : √(n : ℝ) * Real.log (n : ℝ) ≤ (30 / 1000000 : ℝ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_sn hsn_pos.le
    nlinarith [hsn_sq, hsn_le_n]
  have hlog_le_n : Real.log (n : ℝ) ≤ (30 / 1000000 : ℝ) * (n : ℝ) := by
    nlinarith [hsn_ge, hsn_log_le]
  have hlog2 := Real.log_two_gt_d9
  nlinarith [hLB, hUB, hpsi1, hpsi_sn, hpsi_th, hn45_le, hsn_le_n, hsn_log_le, hlog_le_n, hn_geR]

/- ## Section 4: Small cases `0 ≤ n ≤ 6` and main theorem -/

theorem erdos_399.variants.sum_two_squares :
    ∀ {n x y : ℕ}, 1 < x * y → n ! = x ^ 2 + y ^ 2 →
      n = 6 ∧ (x = 12 ∧ y = 24 ∨ x = 24 ∧ y = 12) := by
  intro n x y hxy heq
  rcases lt_or_ge n 7 with hn7 | hn7
  · interval_cases n
    · -- n = 0
      have hx1 : 1 ≤ x := by by_contra h; simp [show x = 0 by omega] at hxy
      have hy1 : 1 ≤ y := by by_contra h; simp [show y = 0 by omega] at hxy
      have : 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
      simp at heq; omega
    · -- n = 1
      have hx1 : 1 ≤ x := by by_contra h; simp [show x = 0 by omega] at hxy
      have hy1 : 1 ≤ y := by by_contra h; simp [show y = 0 by omega] at hxy
      have : 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
      simp at heq; omega
    · -- n = 2
      have hge5 : 5 ≤ x ^ 2 + y ^ 2 := by
        have hx1 : 1 ≤ x := by by_contra h; simp [show x = 0 by omega] at hxy
        have hy1 : 1 ≤ y := by by_contra h; simp [show y = 0 by omega] at hxy
        have h2 : 2 ≤ x ∨ 2 ≤ y := by by_contra hc; push Not at hc; nlinarith
        rcases h2 with h | h <;> nlinarith
      simp at heq; omega
    · -- n = 3: `3! = 6`
      exfalso; exact e399s2_no_prime_in_half_interval heq (by decide : Nat.Prime 3) (by decide)
        (by norm_num) (by norm_num)
    · -- n = 4: `4! = 24`
      exfalso; exact e399s2_no_prime_in_half_interval heq (by decide : Nat.Prime 3) (by decide)
        (by norm_num) (by norm_num)
    · -- n = 5: `5! = 120`
      exfalso; exact e399s2_no_prime_in_half_interval heq (by decide : Nat.Prime 3) (by decide)
        (by norm_num) (by norm_num)
    · -- n = 6: `6! = 720`
      refine ⟨rfl, ?_⟩
      have h720 : x ^ 2 + y ^ 2 = 720 := by
        rw [← heq]; decide
      have hx26 : x ≤ 26 := by nlinarith
      have hy26 : y ≤ 26 := by nlinarith
      have hfin : ∀ a ≤ 26, ∀ b ≤ 26, a ^ 2 + b ^ 2 = 720 →
          a = 12 ∧ b = 24 ∨ a = 24 ∧ b = 12 := by decide
      exact hfin x hx26 y hy26 h720
  · exfalso
    rcases le_or_gt n 1200000000000 with hmed | hlarge
    · exact e399s2_medium_impossible heq hn7 hmed
    · exact e399s2_large_impossible heq (by omega)

end OpenProofs.Erdos399
