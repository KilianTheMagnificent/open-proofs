import FormalConjectures.OEIS.«303639»

/-!
# `OeisA303639.conjecture.counterexample`

Upstream: `OeisA303639.conjecture.counterexample` (category research solved), `FormalConjectures/OEIS/303639.lean` line 101.
Proof idea: Using the recurrence `(n + 2) * C(2n + 3, n + 1) = 2 * (2n + 3) * C(2n + 1, n)`, we show
`n ↦ C(2n + 1, n)` is monotone and compute its values for `0 ≤ n ≤ 16`. Since `C(33, 16) = 1166803110 > 800322180`,
any representation `800322180 = a^2 + b^2 + C(2c + 1, c) + C(2d + 1, d)` must satisfy `c, d ≤ 15`, and by symmetry
we may assume `c ≤ d`. Each of the 136 remainders `m = 800322180 - C(2c + 1, c) - C(2d + 1, d)` fails to be a sum of
two squares: 74 have `m / 4^k ≡ 3 (mod 4)` or `≡ 6 (mod 8)` for some `k ≤ 3`, and the remaining 62 are divisible by
an odd power `p^(2k + 1)` (`k ≤ 2`) of one of 18 primes `p ≡ 3 (mod 4)` with `p ≤ 2819`. Both obstructions are proved
elementarily by descent and verified across all 136 pairs by kernel `decide` together with `norm_num` primality proofs.
-/

open OeisA303639

namespace OpenProofs.OeisA303639

private def o303639_binomList : List ℕ :=
  [1, 3, 10, 35, 126, 462, 1716, 6435, 24310, 92378, 352716,
   1352078, 5200300, 20058300, 77558760, 300540195, 1166803110]

private def o303639_binom (n : ℕ) : ℕ :=
  o303639_binomList.getD n 0

private lemma o303639_choose_step (n : ℕ) :
    (n + 2) * (2 * (n + 1) + 1).choose (n + 1) = 2 * (2 * n + 3) * (2 * n + 1).choose n := by
  have h1 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
    congr 1
    omega
  have h2 : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ, h1]
    omega
  have h3 : (2 * n + 3).choose (n + 1) = (2 * n + 3).choose (n + 2) := by
    rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 3)]
    congr 1
    omega
  have h4 : (2 * n + 3) * (2 * n + 2).choose (n + 1) = (2 * n + 3).choose (n + 2) * (n + 2) :=
    Nat.add_one_mul_choose_eq (2 * n + 2) (n + 1)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, h3, mul_comm, ← h4, h2]
  ring

private lemma o303639_choose_mono : Monotone (fun n : ℕ => (2 * n + 1).choose n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := o303639_choose_step n
  have hle : (n + 2) * (2 * n + 1).choose n ≤ 2 * (2 * n + 3) * (2 * n + 1).choose n :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (h.symm ▸ hle) (by omega)

private lemma o303639_binom_step_ok :
    ((List.range 16).all fun n =>
      (n + 2) * o303639_binom (n + 1) == 2 * (2 * n + 3) * o303639_binom n) = true := by
  decide

private lemma o303639_choose_eq_binom (n : ℕ) (hn : n ≤ 16) :
    (2 * n + 1).choose n = o303639_binom n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hk : k < 16 := by omega
    have hstep := o303639_choose_step k
    have htab : (k + 2) * o303639_binom (k + 1) = 2 * (2 * k + 3) * o303639_binom k := by
      have hall := List.all_eq_true.mp o303639_binom_step_ok k (List.mem_range.mpr hk)
      exact beq_iff_eq.mp hall
    rw [ih (by omega)] at hstep
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 2) (hstep.trans htab.symm)

private lemma o303639_sq_add_sq_mod8 (a b : ℕ) :
    (a ^ 2 + b ^ 2) % 4 ≠ 3 ∧ (a ^ 2 + b ^ 2) % 8 ≠ 6 := by
  have ha : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have hb : b = 4 * (b / 4) + b % 4 := (Nat.div_add_mod b 4).symm
  have hq : a ^ 2 + b ^ 2 =
      8 * (2 * (a / 4) ^ 2 + (a / 4) * (a % 4) + 2 * (b / 4) ^ 2 + (b / 4) * (b % 4)) +
        ((a % 4) ^ 2 + (b % 4) ^ 2) := by
    calc
      a ^ 2 + b ^ 2 = (4 * (a / 4) + a % 4) ^ 2 + (4 * (b / 4) + b % 4) ^ 2 := by
        rw [← ha, ← hb]
      _ = 8 * (2 * (a / 4) ^ 2 + (a / 4) * (a % 4) + 2 * (b / 4) ^ 2 + (b / 4) * (b % 4)) +
            ((a % 4) ^ 2 + (b % 4) ^ 2) := by ring
  have hlt_a : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hlt_b : b % 4 < 4 := Nat.mod_lt b (by omega)
  set ra : ℕ := a % 4
  set rb : ℕ := b % 4
  interval_cases ra <;> interval_cases rb <;> omega

private lemma o303639_two_dvd_of_four_dvd_sq_add_sq {a b : ℕ} (h : 4 ∣ a ^ 2 + b ^ 2) :
    2 ∣ a ∧ 2 ∣ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  have hq : a ^ 2 + b ^ 2 =
      4 * ((a / 2) ^ 2 + (a / 2) * (a % 2) + (b / 2) ^ 2 + (b / 2) * (b % 2)) +
        ((a % 2) ^ 2 + (b % 2) ^ 2) := by
    calc
      a ^ 2 + b ^ 2 = (2 * (a / 2) + a % 2) ^ 2 + (2 * (b / 2) + b % 2) ^ 2 := by
        rw [← ha, ← hb]
      _ = 4 * ((a / 2) ^ 2 + (a / 2) * (a % 2) + (b / 2) ^ 2 + (b / 2) * (b % 2)) +
            ((a % 2) ^ 2 + (b % 2) ^ 2) := by ring
  obtain ⟨t, ht⟩ := h
  have hlt_a : a % 2 < 2 := Nat.mod_lt a (by omega)
  have hlt_b : b % 2 < 2 := Nat.mod_lt b (by omega)
  have hmod : a % 2 = 0 ∧ b % 2 = 0 := by
    set ra : ℕ := a % 2
    set rb : ℕ := b % 2
    interval_cases ra <;> interval_cases rb <;> omega
  exact ⟨Nat.dvd_of_mod_eq_zero hmod.1, Nat.dvd_of_mod_eq_zero hmod.2⟩

private lemma o303639_not_sum_two_sq_mod4 (k m : ℕ)
    (hdvd : 4 ^ k ∣ m)
    (hmod : (m / 4 ^ k) % 4 = 3 ∨ (m / 4 ^ k) % 8 = 6) :
    ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m := by
  induction k generalizing m with
  | zero =>
    intro a b hab
    simp only [pow_zero, Nat.div_one] at hmod
    have h8 := o303639_sq_add_sq_mod8 a b
    omega
  | succ k ih =>
    intro a b hab
    have h4 : 4 ∣ m := dvd_trans ⟨4 ^ k, by rw [pow_succ']⟩ hdvd
    have ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := o303639_two_dvd_of_four_dvd_sq_add_sq (hab ▸ h4)
    have h4m : 4 * (a' ^ 2 + b' ^ 2) = m := by
      rw [← hab, ha', hb']
      ring
    have hm' : a' ^ 2 + b' ^ 2 = m / 4 := by omega
    have hdvd' : 4 ^ k ∣ m / 4 := by
      obtain ⟨r, hr⟩ := hdvd
      refine ⟨r, ?_⟩
      have hmul : m = 4 * (4 ^ k * r) := by
        calc
          m = 4 ^ (k + 1) * r := hr
          _ = 4 * (4 ^ k * r) := by rw [pow_succ']; ring
      omega
    have hdiv : (m / 4) / 4 ^ k = m / 4 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    exact ih (m / 4) hdvd' (hdiv ▸ hmod) a' b' hm'

private lemma o303639_prime_dvd_of_dvd_sq_add_sq {p a b : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (h : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr h
  by_cases hb : (b : ZMod p) = 0
  · have ha : (a : ZMod p) = 0 := by
      rw [hb] at h0
      simpa using h0
    exact ⟨(ZMod.natCast_eq_zero_iff a p).mp ha, (ZMod.natCast_eq_zero_iff b p).mp hb⟩
  · exfalso
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
      have h1 : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
      calc
        (-1 : ZMod p) = -((b : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2) := by
          rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
        _ = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by rw [← neg_mul, ← h1]
        _ = ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) := by ring
    exact ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq) hp3

private lemma o303639_not_sum_two_sq_prime (p k m : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (hdvd : p ^ (2 * k + 1) ∣ m) (hndvd : ¬ p ^ (2 * k + 2) ∣ m) :
    ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m := by
  induction k generalizing m with
  | zero =>
    intro a b hab
    simp only [Nat.mul_zero, Nat.zero_add, pow_one] at hdvd hndvd
    have ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := o303639_prime_dvd_of_dvd_sq_add_sq hp hp3 (hab ▸ hdvd)
    apply hndvd
    refine ⟨a' ^ 2 + b' ^ 2, ?_⟩
    rw [← hab, ha', hb']
    ring
  | succ k ih =>
    intro a b hab
    have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by omega : 2 * (k + 1) + 1 ≠ 0)) hdvd
    have ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := o303639_prime_dvd_of_dvd_sq_add_sq hp hp3 (hab ▸ hpm)
    have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hm_eq : p ^ 2 * (a' ^ 2 + b' ^ 2) = m := by
      rw [← hab, ha', hb']
      ring
    have hm' : a' ^ 2 + b' ^ 2 = m / p ^ 2 := by
      rw [← hm_eq, Nat.mul_div_cancel_left _ hp2pos]
    have hdvd' : p ^ (2 * k + 1) ∣ m / p ^ 2 := by
      obtain ⟨r, hr⟩ := hdvd
      refine ⟨r, ?_⟩
      have hmul : m = p ^ 2 * (p ^ (2 * k + 1) * r) := by
        calc
          m = p ^ (2 * (k + 1) + 1) * r := hr
          _ = p ^ 2 * (p ^ (2 * k + 1) * r) := by
            rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add, mul_assoc]
      rw [hmul, Nat.mul_div_cancel_left _ hp2pos]
    have hndvd' : ¬ p ^ (2 * k + 2) ∣ m / p ^ 2 := by
      rintro ⟨r, hr⟩
      apply hndvd
      refine ⟨r, ?_⟩
      have hp2dvd : p ^ 2 ∣ m := ⟨a' ^ 2 + b' ^ 2, hm_eq.symm⟩
      calc
        m = p ^ 2 * (m / p ^ 2) := (Nat.mul_div_cancel' hp2dvd).symm
        _ = p ^ 2 * (p ^ (2 * k + 2) * r) := by rw [hr]
        _ = p ^ (2 * (k + 1) + 2) * r := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
    exact ih (m / p ^ 2) hdvd' hndvd' a' b' hm'

private def o303639_primes : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 59, 67, 139, 163, 223, 227, 467, 563, 647, 719, 2819]

private lemma o303639_primes_spec : ∀ p ∈ o303639_primes, p.Prime ∧ p % 4 = 3 := by
  intro p hp
  simp only [o303639_primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num⟩

private def o303639_mod4Check (m : ℕ) : Bool :=
  ([0, 1, 2, 3] : List ℕ).any fun k =>
    let q := 4 ^ k
    m % q == 0 && ((m / q) % 4 == 3 || (m / q) % 8 == 6)

private def o303639_primeCheck (m : ℕ) : Bool :=
  o303639_primes.any fun p =>
    m % p == 0 &&
      ([0, 1, 2] : List ℕ).any fun k =>
        m % p ^ (2 * k + 1) == 0 && m % p ^ (2 * k + 2) != 0

private def o303639_obstructed (m : ℕ) : Bool :=
  o303639_mod4Check m || o303639_primeCheck m

private lemma o303639_not_sum_two_sq_of_obstructed {m : ℕ} (h : o303639_obstructed m = true) :
    ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m := by
  simp only [o303639_obstructed, Bool.or_eq_true] at h
  rcases h with h4 | hp
  · simp only [o303639_mod4Check, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h4
    obtain ⟨k, _, hdvd, hmod⟩ := h4
    exact o303639_not_sum_two_sq_mod4 k m (Nat.dvd_of_mod_eq_zero hdvd) hmod
  · simp only [o303639_primeCheck, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] at hp
    obtain ⟨p, hp_mem, _, k, _, hdvd, hndvd⟩ := hp
    have ⟨hprime, hp3⟩ := o303639_primes_spec p hp_mem
    exact o303639_not_sum_two_sq_prime p k m hprime hp3
      (Nat.dvd_of_mod_eq_zero hdvd)
      (fun h => hndvd (Nat.mod_eq_zero_of_dvd h))

private lemma o303639_all_obstructed :
    ((List.range 16).all fun c =>
      (List.range 16).all fun d =>
        decide (d < c) || o303639_obstructed (800322180 - o303639_binom c - o303639_binom d)) =
      true := by
  decide

private lemma o303639_no_rep_ordered {a b c d : ℕ} (hc : c ≤ 15) (hd : d ≤ 15) (hcd : c ≤ d)
    (heq : 800322180 = a ^ 2 + b ^ 2 + (2 * c + 1).choose c + (2 * d + 1).choose d) : False := by
  rw [o303639_choose_eq_binom c (by omega), o303639_choose_eq_binom d (by omega)] at heq
  have h1 := List.all_eq_true.mp o303639_all_obstructed c (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  have hob : o303639_obstructed (800322180 - o303639_binom c - o303639_binom d) = true :=
    h2.resolve_left (by omega)
  exact o303639_not_sum_two_sq_of_obstructed hob a b (by omega)

theorem conjecture.counterexample : ¬ A 800322180 := by
  change ¬ ∃ a b c d : ℕ,
    800322180 = a ^ 2 + b ^ 2 + (2 * c + 1).choose c + (2 * d + 1).choose d
  rintro ⟨a, b, c, d, heq⟩
  have h16 : (2 * 16 + 1).choose 16 = 1166803110 := by
    simpa [o303639_binom, o303639_binomList] using o303639_choose_eq_binom 16 (le_refl 16)
  have hc : c ≤ 15 := by
    by_contra h
    have hge : 1166803110 ≤ (2 * c + 1).choose c := by
      rw [← h16]
      exact o303639_choose_mono (by omega)
    omega
  have hd : d ≤ 15 := by
    by_contra h
    have hge : 1166803110 ≤ (2 * d + 1).choose d := by
      rw [← h16]
      exact o303639_choose_mono (by omega)
    omega
  rcases le_total c d with hcd | hdc
  · exact o303639_no_rep_ordered hc hd hcd heq
  · exact o303639_no_rep_ordered (a := a) (b := b) hd hc hdc (by omega)

end OpenProofs.OeisA303639
