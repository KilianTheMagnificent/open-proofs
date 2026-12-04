import FormalConjectures.ErdosProblems.«672»
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Int.Basic

/-!
# `Erdos672.erdos_672.variants.euler`

Upstream: `Erdos672.erdos_672.variants.euler` (category research solved), `FormalConjectures/ErdosProblems/672.lean` line 48.
Proof idea: Unpacking the 4-term arithmetic progression `n, n + d, n + 2d, n + 3d` with `n, d > 0`
and `gcd(n, d) = 1` gives `n (n + d) (n + 2d) (n + 3d) = q^2`. Passing to the reduced ratio
`r / s = 2n / (n + 3d)` yields `s * r * (r + s) * (r + 4s) = z^2` with `0 < r < 2s` and
`gcd(r, s) = 1`. Elementary coprimality and mod-3/mod-4 analysis reduces this equation either to
the simultaneous Pythagorean system `x^2 + y^2 = z^2, x^2 + 4y^2 = w^2` (`e672_Star w`) or to four
odd coprime squares in arithmetic progression (`e672_FourSqAP C`). We establish an infinite
ping-pong descent between `e672_Star w` and `e672_FourSqAP C` (using
`PythagoreanTriple.coprime_classification'` and coprime square factoring), showing
`e672_Star w → ∃ C < w, e672_FourSqAP C` and `e672_FourSqAP C → ∃ w' < C, e672_Star w'`,
which yields a contradiction by strong induction.
-/

open Erdos672

namespace OpenProofs.Erdos672

/- ### Elementary arithmetic helpers -/

private lemma e672_dvd_sub {p a b : ℕ} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a - b := by
  obtain ⟨ka, rfl⟩ := ha
  obtain ⟨kb, rfl⟩ := hb
  exact ⟨ka - kb, (Nat.mul_sub p ka kb).symm⟩

private lemma e672_dvd_of_dvd_add_left {p a b : ℕ} (h : p ∣ a + b) (ha : p ∣ a) : p ∣ b := by
  have := e672_dvd_sub h ha
  rwa [Nat.add_sub_cancel_left] at this

private lemma e672_dvd_of_dvd_add_right {p a b : ℕ} (h : p ∣ a + b) (hb : p ∣ b) : p ∣ a := by
  have := e672_dvd_sub h hb
  rwa [Nat.add_sub_cancel] at this

private lemma e672_coprime_of_prime {a b : ℕ}
    (h : ∀ p, Nat.Prime p → p ∣ a → p ∣ b → False) : Nat.Coprime a b := by
  by_contra hnc
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnc
  exact h p hp (hpd.trans (Nat.gcd_dvd_left a b)) (hpd.trans (Nat.gcd_dvd_right a b))

private lemma e672_not_dvd_of_coprime {p a b : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime a b) (ha : p ∣ a) (hb : p ∣ b) : False := by
  have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [hcop.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma e672_prime_dvd_of_dvd_two_mul {p a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h : p ∣ 2 * a) : p ∣ a :=
  (hp.dvd_mul.mp h).resolve_left fun hd =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)

private lemma e672_prime_dvd_of_dvd_three_mul {p a : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (h : p ∣ 3 * a) : p ∣ a :=
  (hp.dvd_mul.mp h).resolve_left fun hd =>
    hp3 ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left hp.ne_one)

private lemma e672_prime_dvd_of_dvd_four_mul {p a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h : p ∣ 4 * a) : p ∣ a := by
  have h' : p ∣ 2 * (2 * a) := by convert h using 1; ring
  exact e672_prime_dvd_of_dvd_two_mul hp hp2 (e672_prime_dvd_of_dvd_two_mul hp hp2 h')

private lemma e672_left_sq_of_coprime_mul {a b k : ℕ}
    (hcop : Nat.Coprime a b) (h : a * b = k ^ 2) : ∃ u : ℕ, a = u ^ 2 := by
  have hint : (a : ℤ) * (b : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast h
  have hgcd : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
  obtain ⟨u, hu | hu⟩ := Int.sq_of_gcd_eq_one hgcd hint
  · refine ⟨u.natAbs, ?_⟩
    have : (a : ℤ) = (u.natAbs : ℤ) ^ 2 := by rw [hu, Int.natAbs_sq]
    exact_mod_cast this
  · refine ⟨0, ?_⟩
    have : (a : ℤ) ≤ 0 := by nlinarith only [hu, sq_nonneg u]
    omega

private lemma e672_sq_of_coprime_mul {a b k : ℕ}
    (hcop : Nat.Coprime a b) (h : a * b = k ^ 2) :
    (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) :=
  ⟨e672_left_sq_of_coprime_mul hcop h,
    e672_left_sq_of_coprime_mul hcop.symm (by rw [mul_comm]; exact h)⟩

private lemma e672_three_dvd_of_sq_add_sq {a b : ℕ} (h : 3 ∣ a ^ 2 + b ^ 2) :
    3 ∣ a ∧ 3 ∣ b := by
  have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have h1 : (a ^ 2 + b ^ 2) % 3 = ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod a 2 3, Nat.pow_mod b 2 3, ← Nat.add_mod]
  rw [h1] at hmod
  have ha : a % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by omega)
  have h0 : a % 3 = 0 ∧ b % 3 = 0 := by
    generalize a % 3 = x at ha hmod
    generalize b % 3 = y at hb hmod
    interval_cases x <;> interval_cases y <;> omega
  exact ⟨Nat.dvd_iff_mod_eq_zero.mpr h0.1, Nat.dvd_iff_mod_eq_zero.mpr h0.2⟩

private lemma e672_not_three_dvd_sq_add_sq {a b : ℕ} (hcop : Nat.Coprime a b) :
    ¬ 3 ∣ a ^ 2 + b ^ 2 := by
  intro h
  obtain ⟨ha, hb⟩ := e672_three_dvd_of_sq_add_sq h
  exact e672_not_dvd_of_coprime Nat.prime_three hcop ha hb

private lemma e672_sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod n 2 4]
  have hn : n % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize n % 4 = x at hn
  interval_cases x <;> omega

private lemma e672_odd_sq_mod_four {n : ℕ} (hn : Odd n) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  omega

private lemma e672_even_of_odd_sq_add_sq {x y z : ℕ}
    (hx : Odd x) (h : x ^ 2 + y ^ 2 = z ^ 2) : Even y := by
  rcases Nat.even_or_odd y with hy | hy
  · exact hy
  · exfalso
    have hx4 := e672_odd_sq_mod_four hx
    have hy4 := e672_odd_sq_mod_four hy
    have hz4 := e672_sq_mod_four z
    omega

private lemma e672_odd_of_sq_odd {n : ℕ} (h : Odd (n ^ 2)) : Odd n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
  · obtain ⟨m, hm⟩ := h
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · exact ho

private lemma e672_odd_iff_mod_two {n : ℕ} : Odd n ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

private lemma e672_ne_two_of_dvd_odd {p n : ℕ} (hn : Odd n) (hp : p ∣ n) : p ≠ 2 := by
  intro h2
  subst h2
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨m, hm⟩ := hp
  omega

private lemma e672_coprime_of_sq_left {a b : ℕ} (h : Nat.Coprime (a ^ 2) b) : Nat.Coprime a b :=
  h.coprime_dvd_left ⟨a, sq a⟩

private lemma e672_coprime_of_sq_right {a b : ℕ} (h : Nat.Coprime a (b ^ 2)) : Nat.Coprime a b :=
  h.coprime_dvd_right ⟨b, sq b⟩

private lemma e672_coprime_of_sq_both {a b : ℕ} (h : Nat.Coprime (a ^ 2) (b ^ 2)) :
    Nat.Coprime a b :=
  e672_coprime_of_sq_right (e672_coprime_of_sq_left h)

private lemma e672_eq_of_sq_eq_sq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith only [h]

private lemma e672_opp_parity_of_sq_add_three_sq {a b : ℕ}
    (h : (a ^ 2 + 3 * b ^ 2) % 2 = 1) : (a + b) % 2 = 1 := by
  have h1 : (a ^ 2 + 3 * b ^ 2) % 2 = ((a % 2) ^ 2 + 3 * (b % 2) ^ 2) % 2 := by
    rw [Nat.add_mod, Nat.pow_mod a 2 2, Nat.mul_mod 3, Nat.pow_mod b 2 2, ← Nat.mul_mod 3,
        ← Nat.add_mod]
  rw [h1] at h
  have ha : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb : b % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod a b 2]
  generalize a % 2 = x at ha h ⊢
  generalize b % 2 = y at hb h ⊢
  interval_cases x <;> interval_cases y <;> omega

/- ### The two descent predicates -/

/-- Simultaneous Pythagorean system `x^2 + y^2 = z^2` and `x^2 + 4y^2 = w^2`. -/
private def e672_Star (w : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
    Nat.Coprime x y ∧ Odd x ∧ Even y ∧
    x ^ 2 + y ^ 2 = z ^ 2 ∧ x ^ 2 + 4 * y ^ 2 = w ^ 2

/-- Four odd positive coprime squares in nontrivial arithmetic progression, largest equal to `C`. -/
private def e672_FourSqAP (C : ℕ) : Prop :=
  ∃ a b e c D : ℕ, 0 < a ∧ 0 < D ∧
    Nat.Coprime a b ∧ Odd a ∧ Odd b ∧ Odd e ∧ Odd c ∧
    a ^ 2 + D = b ^ 2 ∧ b ^ 2 + D = e ^ 2 ∧ e ^ 2 + D = c ^ 2 ∧
    c ^ 2 = C

/- ### Part A: `e672_Star w → ∃ C < w, e672_FourSqAP C` -/

private lemma e672_star_subcase_a {m n u v w : ℕ}
    (hnm : n < m) (hu0 : 0 < u) (_hv0 : 0 < v) (hcop_uv : Nat.Coprime u v)
    (hw_odd : Odd w) (hw_eq : w = v ^ 2 + 3 * u ^ 2)
    (hz_pos : 3 * u ^ 2 < v ^ 2)
    (hmn_2uv : m * n = 2 * u * v)
    (hmn_sq : m ^ 2 + n ^ 2 = v ^ 2 + 3 * u ^ 2) :
    ∃ C < w, e672_FourSqAP C := by
  have hv_gt_u : u < v := by nlinarith only [hu0, hz_pos]
  have hsub_z : ((m : ℤ) - n) ^ 2 = ((v : ℤ) - u) * ((v : ℤ) - 3 * u) := by
    have h1 : (m : ℤ) * n = 2 * u * v := by exact_mod_cast hmn_2uv
    have h2 : (m : ℤ) ^ 2 + (n : ℤ) ^ 2 = (v : ℤ) ^ 2 + 3 * (u : ℤ) ^ 2 := by
      exact_mod_cast hmn_sq
    nlinarith only [h1, h2]
  have hv_gt_3u : 3 * u < v := by
    have hpos1 : (0 : ℤ) < ((m : ℤ) - n) ^ 2 := sq_pos_of_pos (by omega)
    have hpos2 : (0 : ℤ) < (v : ℤ) - u := by omega
    have hpos3 : (0 : ℤ) < (v : ℤ) - 3 * u := by nlinarith only [hsub_z, hpos1, hpos2]
    omega
  have hprod_minus : (v - 3 * u) * (v - u) = (m - n) ^ 2 := by
    have h1 : 3 * u ≤ v := le_of_lt hv_gt_3u
    have h2 : u ≤ v := le_of_lt hv_gt_u
    have h3 : n ≤ m := le_of_lt hnm
    zify [h1, h2, h3]
    linarith only [hsub_z]
  have hprod_plus : (v + u) * (v + 3 * u) = (m + n) ^ 2 := by
    nlinarith only [hmn_2uv, hmn_sq]
  have huv_opp : (v + u) % 2 = 1 :=
    e672_opp_parity_of_sq_add_three_sq (by rw [← hw_eq]; exact e672_odd_iff_mod_two.mp hw_odd)
  have hcop_minus : Nat.Coprime (v - 3 * u) (v - u) := by
    apply e672_coprime_of_prime
    intro p hp h1 h2
    have hadd : (v - 3 * u) + 2 * u = v - u := by omega
    have hp2u : p ∣ 2 * u := e672_dvd_of_dvd_add_left (hadd.symm ▸ h2) h1
    have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd (e672_odd_iff_mod_two.mpr (by omega)) h2
    have hpu : p ∣ u := e672_prime_dvd_of_dvd_two_mul hp hp_ne2 hp2u
    have hv_add : (v - u) + u = v := by omega
    have hpv : p ∣ v := hv_add ▸ dvd_add h2 hpu
    exact e672_not_dvd_of_coprime hp hcop_uv hpu hpv
  have hcop_plus : Nat.Coprime (v + u) (v + 3 * u) := by
    apply e672_coprime_of_prime
    intro p hp h1 h2
    have hadd : (v + u) + 2 * u = v + 3 * u := by omega
    have hp2u : p ∣ 2 * u := e672_dvd_of_dvd_add_left (hadd.symm ▸ h2) h1
    have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd (e672_odd_iff_mod_two.mpr huv_opp) h1
    have hpu : p ∣ u := e672_prime_dvd_of_dvd_two_mul hp hp_ne2 hp2u
    have hpv : p ∣ v := e672_dvd_of_dvd_add_right h1 hpu
    exact e672_not_dvd_of_coprime hp hcop_uv hpu hpv
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := e672_sq_of_coprime_mul hcop_minus hprod_minus
  obtain ⟨⟨e, he⟩, ⟨c, hc⟩⟩ := e672_sq_of_coprime_mul hcop_plus hprod_plus
  have ha2_pos : 0 < a ^ 2 := by omega
  refine ⟨v + 3 * u, ?_, a, b, e, c, 2 * u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc.symm⟩
  · nlinarith only [hu0, hv_gt_3u, hw_eq]
  · nlinarith only [ha2_pos]
  · omega
  · exact e672_coprime_of_sq_both (by rw [← ha, ← hb]; exact hcop_minus)
  · exact e672_odd_of_sq_odd (by rw [← ha, e672_odd_iff_mod_two]; omega)
  · exact e672_odd_of_sq_odd (by rw [← hb, e672_odd_iff_mod_two]; omega)
  · exact e672_odd_of_sq_odd (by rw [← he, e672_odd_iff_mod_two]; omega)
  · exact e672_odd_of_sq_odd (by rw [← hc, e672_odd_iff_mod_two]; omega)
  · omega
  · omega
  · omega

private lemma e672_star_subcase_b {m n u v w : ℕ}
    (hnm : n < m) (_hu0 : 0 < u) (hv0 : 0 < v) (hcop_uv : Nat.Coprime u v)
    (h3_ndvd_u : ¬ 3 ∣ u)
    (hw_odd : Odd w) (hw_eq : w = 3 * v ^ 2 + u ^ 2)
    (hz_pos : u ^ 2 < 3 * v ^ 2)
    (hmn_2uv : m * n = 2 * u * v)
    (hmn_sq : m ^ 2 + n ^ 2 = 3 * v ^ 2 + u ^ 2) : False := by
  have hu_lt_3v : u < 3 * v := by nlinarith only [hv0, hz_pos]
  have hsub_z : ((m : ℤ) - n) ^ 2 = ((v : ℤ) - u) * (3 * (v : ℤ) - u) := by
    have h1 : (m : ℤ) * n = 2 * u * v := by exact_mod_cast hmn_2uv
    have h2 : (m : ℤ) ^ 2 + (n : ℤ) ^ 2 = 3 * (v : ℤ) ^ 2 + (u : ℤ) ^ 2 := by
      exact_mod_cast hmn_sq
    nlinarith only [h1, h2]
  have hu_lt_v : u < v := by
    have hpos1 : (0 : ℤ) < ((m : ℤ) - n) ^ 2 := sq_pos_of_pos (by omega)
    have hpos2 : (0 : ℤ) < 3 * (v : ℤ) - u := by omega
    have hpos3 : (0 : ℤ) < (v : ℤ) - u := by nlinarith only [hsub_z, hpos1, hpos2]
    omega
  have hprod_minus : (v - u) * (3 * v - u) = (m - n) ^ 2 := by
    have h1 : u ≤ v := le_of_lt hu_lt_v
    have h2 : u ≤ 3 * v := le_of_lt hu_lt_3v
    have h3 : n ≤ m := le_of_lt hnm
    zify [h1, h2, h3]
    linarith only [hsub_z]
  have hprod_plus : (v + u) * (3 * v + u) = (m + n) ^ 2 := by
    nlinarith only [hmn_2uv, hmn_sq]
  have huv_opp : (v + u) % 2 = 1 := by
    have h1 := e672_opp_parity_of_sq_add_three_sq
      (by rw [add_comm, ← hw_eq]; exact e672_odd_iff_mod_two.mp hw_odd)
    omega
  have hcop_minus : Nat.Coprime (v - u) (3 * v - u) := by
    apply e672_coprime_of_prime
    intro p hp h1 h2
    have hadd : (v - u) + 2 * v = 3 * v - u := by omega
    have hp2v : p ∣ 2 * v := e672_dvd_of_dvd_add_left (hadd.symm ▸ h2) h1
    have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd (e672_odd_iff_mod_two.mpr (by omega)) h1
    have hpv : p ∣ v := e672_prime_dvd_of_dvd_two_mul hp hp_ne2 hp2v
    have hv_add : (v - u) + u = v := by omega
    have hpu : p ∣ u := e672_dvd_of_dvd_add_left (hv_add.symm ▸ hpv) h1
    exact e672_not_dvd_of_coprime hp hcop_uv hpu hpv
  have hcop_plus : Nat.Coprime (v + u) (3 * v + u) := by
    apply e672_coprime_of_prime
    intro p hp h1 h2
    have hadd : (v + u) + 2 * v = 3 * v + u := by omega
    have hp2v : p ∣ 2 * v := e672_dvd_of_dvd_add_left (hadd.symm ▸ h2) h1
    have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd (e672_odd_iff_mod_two.mpr huv_opp) h1
    have hpv : p ∣ v := e672_prime_dvd_of_dvd_two_mul hp hp_ne2 hp2v
    have hpu : p ∣ u := e672_dvd_of_dvd_add_left h1 hpv
    exact e672_not_dvd_of_coprime hp hcop_uv hpu hpv
  obtain ⟨_, ⟨q1, hq1⟩⟩ := e672_sq_of_coprime_mul hcop_minus hprod_minus
  obtain ⟨_, ⟨q3, hq3⟩⟩ := e672_sq_of_coprime_mul hcop_plus hprod_plus
  have h3_sum : 3 ∣ q1 ^ 2 + q3 ^ 2 := ⟨2 * v, by omega⟩
  obtain ⟨h3q1, h3q3⟩ := e672_three_dvd_of_sq_add_sq h3_sum
  have h3_2u : 3 ∣ 2 * u := by
    have hadd : q1 ^ 2 + 2 * u = q3 ^ 2 := by omega
    exact e672_dvd_of_dvd_add_left (hadd.symm ▸ dvd_pow h3q3 two_ne_zero)
      (dvd_pow h3q1 two_ne_zero)
  have h3u : 3 ∣ u := e672_prime_dvd_of_dvd_two_mul Nat.prime_three (by decide) h3_2u
  exact h3_ndvd_u h3u

private lemma e672_star_to_fourSqAP {w : ℕ} (h : e672_Star w) :
    ∃ C < w, e672_FourSqAP C := by
  obtain ⟨x, y, z, hx0, hy0, hz0, hw0, hcop_xy, hx_odd, hy_even, hsq1, hsq2⟩ := h
  have hzw : z < w := by nlinarith only [hy0, hsq1, hsq2]
  have hz_odd : Odd z := by
    apply e672_odd_of_sq_odd
    rw [← hsq1]
    obtain ⟨kx, rfl⟩ := hx_odd
    obtain ⟨ky, rfl⟩ := hy_even
    exact ⟨2 * kx ^ 2 + 2 * kx + 2 * ky ^ 2, by ring⟩
  have hw_odd : Odd w := by
    apply e672_odd_of_sq_odd
    rw [← hsq2]
    obtain ⟨kx, rfl⟩ := hx_odd
    obtain ⟨ky, rfl⟩ := hy_even
    exact ⟨2 * kx ^ 2 + 2 * kx + 8 * ky ^ 2, by ring⟩
  have hcop_zw : Nat.Coprime z w := by
    apply e672_coprime_of_prime
    intro p hp hpz hpw
    have hpz2 : p ∣ z ^ 2 := dvd_pow hpz two_ne_zero
    have hpw2 : p ∣ w ^ 2 := dvd_pow hpw two_ne_zero
    have hp_3y2 : p ∣ 3 * y ^ 2 := by
      have hadd : z ^ 2 + 3 * y ^ 2 = w ^ 2 := by linarith only [hsq1, hsq2]
      exact e672_dvd_of_dvd_add_left (hadd.symm ▸ hpw2) hpz2
    have hp_3x2 : p ∣ 3 * x ^ 2 := by
      have hadd : w ^ 2 + 3 * x ^ 2 = 4 * z ^ 2 := by linarith only [hsq1, hsq2]
      exact e672_dvd_of_dvd_add_left (hadd.symm ▸ dvd_mul_of_dvd_right hpz2 4) hpw2
    by_cases hp3 : p = 3
    · subst hp3
      exact e672_not_three_dvd_sq_add_sq hcop_xy (hsq1.symm ▸ hpz2)
    · have hpy : p ∣ y := hp.dvd_of_dvd_pow (e672_prime_dvd_of_dvd_three_mul hp hp3 hp_3y2)
      have hpx : p ∣ x := hp.dvd_of_dvd_pow (e672_prime_dvd_of_dvd_three_mul hp hp3 hp_3x2)
      exact e672_not_dvd_of_coprime hp hcop_xy hpx hpy
  -- Parametrize `x^2 + (2y)^2 = w^2`
  have hpt : PythagoreanTriple (x : ℤ) (2 * (y : ℤ)) (w : ℤ) := by
    unfold PythagoreanTriple
    have : (x : ℤ) ^ 2 + 4 * (y : ℤ) ^ 2 = (w : ℤ) ^ 2 := by exact_mod_cast hsq2
    linarith only [this]
  have hcop_x2y : Int.gcd (x : ℤ) (2 * (y : ℤ)) = 1 := by
    have hnat : Nat.Coprime x (2 * y) :=
      Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hx_odd) hcop_xy
    have : (2 * (y : ℤ)) = ((2 * y : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.gcd_natCast_natCast]
    exact hnat.gcd_eq_one
  have hx_mod2 : (x : ℤ) % 2 = 1 := by
    obtain ⟨kx, rfl⟩ := hx_odd; omega
  obtain ⟨mi, ni, htx, hty, htw, _, _, hm_nonneg⟩ :=
    hpt.coprime_classification' hcop_x2y hx_mod2 (by omega : (0 : ℤ) < (w : ℤ))
  have hm_pos : 0 < mi := by
    by_contra hle
    have : mi = 0 := by omega
    subst this
    omega
  have hn_pos : 0 < ni := by nlinarith only [hy0, hty, hm_pos]
  have hnm_lt : ni < mi := by nlinarith only [hx0, htx, hm_pos, hn_pos]
  set m : ℕ := mi.toNat
  set n : ℕ := ni.toNat
  have hm_cast : (m : ℤ) = mi := Int.toNat_of_nonneg (le_of_lt hm_pos)
  have hn_cast : (n : ℤ) = ni := Int.toNat_of_nonneg (le_of_lt hn_pos)
  have hnm : n < m := by omega
  have hy_mn : y = m * n := by
    have hty' : 2 * (y : ℤ) = 2 * (m : ℤ) * (n : ℤ) := by rwa [← hm_cast, ← hn_cast] at hty
    have : (y : ℤ) = (m : ℤ) * (n : ℤ) := by linarith only [hty']
    exact_mod_cast this
  have hw_mn : w = m ^ 2 + n ^ 2 := by
    have htw' : (w : ℤ) = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by rwa [← hm_cast, ← hn_cast] at htw
    exact_mod_cast htw'
  -- Factor `w^2 - z^2 = 3 * y^2`
  have hwz_even : 2 ∣ w - z := by
    obtain ⟨kw, rfl⟩ := hw_odd; obtain ⟨kz, rfl⟩ := hz_odd; exact ⟨kw - kz, by omega⟩
  have hwz_add_even : 2 ∣ w + z := by
    obtain ⟨kw, rfl⟩ := hw_odd; obtain ⟨kz, rfl⟩ := hz_odd; exact ⟨kw + kz + 1, by omega⟩
  obtain ⟨r, hr⟩ := hwz_even
  obtain ⟨s, hs⟩ := hwz_add_even
  have hw_rs : w = s + r := by omega
  have hz_rs : z + r = s := by omega
  have hcop_rs : Nat.Coprime r s := by
    apply e672_coprime_of_prime
    intro p hp hpr hps
    have hpw : p ∣ w := hw_rs.symm ▸ dvd_add hps hpr
    have hpz : p ∣ z := e672_dvd_of_dvd_add_right (hz_rs.symm ▸ hps) hpr
    exact e672_not_dvd_of_coprime hp hcop_zw hpz hpw
  obtain ⟨k, hk_y⟩ := hy_even
  have hy_2k : y = 2 * k := by omega
  have hrs_eq : r * s = 3 * k ^ 2 := by
    have h1 : 4 * (r * s) = 12 * k ^ 2 := by
      have h1' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast hsq1
      have h2' : (x : ℤ) ^ 2 + 4 * (y : ℤ) ^ 2 = (w : ℤ) ^ 2 := by exact_mod_cast hsq2
      have hr' : (w : ℤ) - z = 2 * (r : ℤ) := by omega
      have hs' : (w : ℤ) + z = 2 * (s : ℤ) := by omega
      have hy' : (y : ℤ) = 2 * (k : ℤ) := by omega
      have h3 : 4 * ((r : ℤ) * s) = 12 * (k : ℤ) ^ 2 := by
        nlinarith only [h1', h2', hr', hs', hy']
      exact_mod_cast h3
    omega
  have hk0 : 0 < k := by omega
  have h3_dvd_rs : 3 ∣ r * s := ⟨k ^ 2, hrs_eq⟩
  rcases Nat.prime_three.dvd_mul.mp h3_dvd_rs with h3r | h3s
  · obtain ⟨r1, rfl⟩ := h3r
    have hr1s : r1 * s = k ^ 2 := by linarith only [hrs_eq]
    have hcop_r1s : Nat.Coprime r1 s := hcop_rs.coprime_dvd_left (dvd_mul_left r1 3)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := e672_sq_of_coprime_mul hcop_r1s hr1s
    subst hu hv
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1s; omega)
    have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1s; omega)
    have hk_uv : k = u * v :=
      e672_eq_of_sq_eq_sq (by rw [mul_pow]; exact hr1s.symm)
    exact e672_star_subcase_a hnm hu0 hv0 (e672_coprime_of_sq_both hcop_r1s) hw_odd hw_rs
      (by omega) (by linarith only [hy_mn, hy_2k, hk_uv]) (by linarith only [hw_mn, hw_rs])
  · exfalso
    obtain ⟨s1, rfl⟩ := h3s
    have hrs1 : r * s1 = k ^ 2 := by linarith only [hrs_eq]
    have hcop_rs1 : Nat.Coprime r s1 := hcop_rs.coprime_dvd_right (dvd_mul_left s1 3)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := e672_sq_of_coprime_mul hcop_rs1 hrs1
    subst hu hv
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hrs1; omega)
    have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hrs1; omega)
    have h3_ndvd_u : ¬ 3 ∣ u := fun h3u =>
      e672_not_dvd_of_coprime Nat.prime_three hcop_rs (dvd_pow h3u two_ne_zero) (dvd_mul_right 3 _)
    have hk_uv : k = u * v :=
      e672_eq_of_sq_eq_sq (by rw [mul_pow]; exact hrs1.symm)
    exact e672_star_subcase_b hnm hu0 hv0 (e672_coprime_of_sq_both hcop_rs1) h3_ndvd_u hw_odd
      hw_rs (by omega) (by linarith only [hy_mn, hy_2k, hk_uv]) (by linarith only [hw_mn, hw_rs])

/- ### Part B: `e672_FourSqAP C → ∃ w' < C, e672_Star w'` -/

private lemma e672_star_of_pair {x1 y1 x2 y2 : ℕ}
    (hx1 : 0 < x1) (h1 : x1 < y1) (hx2 : 0 < x2) (h2 : x2 < y2)
    (hcop1 : Nat.Coprime x1 y1) (hcop2 : Nat.Coprime x2 y2)
    (hcop12 : Nat.Coprime (x2 * y2) (x1 * y1))
    (heq1 : y1 ^ 2 - x1 ^ 2 = x2 * y2)
    (heq2 : y2 ^ 2 - x2 ^ 2 = 2 * x1 * y1) :
    e672_Star (y1 ^ 2 + x1 ^ 2) := by
  have hy1 : 0 < y1 := by omega
  have hy2 : 0 < y2 := by omega
  have hy1_sq : x1 ^ 2 + x2 * y2 = y1 ^ 2 := by
    have : x1 ^ 2 ≤ y1 ^ 2 := by nlinarith only [h1]
    omega
  have hy2_sq : x2 ^ 2 + 2 * x1 * y1 = y2 ^ 2 := by
    have : x2 ^ 2 ≤ y2 ^ 2 := by nlinarith only [h2]
    omega
  have hx2y2_odd : Odd x2 ∧ Odd y2 := by
    rcases Nat.even_or_odd x2 with hx2e | hx2o
    · rcases Nat.even_or_odd y2 with hy2e | hy2o
      · exfalso
        exact e672_not_dvd_of_coprime Nat.prime_two hcop2
          (even_iff_two_dvd.mp hx2e) (even_iff_two_dvd.mp hy2e)
      · exfalso
        obtain ⟨k2, rfl⟩ := hx2e
        obtain ⟨l2, rfl⟩ := hy2o
        have hA : (k2 + k2) ^ 2 + 2 * x1 * y1 = 2 * (2 * k2 ^ 2 + x1 * y1) := by ring
        have hB : (2 * l2 + 1) ^ 2 = 2 * (2 * l2 ^ 2 + 2 * l2) + 1 := by ring
        omega
    · rcases Nat.even_or_odd y2 with hy2e | hy2o
      · exfalso
        obtain ⟨k2, rfl⟩ := hx2o
        obtain ⟨l2, rfl⟩ := hy2e
        have hA : (2 * k2 + 1) ^ 2 + 2 * x1 * y1 = 2 * (2 * k2 ^ 2 + 2 * k2 + x1 * y1) + 1 := by ring
        have hB : (l2 + l2) ^ 2 = 2 * (2 * l2 ^ 2) := by ring
        omega
      · exact ⟨hx2o, hy2o⟩
  have hx'_odd : Odd (x2 * y2) := hx2y2_odd.1.mul hx2y2_odd.2
  have hy'_even : Even (x1 * y1) := by
    rcases Nat.even_or_odd x1 with hx1e | hx1o
    · exact hx1e.mul_right y1
    · rcases Nat.even_or_odd y1 with hy1e | hy1o
      · exact hy1e.mul_left x1
      · exfalso
        obtain ⟨k1, rfl⟩ := hx1o
        obtain ⟨l1, rfl⟩ := hy1o
        obtain ⟨m, hm⟩ := hx'_odd
        have hA : (2 * k1 + 1) ^ 2 + (2 * m + 1) = 2 * (2 * k1 ^ 2 + 2 * k1 + m + 1) := by ring
        have hB : (2 * l1 + 1) ^ 2 = 2 * (2 * l1 ^ 2 + 2 * l1) + 1 := by ring
        omega
  have hsum2_even : 2 ∣ x2 ^ 2 + y2 ^ 2 := by
    obtain ⟨k2, rfl⟩ := hx2y2_odd.1
    obtain ⟨l2, rfl⟩ := hx2y2_odd.2
    exact ⟨2 * k2 ^ 2 + 2 * k2 + 2 * l2 ^ 2 + 2 * l2 + 1, by ring⟩
  obtain ⟨z', hz'⟩ := hsum2_even
  refine ⟨x2 * y2, x1 * y1, z', by positivity, by positivity, by nlinarith only [hx2, hz'],
    by positivity, hcop12, hx'_odd, hy'_even, ?_, ?_⟩
  · have h4 : 4 * ((x2 * y2) ^ 2 + (x1 * y1) ^ 2) = 4 * z' ^ 2 := by
      have hzc : 2 * (z' : ℤ) = (x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2 := by exact_mod_cast hz'.symm
      have hdiff : (y2 : ℤ) ^ 2 - (x2 : ℤ) ^ 2 = 2 * (x1 : ℤ) * y1 := by
        have : (x2 : ℤ) ^ 2 + 2 * (x1 : ℤ) * y1 = (y2 : ℤ) ^ 2 := by exact_mod_cast hy2_sq
        linarith only [this]
      have hcast : 4 * (((x2 : ℤ) * y2) ^ 2 + ((x1 : ℤ) * y1) ^ 2) = 4 * (z' : ℤ) ^ 2 := by
        calc 4 * (((x2 : ℤ) * y2) ^ 2 + ((x1 : ℤ) * y1) ^ 2)
            = 4 * (x2 : ℤ) ^ 2 * y2 ^ 2 + (2 * (x1 : ℤ) * y1) ^ 2 := by ring
          _ = 4 * (x2 : ℤ) ^ 2 * y2 ^ 2 + ((y2 : ℤ) ^ 2 - (x2 : ℤ) ^ 2) ^ 2 := by rw [← hdiff]
          _ = ((x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2) ^ 2 := by ring
          _ = (2 * (z' : ℤ)) ^ 2 := by rw [← hzc]
          _ = 4 * (z' : ℤ) ^ 2 := by ring
      exact_mod_cast hcast
    omega
  · have hdiff : (y1 : ℤ) ^ 2 - (x1 : ℤ) ^ 2 = (x2 : ℤ) * y2 := by
      have : (x1 : ℤ) ^ 2 + (x2 : ℤ) * y2 = (y1 : ℤ) ^ 2 := by exact_mod_cast hy1_sq
      linarith only [this]
    have hcast : ((x2 : ℤ) * y2) ^ 2 + 4 * ((x1 : ℤ) * y1) ^ 2 = ((y1 : ℤ) ^ 2 + (x1 : ℤ) ^ 2) ^ 2 := by
      rw [← hdiff]; ring
    exact_mod_cast hcast

private lemma e672_coprime_mul_diff_sq {a b : ℕ} (hab : a < b) (hcop : Nat.Coprime a b) :
    Nat.Coprime (a * b) (b ^ 2 - a ^ 2) := by
  apply e672_coprime_of_prime
  intro p hp hpab hpdiff
  have hsub : a ^ 2 + (b ^ 2 - a ^ 2) = b ^ 2 := by
    have : a ^ 2 ≤ b ^ 2 := by nlinarith only [hab]
    omega
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · have hpb2 : p ∣ b ^ 2 := hsub ▸ dvd_add (dvd_pow hpa two_ne_zero) hpdiff
    exact e672_not_dvd_of_coprime hp hcop hpa (hp.dvd_of_dvd_pow hpb2)
  · have hpa2 : p ∣ a ^ 2 :=
      e672_dvd_of_dvd_add_right (hsub.symm ▸ dvd_pow hpb two_ne_zero) hpdiff
    exact e672_not_dvd_of_coprime hp hcop (hp.dvd_of_dvd_pow hpa2) hpb

private lemma e672_fourSqAP_to_star {C : ℕ} (h : e672_FourSqAP C) :
    ∃ w' < C, e672_Star w' := by
  obtain ⟨a, b, e, c, D, ha0, hD0, hcop_ab, ha_odd, hb_odd, he_odd, hc_odd,
    hab, hbe, hec, hC⟩ := h
  have ha_lt_b : a < b := by nlinarith only [hD0, hab]
  have hb_lt_e : b < e := by nlinarith only [hD0, hbe]
  have he_lt_c : e < c := by nlinarith only [hD0, hec]
  have hcop_aD : Nat.Coprime a D := by
    apply e672_coprime_of_prime
    intro p hp hpa hpD
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (hab ▸ dvd_add (dvd_pow hpa two_ne_zero) hpD)
    exact e672_not_dvd_of_coprime hp hcop_ab hpa hpb
  have hcop_bD : Nat.Coprime b D := by
    apply e672_coprime_of_prime
    intro p hp hpb hpD
    have hpa : p ∣ a :=
      hp.dvd_of_dvd_pow (e672_dvd_of_dvd_add_right (hab.symm ▸ dvd_pow hpb two_ne_zero) hpD)
    exact e672_not_dvd_of_coprime hp hcop_ab hpa hpb
  have hcop_ae : Nat.Coprime a e := by
    apply e672_coprime_of_prime
    intro p hp hpa hpe
    have hadd : a ^ 2 + 2 * D = e ^ 2 := by linarith only [hab, hbe]
    have hp2D : p ∣ 2 * D :=
      e672_dvd_of_dvd_add_left (hadd.symm ▸ dvd_pow hpe two_ne_zero) (dvd_pow hpa two_ne_zero)
    have hpD : p ∣ D := e672_prime_dvd_of_dvd_two_mul hp (e672_ne_two_of_dvd_odd ha_odd hpa) hp2D
    exact e672_not_dvd_of_coprime hp hcop_aD hpa hpD
  have hcop_bc : Nat.Coprime b c := by
    apply e672_coprime_of_prime
    intro p hp hpb hpc
    have hadd : b ^ 2 + 2 * D = c ^ 2 := by linarith only [hbe, hec]
    have hp2D : p ∣ 2 * D :=
      e672_dvd_of_dvd_add_left (hadd.symm ▸ dvd_pow hpc two_ne_zero) (dvd_pow hpb two_ne_zero)
    have hpD : p ∣ D := e672_prime_dvd_of_dvd_two_mul hp (e672_ne_two_of_dvd_odd hb_odd hpb) hp2D
    exact e672_not_dvd_of_coprime hp hcop_bD hpb hpD
  -- Define `r = (e + a) / 2`, `s = (e - a) / 2`, `v = (c + b) / 2`, `u = (c - b) / 2`
  have hea_add : 2 ∣ e + a := by
    obtain ⟨ke, rfl⟩ := he_odd; obtain ⟨ka, rfl⟩ := ha_odd; exact ⟨ke + ka + 1, by omega⟩
  have hea_sub : 2 ∣ e - a := by
    obtain ⟨ke, rfl⟩ := he_odd; obtain ⟨ka, rfl⟩ := ha_odd; exact ⟨ke - ka, by omega⟩
  have hcb_add : 2 ∣ c + b := by
    obtain ⟨kc, rfl⟩ := hc_odd; obtain ⟨kb, rfl⟩ := hb_odd; exact ⟨kc + kb + 1, by omega⟩
  have hcb_sub : 2 ∣ c - b := by
    obtain ⟨kc, rfl⟩ := hc_odd; obtain ⟨kb, rfl⟩ := hb_odd; exact ⟨kc - kb, by omega⟩
  obtain ⟨r, hr⟩ := hea_add
  obtain ⟨s, hs⟩ := hea_sub
  obtain ⟨v, hv⟩ := hcb_add
  obtain ⟨u, hu⟩ := hcb_sub
  have hs0 : 0 < s := by omega
  have hr_gt_s : s < r := by omega
  have hu0 : 0 < u := by omega
  have hv_gt_u : u < v := by omega
  have he_rs : e = r + s := by omega
  have ha_rs : a + s = r := by omega
  have hc_uv : c = v + u := by omega
  have hb_uv : b + u = v := by omega
  have huv_eq_rs : u * v = r * s := by
    have h1 : 4 * (r * s) = 2 * D := by
      have hae : a ^ 2 + 2 * D = e ^ 2 := by linarith only [hab, hbe]
      nlinarith only [he_rs, ha_rs, hae]
    have h2 : 4 * (u * v) = 2 * D := by
      have hbc : b ^ 2 + 2 * D = c ^ 2 := by linarith only [hbe, hec]
      nlinarith only [hc_uv, hb_uv, hbc]
    omega
  have huv_sq_e : u ^ 2 + v ^ 2 = e ^ 2 := by
    have hbc_e : b ^ 2 + c ^ 2 = 2 * e ^ 2 := by linarith only [hbe, hec]
    nlinarith only [hc_uv, hb_uv, hbc_e]
  have hcop_rs : Nat.Coprime r s := by
    apply e672_coprime_of_prime
    intro p hp hpr hps
    have hpe : p ∣ e := he_rs.symm ▸ dvd_add hpr hps
    have hpa : p ∣ a := e672_dvd_of_dvd_add_right (ha_rs.symm ▸ hpr) hps
    exact e672_not_dvd_of_coprime hp hcop_ae hpa hpe
  have hcop_uv : Nat.Coprime u v := by
    apply e672_coprime_of_prime
    intro p hp hpu hpv
    have hpc : p ∣ c := hc_uv.symm ▸ dvd_add hpv hpu
    have hpb : p ∣ b := e672_dvd_of_dvd_add_right (hb_uv.symm ▸ hpv) hpu
    exact e672_not_dvd_of_coprime hp hcop_bc hpb hpc
  -- Factor `u * v = r * s` as `u = α * γ, r = β * γ, v = β * δ, s = α * δ`
  set γ : ℕ := Nat.gcd u r
  have hγ0 : 0 < γ := Nat.gcd_pos_of_pos_left r hu0
  set α : ℕ := u / γ
  set β : ℕ := r / γ
  have hu_eq : u = α * γ := (Nat.div_mul_cancel (Nat.gcd_dvd_left u r)).symm
  have hr_eq : r = β * γ := (Nat.div_mul_cancel (Nat.gcd_dvd_right u r)).symm
  have hcop_αβ : Nat.Coprime α β := Nat.coprime_div_gcd_div_gcd hγ0
  have hα0 : 0 < α := by nlinarith only [hu0, hu_eq]
  have hβ0 : 0 < β := by nlinarith only [hs0, hr_gt_s, hr_eq]
  have hαv_βs : α * v = β * s := by
    have : (α * v) * γ = (β * s) * γ := by
      calc (α * v) * γ = (α * γ) * v := by ring
        _ = u * v := by rw [← hu_eq]
        _ = r * s := huv_eq_rs
        _ = (β * γ) * s := by rw [hr_eq]
        _ = (β * s) * γ := by ring
    exact Nat.eq_of_mul_eq_mul_right hγ0 this
  have hβ_dvd_v : β ∣ v := hcop_αβ.symm.dvd_of_dvd_mul_left ⟨s, hαv_βs⟩
  obtain ⟨δ, hv_eq⟩ := hβ_dvd_v
  have hδ0 : 0 < δ := by nlinarith only [hu0, hv_gt_u, hv_eq]
  have hs_eq : s = α * δ := by
    have : β * s = β * (α * δ) := by
      calc β * s = α * v := hαv_βs.symm
        _ = α * (β * δ) := by rw [hv_eq]
        _ = β * (α * δ) := by ring
    exact Nat.eq_of_mul_eq_mul_left hβ0 this
  have hcop_γδ : Nat.Coprime γ δ :=
    (hcop_uv.coprime_dvd_left ⟨α, by linarith only [hu_eq]⟩).coprime_dvd_right
      ⟨β, by linarith only [hv_eq]⟩
  have hcop_αδ : Nat.Coprime α δ :=
    (hcop_uv.coprime_dvd_left ⟨γ, hu_eq⟩).coprime_dvd_right ⟨β, by linarith only [hv_eq]⟩
  have hcop_βγ : Nat.Coprime β γ :=
    (hcop_uv.symm.coprime_dvd_left ⟨δ, hv_eq⟩).coprime_dvd_right ⟨α, by linarith only [hu_eq]⟩
  have hcop_αγ : Nat.Coprime α γ :=
    (hcop_rs.symm.coprime_dvd_left ⟨δ, hs_eq⟩).coprime_dvd_right ⟨β, by linarith only [hr_eq]⟩
  have hcop_βδ : Nat.Coprime β δ :=
    (hcop_rs.coprime_dvd_left ⟨γ, hr_eq⟩).coprime_dvd_right ⟨α, by linarith only [hs_eq]⟩
  have hcop_prod : Nat.Coprime (α * β) (γ * δ) :=
    (hcop_αγ.mul_right hcop_αδ).mul_left (hcop_βγ.mul_right hcop_βδ)
  have hα_lt_β : α < β := by
    have h1 : α * δ < β * γ := by linarith only [hr_gt_s, hr_eq, hs_eq]
    have h2 : α * γ < β * δ := by linarith only [hv_gt_u, hu_eq, hv_eq]
    have h3 : (α * δ) * (α * γ) < (β * γ) * (β * δ) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h3' : α ^ 2 * (γ * δ) < β ^ 2 * (γ * δ) := by convert h3 using 1 <;> ring
    have h4 : α ^ 2 < β ^ 2 := lt_of_mul_lt_mul_right h3' (Nat.zero_le _)
    nlinarith only [h4]
  have hkey_z : ((β : ℤ) ^ 2 - (α : ℤ) ^ 2) * ((δ : ℤ) ^ 2 - (γ : ℤ) ^ 2) =
      2 * (α : ℤ) * β * γ * δ := by
    have h1 : ((α : ℤ) * γ) ^ 2 + ((β : ℤ) * δ) ^ 2 = ((β : ℤ) * γ + (α : ℤ) * δ) ^ 2 := by
      have : (α * γ) ^ 2 + (β * δ) ^ 2 = (β * γ + α * δ) ^ 2 := by
        rw [← hu_eq, ← hv_eq, ← hr_eq, ← hs_eq, ← he_rs, huv_sq_e]
      exact_mod_cast this
    linarith only [h1]
  have hγ_lt_δ : γ < δ := by
    have hpos1 : (0 : ℤ) < (β : ℤ) ^ 2 - (α : ℤ) ^ 2 := by nlinarith only [hα0, hα_lt_β]
    have hpos2 : (0 : ℤ) < 2 * (α : ℤ) * β * γ * δ := by positivity
    have hpos3 : (0 : ℤ) < (δ : ℤ) ^ 2 - (γ : ℤ) ^ 2 := by nlinarith only [hkey_z, hpos1, hpos2]
    nlinarith only [hpos3]
  have hkey : (β ^ 2 - α ^ 2) * (δ ^ 2 - γ ^ 2) = 2 * α * β * γ * δ := by
    have h1 : α ^ 2 ≤ β ^ 2 := by nlinarith only [hα_lt_β]
    have h2 : γ ^ 2 ≤ δ ^ 2 := by nlinarith only [hγ_lt_δ]
    zify [h1, h2]
    linarith only [hkey_z]
  have hcop_ab_diff : Nat.Coprime (α * β) (β ^ 2 - α ^ 2) :=
    e672_coprime_mul_diff_sq hα_lt_β hcop_αβ
  have hcop_gd_diff : Nat.Coprime (γ * δ) (δ ^ 2 - γ ^ 2) :=
    e672_coprime_mul_diff_sq hγ_lt_δ hcop_γδ
  have hdvd1 : α * β ∣ δ ^ 2 - γ ^ 2 :=
    hcop_ab_diff.dvd_of_dvd_mul_left ⟨2 * γ * δ, by linarith only [hkey]⟩
  have hdvd2 : γ * δ ∣ β ^ 2 - α ^ 2 :=
    hcop_gd_diff.dvd_of_dvd_mul_right ⟨2 * α * β, by linarith only [hkey]⟩
  obtain ⟨k1, hk1⟩ := hdvd1
  obtain ⟨k2, hk2⟩ := hdvd2
  have hk12 : k1 * k2 = 2 := by
    have hprod : (k1 * k2) * (α * β * γ * δ) = 2 * (α * β * γ * δ) := by
      calc (k1 * k2) * (α * β * γ * δ)
          = (γ * δ * k2) * (α * β * k1) := by ring
        _ = (β ^ 2 - α ^ 2) * (δ ^ 2 - γ ^ 2) := by rw [← hk1, ← hk2]
        _ = 2 * (α * β * γ * δ) := by linarith only [hkey]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hprod
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) := by
    have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hk12)
    have hk2_pos : 0 < k2 := Nat.pos_of_ne_zero (by rintro rfl; simp at hk12)
    have hk1_le : k1 ≤ 2 := by nlinarith only [hk12, hk2_pos]
    have hk2_le : k2 ≤ 2 := by nlinarith only [hk12, hk1_pos]
    interval_cases k1 <;> interval_cases k2 <;> omega
  have hc_formula : c = α * γ + β * δ := by linarith only [hc_uv, hu_eq, hv_eq]
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨β ^ 2 + α ^ 2, ?_, ?_⟩
    · have hc_ge : α + β ≤ c := by nlinarith only [hc_formula, hγ0, hδ0]
      nlinarith only [hα0, hβ0, hc_ge, hC]
    · exact e672_star_of_pair hα0 hα_lt_β hγ0 hγ_lt_δ hcop_αβ hcop_γδ hcop_prod.symm
        (by linarith only [hk2]) (by linarith only [hk1])
  · refine ⟨δ ^ 2 + γ ^ 2, ?_, ?_⟩
    · have hc_ge : γ + δ ≤ c := by nlinarith only [hc_formula, hα0, hβ0]
      nlinarith only [hγ0, hδ0, hc_ge, hC]
    · exact e672_star_of_pair hγ0 hγ_lt_δ hα0 hα_lt_β hcop_γδ hcop_αβ hcop_prod
        (by linarith only [hk1]) (by linarith only [hk2])

/- ### Strong induction closes the ping-pong descent -/

private lemma e672_no_star (w : ℕ) : ¬ e672_Star w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hstar
    obtain ⟨C, hCw, hfour⟩ := e672_star_to_fourSqAP hstar
    obtain ⟨w', hw'C, hstar'⟩ := e672_fourSqAP_to_star hfour
    exact ih w' (lt_trans hw'C hCw) hstar'

private lemma e672_no_fourSqAP (C : ℕ) : ¬ e672_FourSqAP C := by
  intro hfour
  obtain ⟨w', _, hstar'⟩ := e672_fourSqAP_to_star hfour
  exact e672_no_star w' hstar'

/- ### Part C: No solution to `s * r * (r + s) * (r + 4 * s) = z ^ 2` with `0 < r < 2 * s` -/

private lemma e672_no_elliptic_odd {r c w0 : ℕ}
    (hr0 : 0 < r) (hc0 : 0 < c) (hcop_rc : Nat.Coprime r c) (hr_odd : Odd r)
    (hw0 : r * (r + c ^ 2) * (r + 4 * c ^ 2) = w0 ^ 2) : False := by
  have hcop_r : Nat.Coprime r ((r + c ^ 2) * (r + 4 * c ^ 2)) := by
    apply e672_coprime_of_prime
    intro p hp hpr hpm
    have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd hr_odd hpr
    have hpc2 : p ∣ c ^ 2 := by
      rcases hp.dvd_mul.mp hpm with h1 | h2
      · exact e672_dvd_of_dvd_add_left h1 hpr
      · exact e672_prime_dvd_of_dvd_four_mul hp hp_ne2 (e672_dvd_of_dvd_add_left h2 hpr)
    exact e672_not_dvd_of_coprime hp hcop_rc hpr (hp.dvd_of_dvd_pow hpc2)
  have hw0' : r * ((r + c ^ 2) * (r + 4 * c ^ 2)) = w0 ^ 2 := by linarith only [hw0]
  obtain ⟨⟨a, ha⟩, ⟨w2, hw2⟩⟩ := e672_sq_of_coprime_mul hcop_r hw0'
  subst ha
  have ha0 : 0 < a := by nlinarith only [hr0]
  have ha_odd : Odd a := e672_odd_of_sq_odd hr_odd
  have hcop_ac : Nat.Coprime a c := e672_coprime_of_sq_left hcop_rc
  have hcop_fac : Nat.Coprime (a ^ 2 + c ^ 2) (a ^ 2 + 4 * c ^ 2) := by
    apply e672_coprime_of_prime
    intro p hp h1 h2
    have hadd : (a ^ 2 + c ^ 2) + 3 * c ^ 2 = a ^ 2 + 4 * c ^ 2 := by ring
    have hp_3c2 : p ∣ 3 * c ^ 2 := e672_dvd_of_dvd_add_left (hadd.symm ▸ h2) h1
    by_cases hp3 : p = 3
    · subst hp3; exact e672_not_three_dvd_sq_add_sq hcop_ac h1
    · have hpc : p ∣ c := hp.dvd_of_dvd_pow (e672_prime_dvd_of_dvd_three_mul hp hp3 hp_3c2)
      have hpa : p ∣ a :=
        hp.dvd_of_dvd_pow (e672_dvd_of_dvd_add_right h1 (dvd_pow hpc two_ne_zero))
      exact e672_not_dvd_of_coprime hp hcop_ac hpa hpc
  obtain ⟨⟨b, hb⟩, ⟨e, he⟩⟩ := e672_sq_of_coprime_mul hcop_fac hw2
  have hc_even : Even c := e672_even_of_odd_sq_add_sq ha_odd hb
  exact e672_no_star e ⟨a, c, b, ha0, hc0, by nlinarith only [ha0, hb], by nlinarith only [ha0, he],
    hcop_ac, ha_odd, hc_even, hb, he⟩

private lemma e672_no_elliptic_mod4_zero {r1 c w0 : ℕ}
    (hr1_0 : 0 < r1) (hc0 : 0 < c) (hcop_r1c : Nat.Coprime r1 c) (hc_odd : Odd c)
    (hw0 : (4 * r1) * (4 * r1 + c ^ 2) * (4 * r1 + 4 * c ^ 2) = w0 ^ 2) : False := by
  have h4_dvd_w0 : 4 ∣ w0 := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    exact ⟨r1 * (4 * r1 + c ^ 2) * (r1 + c ^ 2), by rw [← hw0]; ring⟩
  obtain ⟨w1, hw1⟩ := h4_dvd_w0
  have hw1_eq : r1 * ((4 * r1 + c ^ 2) * (r1 + c ^ 2)) = w1 ^ 2 := by
    have : 16 * (r1 * ((4 * r1 + c ^ 2) * (r1 + c ^ 2))) = 16 * w1 ^ 2 := by
      calc 16 * (r1 * ((4 * r1 + c ^ 2) * (r1 + c ^ 2)))
          = (4 * r1) * (4 * r1 + c ^ 2) * (4 * r1 + 4 * c ^ 2) := by ring
        _ = w0 ^ 2 := hw0
        _ = 16 * w1 ^ 2 := by rw [hw1]; ring
    omega
  have hcop_r1 : Nat.Coprime r1 ((4 * r1 + c ^ 2) * (r1 + c ^ 2)) := by
    apply e672_coprime_of_prime
    intro p hp hpr1 hpm
    have hpc2 : p ∣ c ^ 2 := by
      rcases hp.dvd_mul.mp hpm with h1 | h2
      · exact e672_dvd_of_dvd_add_left h1 (dvd_mul_of_dvd_right hpr1 4)
      · exact e672_dvd_of_dvd_add_left h2 hpr1
    exact e672_not_dvd_of_coprime hp hcop_r1c hpr1 (hp.dvd_of_dvd_pow hpc2)
  obtain ⟨⟨a, ha⟩, ⟨w2, hw2⟩⟩ := e672_sq_of_coprime_mul hcop_r1 hw1_eq
  subst ha
  have ha0 : 0 < a := by nlinarith only [hr1_0]
  have hcop_ca : Nat.Coprime c a := (e672_coprime_of_sq_left hcop_r1c).symm
  have hcop_fac : Nat.Coprime (4 * a ^ 2 + c ^ 2) (a ^ 2 + c ^ 2) := by
    apply e672_coprime_of_prime
    intro p hp h1 h2
    have hadd : (a ^ 2 + c ^ 2) + 3 * a ^ 2 = 4 * a ^ 2 + c ^ 2 := by ring
    have hp_3a2 : p ∣ 3 * a ^ 2 := e672_dvd_of_dvd_add_left (hadd.symm ▸ h1) h2
    by_cases hp3 : p = 3
    · subst hp3; exact e672_not_three_dvd_sq_add_sq hcop_ca.symm h2
    · have hpa : p ∣ a := hp.dvd_of_dvd_pow (e672_prime_dvd_of_dvd_three_mul hp hp3 hp_3a2)
      have hpc : p ∣ c :=
        hp.dvd_of_dvd_pow (e672_dvd_of_dvd_add_left h2 (dvd_pow hpa two_ne_zero))
      exact e672_not_dvd_of_coprime hp hcop_ca hpc hpa
  obtain ⟨⟨b, hb⟩, ⟨e, he⟩⟩ := e672_sq_of_coprime_mul hcop_fac hw2
  have ha_even : Even a :=
    e672_even_of_odd_sq_add_sq hc_odd (show c ^ 2 + a ^ 2 = e ^ 2 by linarith only [he])
  exact e672_no_star b ⟨c, a, e, hc0, ha0, by nlinarith only [hc0, he], by nlinarith only [hc0, hb],
    hcop_ca, hc_odd, ha_even, by linarith only [he], by linarith only [hb]⟩

private lemma e672_no_elliptic_mod4_two {r1 c w0 : ℕ}
    (hr1_0 : 0 < r1) (hr1_lt : r1 < c ^ 2) (hcop_r1c : Nat.Coprime r1 c)
    (hr1_odd : Odd r1) (hc_odd : Odd c)
    (hw0 : (2 * r1) * (2 * r1 + c ^ 2) * (2 * r1 + 4 * c ^ 2) = w0 ^ 2) : False := by
  have h2_dvd_w0 : 2 ∣ w0 := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    exact ⟨r1 * (2 * r1 + c ^ 2) * (r1 + 2 * c ^ 2), by rw [← hw0]; ring⟩
  obtain ⟨w1, hw1⟩ := h2_dvd_w0
  have hw1_eq : r1 * ((2 * r1 + c ^ 2) * (r1 + 2 * c ^ 2)) = w1 ^ 2 := by
    have : 4 * (r1 * ((2 * r1 + c ^ 2) * (r1 + 2 * c ^ 2))) = 4 * w1 ^ 2 := by
      calc 4 * (r1 * ((2 * r1 + c ^ 2) * (r1 + 2 * c ^ 2)))
          = (2 * r1) * (2 * r1 + c ^ 2) * (2 * r1 + 4 * c ^ 2) := by ring
        _ = w0 ^ 2 := hw0
        _ = 4 * w1 ^ 2 := by rw [hw1]; ring
    omega
  have hcop_r1 : Nat.Coprime r1 ((2 * r1 + c ^ 2) * (r1 + 2 * c ^ 2)) := by
    apply e672_coprime_of_prime
    intro p hp hpr1 hpm
    have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd hr1_odd hpr1
    have hpc2 : p ∣ c ^ 2 := by
      rcases hp.dvd_mul.mp hpm with h1 | h2
      · exact e672_dvd_of_dvd_add_left h1 (dvd_mul_of_dvd_right hpr1 2)
      · exact e672_prime_dvd_of_dvd_two_mul hp hp_ne2 (e672_dvd_of_dvd_add_left h2 hpr1)
    exact e672_not_dvd_of_coprime hp hcop_r1c hpr1 (hp.dvd_of_dvd_pow hpc2)
  obtain ⟨⟨a, ha⟩, ⟨w2, hw2⟩⟩ := e672_sq_of_coprime_mul hcop_r1 hw1_eq
  subst ha
  have ha0 : 0 < a := by nlinarith only [hr1_0]
  have ha_odd : Odd a := e672_odd_of_sq_odd hr1_odd
  have hcop_ac : Nat.Coprime a c := e672_coprime_of_sq_left hcop_r1c
  by_cases h3 : 3 ∣ 2 * a ^ 2 + c ^ 2
  · have h3' : 3 ∣ a ^ 2 + 2 * c ^ 2 := by
      have hadd : (2 * a ^ 2 + c ^ 2) + (a ^ 2 + 2 * c ^ 2) = 3 * (a ^ 2 + c ^ 2) := by ring
      exact e672_dvd_of_dvd_add_left (hadd.symm ▸ dvd_mul_right 3 _) h3
    obtain ⟨B1, hB1⟩ := h3
    obtain ⟨E1, hE1⟩ := h3'
    have h3_dvd_w2 : 3 ∣ w2 := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero]
      exact ⟨B1 * E1, by rw [← hw2, hB1, hE1]; ring⟩
    obtain ⟨w3, hw3⟩ := h3_dvd_w2
    have hBE_eq : B1 * E1 = w3 ^ 2 := by
      have : 9 * (B1 * E1) = 9 * w3 ^ 2 := by
        calc 9 * (B1 * E1) = (3 * B1) * (3 * E1) := by ring
          _ = (2 * a ^ 2 + c ^ 2) * (a ^ 2 + 2 * c ^ 2) := by rw [← hB1, ← hE1]
          _ = w2 ^ 2 := hw2
          _ = 9 * w3 ^ 2 := by rw [hw3]; ring
      omega
    have hrel1 : B1 + c ^ 2 = 2 * E1 := by omega
    have hrel2 : E1 + a ^ 2 = 2 * B1 := by omega
    have hcop_BE : Nat.Coprime B1 E1 := by
      apply e672_coprime_of_prime
      intro p hp hpB hpE
      have hpc2 : p ∣ c ^ 2 :=
        e672_dvd_of_dvd_add_left (hrel1.symm ▸ dvd_mul_of_dvd_right hpE 2) hpB
      have hpa2 : p ∣ a ^ 2 :=
        e672_dvd_of_dvd_add_left (hrel2.symm ▸ dvd_mul_of_dvd_right hpB 2) hpE
      exact e672_not_dvd_of_coprime hp hcop_ac (hp.dvd_of_dvd_pow hpa2) (hp.dvd_of_dvd_pow hpc2)
    obtain ⟨⟨b, hb⟩, ⟨e, he⟩⟩ := e672_sq_of_coprime_mul hcop_BE hBE_eq
    subst hb he
    have ha2_lt_b2 : a ^ 2 < b ^ 2 := by omega
    set D := b ^ 2 - a ^ 2
    have hD0 : 0 < D := by omega
    have hb_odd : Odd b := by
      apply e672_odd_of_sq_odd
      rw [e672_odd_iff_mod_two]
      obtain ⟨kc, rfl⟩ := hc_odd
      have : (2 * kc + 1) ^ 2 = 4 * kc ^ 2 + 4 * kc + 1 := by ring
      omega
    have he_odd : Odd e := by
      apply e672_odd_of_sq_odd
      rw [e672_odd_iff_mod_two]
      obtain ⟨ka, rfl⟩ := ha_odd
      have : (2 * ka + 1) ^ 2 = 4 * ka ^ 2 + 4 * ka + 1 := by ring
      omega
    have hcop_ab : Nat.Coprime a b := by
      apply e672_coprime_of_prime
      intro p hp hpa hpb
      have hpc2 : p ∣ c ^ 2 :=
        e672_dvd_of_dvd_add_left (hB1.symm ▸ dvd_mul_of_dvd_right (dvd_pow hpb two_ne_zero) 3)
          (dvd_mul_of_dvd_right (dvd_pow hpa two_ne_zero) 2)
      exact e672_not_dvd_of_coprime hp hcop_ac hpa (hp.dvd_of_dvd_pow hpc2)
    exact e672_no_fourSqAP (c ^ 2) ⟨a, b, e, c, D, ha0, hD0, hcop_ab,
      ha_odd, hb_odd, he_odd, hc_odd, by omega, by omega, by omega, rfl⟩
  · have hcop_fac : Nat.Coprime (2 * a ^ 2 + c ^ 2) (a ^ 2 + 2 * c ^ 2) := by
      apply e672_coprime_of_prime
      intro p hp h1 h2
      have hp_ne3 : p ≠ 3 := fun h3eq => h3 (h3eq ▸ h1)
      have hadd : (2 * a ^ 2 + c ^ 2) + 3 * c ^ 2 = 2 * (a ^ 2 + 2 * c ^ 2) := by ring
      have hp_3c2 : p ∣ 3 * c ^ 2 :=
        e672_dvd_of_dvd_add_left (hadd.symm ▸ dvd_mul_of_dvd_right h2 2) h1
      have hpc : p ∣ c := hp.dvd_of_dvd_pow (e672_prime_dvd_of_dvd_three_mul hp hp_ne3 hp_3c2)
      have hp_ne2 : p ≠ 2 := e672_ne_two_of_dvd_odd hc_odd hpc
      have hp_2a2 : p ∣ 2 * a ^ 2 := e672_dvd_of_dvd_add_right h1 (dvd_pow hpc two_ne_zero)
      have hpa : p ∣ a := hp.dvd_of_dvd_pow (e672_prime_dvd_of_dvd_two_mul hp hp_ne2 hp_2a2)
      exact e672_not_dvd_of_coprime hp hcop_ac hpa hpc
    obtain ⟨⟨b, hb⟩, _⟩ := e672_sq_of_coprime_mul hcop_fac hw2
    have ha4 := e672_odd_sq_mod_four ha_odd
    have hc4 := e672_odd_sq_mod_four hc_odd
    have hb4 := e672_sq_mod_four b
    omega

private lemma e672_no_elliptic {r s z : ℕ}
    (hr0 : 0 < r) (hr_lt : r < 2 * s) (hcop : Nat.Coprime r s)
    (heq : s * r * (r + s) * (r + 4 * s) = z ^ 2) : False := by
  have hs0 : 0 < s := by omega
  have hcop_s : Nat.Coprime s (r * (r + s) * (r + 4 * s)) := by
    apply e672_coprime_of_prime
    intro p hp hps hpm
    have hpr : p ∣ r := by
      rcases hp.dvd_mul.mp hpm with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact h1
        · exact e672_dvd_of_dvd_add_right h2 hps
      · exact e672_dvd_of_dvd_add_right h3 (dvd_mul_of_dvd_right hps 4)
    exact e672_not_dvd_of_coprime hp hcop hpr hps
  have heq' : s * (r * (r + s) * (r + 4 * s)) = z ^ 2 := by linarith only [heq]
  obtain ⟨⟨c, hc⟩, ⟨w0, hw0⟩⟩ := e672_sq_of_coprime_mul hcop_s heq'
  subst hc
  have hc0 : 0 < c := by nlinarith only [hs0]
  have hcop_rc : Nat.Coprime r c := e672_coprime_of_sq_right hcop
  rcases Nat.even_or_odd r with hr_even | hr_odd
  · have hc_odd : Odd c := by
      rw [e672_odd_iff_mod_two]
      by_contra hce
      exact e672_not_dvd_of_coprime Nat.prime_two hcop_rc
        (even_iff_two_dvd.mp hr_even) (by omega)
    have hr_mod2 : r % 2 = 0 := by obtain ⟨kr, rfl⟩ := hr_even; omega
    rcases (by omega : r % 4 = 0 ∨ r % 4 = 2) with hr4 | hr4
    · obtain ⟨r1, rfl⟩ : 4 ∣ r := Nat.dvd_of_mod_eq_zero hr4
      exact e672_no_elliptic_mod4_zero (by omega) hc0
        (hcop_rc.coprime_dvd_left (dvd_mul_left r1 4)) hc_odd hw0
    · obtain ⟨r1, rfl⟩ : 2 ∣ r := even_iff_two_dvd.mp hr_even
      exact e672_no_elliptic_mod4_two (by omega) (by omega)
        (hcop_rc.coprime_dvd_left (dvd_mul_left r1 2))
        (e672_odd_iff_mod_two.mpr (by omega)) hc_odd hw0
  · exact e672_no_elliptic_odd hr0 hc0 hcop_rc hr_odd hw0

/- ### Main theorem -/

theorem erdos_672.variants.euler :
    Erdos672With 4 2 := by
  intro s _hs_card n hn d hd _hcop hap q hprod
  have hs_eq : s = {n, n + d, n + 2 * d, n + 3 * d} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ (s : Set ℕ) := hx
      rw [hap.2] at hx'
      rcases hx' with ⟨m, hm, rfl⟩
      have hm4 : m < 4 := by exact_mod_cast hm
      interval_cases m <;> simp
    · intro hx
      have hx' : x ∈ (s : Set ℕ) := by
        rw [hap.2]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by simp⟩
        · exact ⟨3, by norm_num, by simp⟩
      exact hx'
  have hprod_ap : n * (n + d) * (n + 2 * d) * (n + 3 * d) = q ^ 2 := by
    rw [hs_eq] at hprod
    rw [Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton] at hprod
    linarith only [hprod]
  set g : ℕ := Nat.gcd (2 * n) (n + 3 * d)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set r : ℕ := (2 * n) / g
  set s' : ℕ := (n + 3 * d) / g
  have hrg : g * r = 2 * n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hsg : g * s' = n + 3 * d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop_rs : Nat.Coprime r s' := Nat.coprime_div_gcd_div_gcd hg0
  have hr0 : 0 < r := by nlinarith only [hn, hrg]
  have hr_lt : r < 2 * s' := by nlinarith only [hd, hrg, hsg]
  have h3 : g * (r + s') = 3 * (n + d) := by nlinarith only [hrg, hsg]
  have h6 : g * (r + 4 * s') = 6 * (n + 2 * d) := by nlinarith only [hrg, hsg]
  have hmain : g ^ 4 * (s' * r * (r + s') * (r + 4 * s')) = (6 * q) ^ 2 := by
    calc g ^ 4 * (s' * r * (r + s') * (r + 4 * s'))
        = (g * r) * (g * (r + s')) * (g * (r + 4 * s')) * (g * s') := by ring
      _ = (2 * n) * (3 * (n + d)) * (6 * (n + 2 * d)) * (n + 3 * d) := by
            rw [hrg, h3, h6, hsg]
      _ = 36 * (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by ring
      _ = 36 * q ^ 2 := by rw [hprod_ap]
      _ = (6 * q) ^ 2 := by ring
  have hg2_dvd : g ^ 2 ∣ 6 * q := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    exact ⟨s' * r * (r + s') * (r + 4 * s'), by rw [← hmain]; ring⟩
  obtain ⟨z, hz⟩ := hg2_dvd
  have hell : s' * r * (r + s') * (r + 4 * s') = z ^ 2 := by
    have : g ^ 4 * (s' * r * (r + s') * (r + 4 * s')) = g ^ 4 * z ^ 2 := by
      rw [hmain, hz]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  exact e672_no_elliptic hr0 hr_lt hcop_rs hell

end OpenProofs.Erdos672
