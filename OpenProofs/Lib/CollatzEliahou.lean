import OpenProofs.Lib.CollatzCycles

/-!
# Eliahou-style lower bounds on nontrivial Collatz cycle lengths

Given a verified convergence range `[1, N)` for the upstream Collatz map `collatzStep`,
`OpenProofs.Lib.CollatzCycles` shows that any nontrivial cycle of period `p` has halving count `e`
and tripling count `o` satisfying `e + o = p`, `0 < o`, `3 ^ o < 2 ^ e`, and
`2 ^ e * N ^ o ≤ (3 * N + 1) ^ o`.

Following Eliahou (1993, *Discrete Math.* 118, 45–56), two Farey-neighbour rational approximations
`a1 / b1 < log₂ 3 < a2 / b2` with `a2 * b1 = a1 * b2 + 1` and a gap inequality ruling out
`e / o ≥ a2 / b2` force `o = b1 * u + b2 * v` and `e = a1 * u + a2 * v` for integers `u, v ≥ 1`,
hence `p = e + o ≥ a1 + a2 + b1 + b2`. A third lower approximation `(k + 1) * a1 + k * a2` over
`(k + 1) * b1 + k * b2` yields Eliahou's three-term linear-combination form.

We also prove a 3-state paired-step refinement (`ce_cycle_counts_paired`): any odd cycle element
`x` with `3 * x + 1 < 4 * N` must satisfy `x ≡ 3 (mod 4)` (else `(3 * x + 1) / 4 < N`), forcing its
next odd iterate `(3 * x + 1) / 2 ≥ (3 * N + 1) / 2`. Pairing each small odd element with this
forced successor improves the multiplicative bound to `2 ^ e * (6 * N) ^ o ≤ (18 * N + 5) ^ o`
for all `3 ≤ N` (an effective `6/5` gain on `N`), raising the unconditional `N = 2 ^ 24` cycle
length lower bound from `31733` to `33452`.

To certify the large integer inequalities `2 ^ a1 < 3 ^ b1` and the Bernoulli-linearized gaps
`3 ^ b2 * M < 2 ^ a2 * (M - r * b2)` for exponents up to `10 ^ 11` and beyond inside the Lean
kernel without constructing multi-gigabyte powers of `3`, we implement verified fixed-point binary
exponentiation in pure `ℕ` using `Nat.rec`.
-/

namespace OpenProofs.Lib.CollatzEliahou

open CollatzConjecture
open OpenProofs.Lib.CollatzCycles (cc_orbit_large cc_cycle_counts)

/- ### Part 1: Generalized Bernoulli inequality and Farey-neighbour cycle bounds -/

/-- Generalized Bernoulli lower bound in `ℕ`: `M ^ k * (M - r * k) ≤ (M - r) ^ k * M`
whenever `r * k ≤ M`. -/
lemma ce_bernoulli_sub_mul (M r : ℕ) :
    ∀ k : ℕ, r * k ≤ M → M ^ k * (M - r * k) ≤ (M - r) ^ k * M := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : r * k ≤ M := le_trans (Nat.mul_le_mul_left r (Nat.le_succ k)) hk
    have hrM : r ≤ M := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (k + 1) := Nat.mul_le_mul_left r (Nat.succ_pos k)
        _ ≤ M := hk
    have h1 : M * (M - r * (k + 1)) ≤ (M - r) * (M - r * k) := by
      set d := M - r * (k + 1)
      have e1 : M - r * k = d + r := by
        have : r * (k + 1) = r * k + r := by ring
        omega
      have e2 : M = d + r * k + r := by
        have : r * (k + 1) = r * k + r := by ring
        omega
      have e3 : M - r = d + r * k := by omega
      rw [e3, e1, e2]
      have hcalc : (d + r * k) * (d + r) = (d + r * k + r) * d + r * r * k := by ring
      rw [hcalc]
      exact Nat.le_add_right _ _
    calc M ^ (k + 1) * (M - r * (k + 1))
        = M ^ k * (M * (M - r * (k + 1))) := by rw [pow_succ]; ring
      _ ≤ M ^ k * ((M - r) * (M - r * k)) := Nat.mul_le_mul_left _ h1
      _ = (M - r) * (M ^ k * (M - r * k)) := by ring
      _ ≤ (M - r) * ((M - r) ^ k * M) := Nat.mul_le_mul_left _ (ih hk')
      _ = (M - r) ^ (k + 1) * M := by rw [pow_succ]; ring

/-- Generalized Bernoulli upper bound `(M + r) ^ k * (M - r * k) ≤ M ^ (k + 1)`
for `0 < M` and `r * k ≤ M`. -/
lemma ce_bernoulli_add_mul (M r k : ℕ) (hM : 0 < M) (hk : r * k ≤ M) :
    (M + r) ^ k * (M - r * k) ≤ M ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hrM : r ≤ M := by
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * k := Nat.mul_le_mul_left r hkpos
      _ ≤ M := hk
  have hsq : (M + r) * (M - r) ≤ M * M := by
    set d := M - r
    have hMd : M = d + r := by omega
    have e1 : (M + r) * (M - r) = d * d + 2 * d * r := by
      rw [hMd]
      have : d + r - r = d := Nat.add_sub_cancel d r
      rw [this]
      ring
    have e2 : M * M = d * d + 2 * d * r + r * r := by
      rw [hMd]
      ring
    rw [e1, e2]
    exact Nat.le_add_right _ _
  have hpow : (M + r) ^ k * (M - r) ^ k ≤ M ^ k * M ^ k := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hsq k
  have hsub := ce_bernoulli_sub_mul M r k hk
  have hchain : M ^ k * ((M + r) ^ k * (M - r * k)) ≤ M ^ k * M ^ (k + 1) := by
    calc M ^ k * ((M + r) ^ k * (M - r * k))
        = (M + r) ^ k * (M ^ k * (M - r * k)) := by ring
      _ ≤ (M + r) ^ k * ((M - r) ^ k * M) := Nat.mul_le_mul_left _ hsub
      _ = ((M + r) ^ k * (M - r) ^ k) * M := by ring
      _ ≤ (M ^ k * M ^ k) * M := Nat.mul_le_mul_right _ hpow
      _ = M ^ k * M ^ (k + 1) := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos hM)

/-- Linearized Bernoulli gap for `(D, 3 * D + r)` implies `(3 * D + r) ^ b2 < 2 ^ a2 * D ^ b2`. -/
lemma ce_exact_gap_of_bernoulli_mul (D r a2 b2 : ℕ) (hb2 : r * b2 < 3 * D)
    (hgap : 3 ^ b2 * (3 * D) < 2 ^ a2 * (3 * D - r * b2)) :
    (3 * D + r) ^ b2 < 2 ^ a2 * D ^ b2 := by
  have h3D : 0 < 3 * D := lt_of_le_of_lt (Nat.zero_le _) hb2
  have hD : 0 < D := by omega
  have hbern := ce_bernoulli_add_mul (3 * D) r b2 h3D (le_of_lt hb2)
  have hlt : (3 * D + r) ^ b2 * (3 * D - r * b2) < (2 ^ a2 * D ^ b2) * (3 * D - r * b2) := by
    calc (3 * D + r) ^ b2 * (3 * D - r * b2)
        ≤ (3 * D) ^ (b2 + 1) := hbern
      _ = (3 ^ b2 * (3 * D)) * D ^ b2 := by
          rw [pow_succ, mul_pow]
          ring
      _ < (2 ^ a2 * (3 * D - r * b2)) * D ^ b2 :=
          Nat.mul_lt_mul_of_pos_right hgap (Nat.pow_pos hD)
      _ = (2 ^ a2 * D ^ b2) * (3 * D - r * b2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Plain Bernoulli gap (`r = 1`): `b2 < 3 * N` and `3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2)`
imply `(3 * N + 1) ^ b2 < 2 ^ a2 * N ^ b2`. -/
lemma ce_exact_gap_of_bernoulli (N a2 b2 : ℕ) (hb2 : b2 < 3 * N)
    (hgap : 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2)) :
    (3 * N + 1) ^ b2 < 2 ^ a2 * N ^ b2 := by
  simpa [one_mul] using ce_exact_gap_of_bernoulli_mul N 1 a2 b2 (by simpa using hb2) (by simpa using hgap)

/-- Lower rational bound `a1 / b1 < log₂ 3` forces `a1 * o < e * b1` whenever `3 ^ o < 2 ^ e`. -/
lemma ce_lower_slope (a1 b1 e o : ℕ) (hlow : 2 ^ a1 < 3 ^ b1) (h3 : 3 ^ o < 2 ^ e) :
    a1 * o < e * b1 := by
  have hb1 : b1 ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hlow
    have hpos : 1 ≤ 2 ^ a1 := Nat.one_le_pow a1 2 (by decide)
    omega
  by_contra hle
  have hle' : e * b1 ≤ a1 * o := Nat.le_of_not_lt hle
  have hcontra : 2 ^ (e * b1) < 2 ^ (e * b1) := by
    calc 2 ^ (e * b1)
        ≤ 2 ^ (a1 * o) := Nat.pow_le_pow_right (by decide) hle'
      _ = (2 ^ a1) ^ o := pow_mul 2 a1 o
      _ ≤ (3 ^ b1) ^ o := Nat.pow_le_pow_left (le_of_lt hlow) o
      _ = (3 ^ o) ^ b1 := by rw [← pow_mul, mul_comm b1 o, pow_mul]
      _ < (2 ^ e) ^ b1 := Nat.pow_lt_pow_left h3 hb1
      _ = 2 ^ (e * b1) := (pow_mul 2 e b1).symm
  exact lt_irrefl _ hcontra

/-- Generic upper slope exclusion: `U ^ b2 < 2 ^ a2 * D ^ b2` and `2 ^ e * D ^ o ≤ U ^ o`
with `0 < o` force `e * b2 < a2 * o`. -/
lemma ce_upper_slope_gen (D U a2 b2 e o : ℕ) (ho : 0 < o)
    (hgap : U ^ b2 < 2 ^ a2 * D ^ b2)
    (hB : 2 ^ e * D ^ o ≤ U ^ o) :
    e * b2 < a2 * o := by
  by_contra hle
  have hle' : a2 * o ≤ e * b2 := Nat.le_of_not_lt hle
  have hcontra : (U ^ b2) ^ o < (U ^ b2) ^ o := by
    calc (U ^ b2) ^ o
        < (2 ^ a2 * D ^ b2) ^ o := Nat.pow_lt_pow_left hgap (Nat.ne_of_gt ho)
      _ = 2 ^ (a2 * o) * D ^ (b2 * o) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (e * b2) * D ^ (b2 * o) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle')
      _ = (2 ^ e * D ^ o) ^ b2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm o b2]
      _ ≤ (U ^ o) ^ b2 := Nat.pow_le_pow_left hB b2
      _ = (U ^ b2) ^ o := by rw [← pow_mul, ← pow_mul, mul_comm o b2]
  exact lt_irrefl _ hcontra

/-- Farey decomposition: if `a1 * o < e * b1`, `e * b2 < a2 * o`, and `a2 * b1 = a1 * b2 + 1`,
then `o = b1 * u + b2 * v` and `e = a1 * u + a2 * v` for positive `u, v`. -/
lemma ce_farey_decomp (a1 b1 a2 b2 e o : ℕ)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hlo : a1 * o < e * b1) (hhi : e * b2 < a2 * o) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ o = b1 * u + b2 * v ∧ e = a1 * u + a2 * v := by
  refine ⟨a2 * o - e * b2, e * b1 - a1 * o, by omega, by omega, ?_, ?_⟩
  · have hu : (a2 * o - e * b2) + e * b2 = a2 * o := Nat.sub_add_cancel (le_of_lt hhi)
    have hv : (e * b1 - a1 * o) + a1 * o = e * b1 := Nat.sub_add_cancel (le_of_lt hlo)
    have heq :
        b1 * (a2 * o - e * b2) + b2 * (e * b1 - a1 * o) + (b1 * (e * b2) + b2 * (a1 * o)) =
          o + (b1 * (e * b2) + b2 * (a1 * o)) := by
      calc b1 * (a2 * o - e * b2) + b2 * (e * b1 - a1 * o) + (b1 * (e * b2) + b2 * (a1 * o))
          = b1 * ((a2 * o - e * b2) + e * b2) + b2 * ((e * b1 - a1 * o) + a1 * o) := by ring
        _ = b1 * (a2 * o) + b2 * (e * b1) := by rw [hu, hv]
        _ = (a2 * b1) * o + b1 * (e * b2) := by ring
        _ = (a1 * b2 + 1) * o + b1 * (e * b2) := by rw [hfarey]
        _ = o + (b1 * (e * b2) + b2 * (a1 * o)) := by ring
    exact (Nat.add_right_cancel heq).symm
  · have hu : (a2 * o - e * b2) + e * b2 = a2 * o := Nat.sub_add_cancel (le_of_lt hhi)
    have hv : (e * b1 - a1 * o) + a1 * o = e * b1 := Nat.sub_add_cancel (le_of_lt hlo)
    have heq :
        a1 * (a2 * o - e * b2) + a2 * (e * b1 - a1 * o) + (a1 * (e * b2) + a2 * (a1 * o)) =
          e + (a1 * (e * b2) + a2 * (a1 * o)) := by
      calc a1 * (a2 * o - e * b2) + a2 * (e * b1 - a1 * o) + (a1 * (e * b2) + a2 * (a1 * o))
          = a1 * ((a2 * o - e * b2) + e * b2) + a2 * ((e * b1 - a1 * o) + a1 * o) := by ring
        _ = a1 * (a2 * o) + a2 * (e * b1) := by rw [hu, hv]
        _ = a2 * (a1 * o) + (a2 * b1) * e := by ring
        _ = a2 * (a1 * o) + (a1 * b2 + 1) * e := by rw [hfarey]
        _ = e + (a1 * (e * b2) + a2 * (a1 * o)) := by ring
    exact (Nat.add_right_cancel heq).symm

/-- General exact-gap Eliahou decomposition for a nontrivial Collatz cycle. -/
theorem ce_cycle_decomp_exact (N a1 b1 a2 b2 : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hgap : (3 * N + 1) ^ b2 < 2 ^ a2 * N ^ b2)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ e o u v : ℕ, e + o = p ∧ 3 ^ o < 2 ^ e ∧ 1 ≤ u ∧ 1 ≤ v ∧
      o = b1 * u + b2 * v ∧ e = a1 * u + a2 * v := by
  have hlarge := cc_orbit_large N hver n p hn hp hcyc hnt
  obtain ⟨e, o, hsum, ho, h3, hB⟩ := cc_cycle_counts N n p hn hp hlarge hcyc
  have hlo := ce_lower_slope a1 b1 e o hlow h3
  have hhi := ce_upper_slope_gen N (3 * N + 1) a2 b2 e o ho hgap hB
  obtain ⟨u, v, hu, hv, ho_eq, he_eq⟩ := ce_farey_decomp a1 b1 a2 b2 e o hfarey hlo hhi
  exact ⟨e, o, u, v, hsum, h3, hu, hv, ho_eq, he_eq⟩

/-- General cycle length lower bound from Farey-neighbour certificates (exact gap form). -/
theorem ce_cycle_length_of_convergents_exact (N a1 b1 a2 b2 : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hgap : (3 * N + 1) ^ b2 < 2 ^ a2 * N ^ b2)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p := by
  obtain ⟨e, o, u, v, hsum, _, hu, hv, ho_eq, he_eq⟩ :=
    ce_cycle_decomp_exact N a1 b1 a2 b2 hver hlow hfarey hgap n p hn hp hcyc hnt
  have h1 : b1 + b2 ≤ o := by
    rw [ho_eq]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right b1 hu) (Nat.le_mul_of_pos_right b2 hv)
  have h2 : a1 + a2 ≤ e := by
    rw [he_eq]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right a1 hu) (Nat.le_mul_of_pos_right a2 hv)
  omega

/-- General cycle length lower bound from Farey-neighbour certificates (Bernoulli linearized gap). -/
theorem ce_cycle_length_of_convergents (N a1 b1 a2 b2 : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : b2 < 3 * N)
    (hgap : 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p :=
  ce_cycle_length_of_convergents_exact N a1 b1 a2 b2 hver hlow hfarey
    (ce_exact_gap_of_bernoulli N a2 b2 hb2 hgap) n p hn hp hcyc hnt

/-- General Eliahou three-term linear-combination form for nontrivial Collatz cycle periods. -/
theorem ce_cycle_length_form_of_convergents (N a1 b1 a2 b2 k : ℕ)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : b2 < 3 * N)
    (hgap : 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2))
    (hlow3 : 2 ^ ((k + 1) * a1 + k * a2) < 3 ^ ((k + 1) * b1 + k * b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ a b c : ℕ, 1 ≤ b ∧ a * c = 0 ∧
      p = (a2 + b2) * a + (a1 + a2 + b1 + b2) * b +
        ((k + 1) * (a1 + b1) + k * (a2 + b2)) * c := by
  obtain ⟨e, o, u, v, hsum, h3, hu, hv, ho_eq, he_eq⟩ :=
    ce_cycle_decomp_exact N a1 b1 a2 b2 hver hlow hfarey
      (ce_exact_gap_of_bernoulli N a2 b2 hb2 hgap) n p hn hp hcyc hnt
  have hlo3 := ce_lower_slope ((k + 1) * a1 + k * a2) ((k + 1) * b1 + k * b2) e o hlow3 h3
  have hku : k * u < (k + 1) * v := by
    have hident :
        e * ((k + 1) * b1 + k * b2) + k * u =
          ((k + 1) * a1 + k * a2) * o + (k + 1) * v := by
      rw [he_eq, ho_eq]
      have hrel :
          (a1 * u + a2 * v) * ((k + 1) * b1 + k * b2) + (a1 * b2) * ((k + 1) * v) +
              (a2 * b1) * (k * u) + k * u =
            ((k + 1) * a1 + k * a2) * (b1 * u + b2 * v) + (a2 * b1) * ((k + 1) * v) +
              (a1 * b2) * (k * u) + k * u := by ring
      rw [hfarey] at hrel
      have hrel2 :
          (a1 * u + a2 * v) * ((k + 1) * b1 + k * b2) + k * u +
              ((a1 * b2) * ((k + 1) * v) + (a1 * b2) * (k * u) + k * u) =
            ((k + 1) * a1 + k * a2) * (b1 * u + b2 * v) + (k + 1) * v +
              ((a1 * b2) * ((k + 1) * v) + (a1 * b2) * (k * u) + k * u) := by
        linarith
      exact Nat.add_right_cancel hrel2
    omega
  by_cases huv : u ≤ v
  · set a := v - u
    have hv' : v = u + a := by omega
    refine ⟨a, u, 0, hu, mul_zero _, ?_⟩
    rw [← hsum, he_eq, ho_eq, hv']
    ring
  · have hvu : v < u := Nat.lt_of_not_le huv
    set c := u - v
    have hc : 1 ≤ c := by omega
    have hu_eq : u = v + c := by omega
    have hkcv : k * c < v := by
      have : k * (v + c) < (k + 1) * v := by rwa [← hu_eq]
      nlinarith
    set b := v - k * c
    have hb : 1 ≤ b := by omega
    have hv_eq : v = b + k * c := by omega
    have hu_eq2 : u = b + (k + 1) * c := by
      rw [hu_eq, hv_eq]
      ring
    refine ⟨0, b, c, hb, zero_mul _, ?_⟩
    rw [← hsum, he_eq, ho_eq, hu_eq2, hv_eq]
    ring

/- ### Part 2: 3-state paired-step refinement (`N_eff = 6/5 * N`) -/

/-- Auxiliary inequality: `4 * N ≤ 3 * x + 1` and `3 ≤ N` imply `(3 * x + 1) * (6 * N) ≤ x * (18 * N + 5)`. -/
lemma ce_large_odd_step (N x : ℕ) (hN : 3 ≤ N) (hx : 4 * N ≤ 3 * x + 1) :
    (3 * x + 1) * (6 * N) ≤ x * (18 * N + 5) := by
  have h5x : 6 * N ≤ 5 * x := by omega
  have e1 : (3 * x + 1) * (6 * N) = 18 * (x * N) + 6 * N := by ring
  have e2 : x * (18 * N + 5) = 18 * (x * N) + 5 * x := by ring
  omega

/-- Auxiliary inequality for the second odd step in a small-odd pair: `3 * N + 1 ≤ 2 * x` implies
`(3 * x + 1) * (3 * N + 1) ≤ x * (9 * N + 5)`. -/
lemma ce_paired_second_step (N x : ℕ) (hx : 3 * N + 1 ≤ 2 * x) :
    (3 * x + 1) * (3 * N + 1) ≤ x * (9 * N + 5) := by
  have e1 : (3 * x + 1) * (3 * N + 1) = 9 * (x * N) + 3 * x + (3 * N + 1) := by ring
  have e2 : x * (9 * N + 5) = 9 * (x * N) + 3 * x + 2 * x := by ring
  omega

/-- Extract `0 < o` and `3 ^ o < 2 ^ e` from `e + o = p`, `0 < p`, `3 ^ o ≤ 2 ^ e`, and
`2 ^ e * D ^ o ≤ U ^ o` whenever `D = 6 * N` and `U = 18 * N + 5` (actually whenever `U = 1` at `o = 0`). -/
lemma ce_counts_strict (D U p e o : ℕ) (hp : 0 < p) (hsum : e + o = p)
    (hA : 3 ^ o ≤ 2 ^ e) (hB : 2 ^ e * D ^ o ≤ U ^ o) :
    0 < o ∧ 3 ^ o < 2 ^ e := by
  have ho : 0 < o := by
    by_contra h0
    have ho0 : o = 0 := by omega
    subst ho0
    rw [pow_zero, pow_zero, mul_one] at hB
    have he0 : e = 0 := by
      by_contra hne
      have : 1 < 2 ^ e := Nat.one_lt_two_pow hne
      omega
    omega
  refine ⟨ho, lt_of_le_of_ne hA ?_⟩
  intro heq
  rcases Nat.eq_zero_or_pos e with he | he
  · rw [he, pow_zero] at heq
    have : 1 < 3 ^ o := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  · have h2 : 2 ∣ 3 ^ o := by
      rw [heq]; exact dvd_pow_self 2 (by omega)
    have h3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega

/-- Paired-step refinement of `cc_cycle_counts`: along any cycle staying at or above `N ≥ 3`,
each odd element `x` with `3 * x + 1 < 4 * N` forces its next odd iterate `(3 * x + 1) / 2` to
satisfy `3 * N + 1 ≤ 2 * y`, yielding the stronger bound `2 ^ e * (6 * N) ^ o ≤ (18 * N + 5) ^ o`. -/
lemma ce_cycle_counts_paired (N n p : ℕ) (hN : 3 ≤ N) (hp : 0 < p)
    (hlarge : ∀ t, N ≤ collatzStep^[t] n) (hcyc : collatzStep^[p] n = n) :
    ∃ e o, e + o = p ∧ 0 < o ∧ 3 ^ o < 2 ^ e ∧ 2 ^ e * (6 * N) ^ o ≤ (18 * N + 5) ^ o := by
  by_cases hall : ∀ t, ¬ Even (collatzStep^[t] n) → 4 * N ≤ 3 * collatzStep^[t] n + 1
  · -- Case 1: every odd element in the orbit already satisfies `4 * N ≤ 3 * x + 1`.
    have hinv : ∀ i : ℕ, ∃ e o, e + o = i ∧ 3 ^ o * n ≤ 2 ^ e * collatzStep^[i] n ∧
        2 ^ e * collatzStep^[i] n * (6 * N) ^ o ≤ (18 * N + 5) ^ o * n := by
      intro i
      induction i with
      | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
      | succ i ih =>
        obtain ⟨e, o, hi, hA, hB⟩ := ih
        have hbig := hall i
        rw [Function.iterate_succ_apply']
        generalize collatzStep^[i] n = x at hA hB hbig
        by_cases hev : Even x
        · have hstep : collatzStep x = x / 2 := by rw [collatzStep, if_pos hev]
          have h2 : 2 * (x / 2) = x := Nat.two_mul_div_two_of_even hev
          have e1 : 2 ^ (e + 1) * (x / 2) = 2 ^ e * x := by rw [pow_succ, mul_assoc, h2]
          refine ⟨e + 1, o, by omega, ?_, ?_⟩
          · rw [hstep, e1]; exact hA
          · rw [hstep, e1]; exact hB
        · have hstep : collatzStep x = 3 * x + 1 := by rw [collatzStep, if_neg hev]
          have hk := ce_large_odd_step N x hN (hbig hev)
          refine ⟨e, o + 1, by omega, ?_, ?_⟩
          · rw [hstep]
            calc 3 ^ (o + 1) * n = 3 * (3 ^ o * n) := by ring
              _ ≤ 3 * (2 ^ e * x) := Nat.mul_le_mul_left _ hA
              _ ≤ 2 ^ e * (3 * x + 1) := by
                  have : 2 ^ e * (3 * x + 1) = 3 * (2 ^ e * x) + 2 ^ e := by ring
                  rw [this]; exact Nat.le_add_right _ _
          · rw [hstep]
            calc 2 ^ e * (3 * x + 1) * (6 * N) ^ (o + 1)
                = 2 ^ e * (6 * N) ^ o * ((3 * x + 1) * (6 * N)) := by rw [pow_succ]; ring
              _ ≤ 2 ^ e * (6 * N) ^ o * (x * (18 * N + 5)) := Nat.mul_le_mul_left _ hk
              _ = (18 * N + 5) * (2 ^ e * x * (6 * N) ^ o) := by ring
              _ ≤ (18 * N + 5) * ((18 * N + 5) ^ o * n) := Nat.mul_le_mul_left _ hB
              _ = (18 * N + 5) ^ (o + 1) * n := by rw [pow_succ]; ring
    obtain ⟨e, o, hsum, hA, hB⟩ := hinv p
    rw [hcyc] at hA hB
    have hn : 0 < n := lt_of_lt_of_le (by omega) (hlarge 0)
    have hA' : 3 ^ o ≤ 2 ^ e := Nat.le_of_mul_le_mul_right hA hn
    have hB' : 2 ^ e * (6 * N) ^ o ≤ (18 * N + 5) ^ o := by
      have h : 2 ^ e * (6 * N) ^ o * n ≤ (18 * N + 5) ^ o * n := by
        have e1 : 2 ^ e * (6 * N) ^ o * n = 2 ^ e * n * (6 * N) ^ o := by ring
        rw [e1]; exact hB
      exact Nat.le_of_mul_le_mul_right h hn
    obtain ⟨ho, h3⟩ := ce_counts_strict (6 * N) (18 * N + 5) p e o hp hsum hA' hB'
    exact ⟨e, o, hsum, ho, h3, hB'⟩
  · -- Case 2: rotate the cycle to start at a small odd element `y = collatzStep^[t0] n`.
    push Not at hall
    obtain ⟨t0, hy_odd, hy_small⟩ := hall
    set y := collatzStep^[t0] n
    have hy_large : ∀ t, N ≤ collatzStep^[t] y := by
      intro t
      show N ≤ collatzStep^[t] (collatzStep^[t0] n)
      rw [← Function.iterate_add_apply]
      exact hlarge (t + t0)
    have hy_pos : 0 < y := lt_of_lt_of_le (by omega) (hy_large 0)
    have hy_cyc : collatzStep^[p] y = y := by
      show collatzStep^[p] (collatzStep^[t0] n) = collatzStep^[t0] n
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
    have hinv : ∀ i : ℕ, ∃ e o s : ℕ, e + o = i ∧ 3 ^ o * y ≤ 2 ^ e * collatzStep^[i] y ∧
        ( (s = 0 ∧ 2 ^ e * collatzStep^[i] y * (6 * N) ^ o ≤ (18 * N + 5) ^ o * y) ∨
          (s = 1 ∧ Even (collatzStep^[i] y) ∧ ¬ Even (collatzStep^[i] y / 2) ∧
            3 * N + 1 ≤ collatzStep^[i] y ∧
            2 ^ e * collatzStep^[i] y * (6 * N) ^ o * (18 * N + 5) ≤
              (18 * N + 5) ^ o * y * (6 * (3 * N + 1))) ∨
          (s = 2 ∧ ¬ Even (collatzStep^[i] y) ∧ 3 * N + 1 ≤ 2 * collatzStep^[i] y ∧
            2 ^ e * collatzStep^[i] y * (6 * N) ^ o * (18 * N + 5) ≤
              (18 * N + 5) ^ o * y * (6 * (3 * N + 1))) ) := by
      intro i
      induction i with
      | zero => exact ⟨0, 0, 0, rfl, by simp, Or.inl ⟨rfl, by simp⟩⟩
      | succ i ih =>
        obtain ⟨e, o, s, hi, hA, hS⟩ := ih
        have hx := hy_large i
        have hx3 : N ≤ collatzStep^[3] (collatzStep^[i] y) := by
          rw [← Function.iterate_add_apply]
          exact hy_large (3 + i)
        rw [Function.iterate_succ_apply']
        generalize collatzStep^[i] y = x at hA hS hx hx3
        rcases hS with ⟨rfl, hB⟩ | ⟨rfl, hev, hodd_half, hx_ge, hB⟩ | ⟨rfl, hodd, hx_ge, hB⟩
        · -- From state 0
          by_cases hev : Even x
          · have hstep : collatzStep x = x / 2 := by rw [collatzStep, if_pos hev]
            have h2 : 2 * (x / 2) = x := Nat.two_mul_div_two_of_even hev
            have e1 : 2 ^ (e + 1) * (x / 2) = 2 ^ e * x := by rw [pow_succ, mul_assoc, h2]
            refine ⟨e + 1, o, 0, by omega, ?_, Or.inl ⟨rfl, ?_⟩⟩
            · rw [hstep, e1]; exact hA
            · rw [hstep, e1]; exact hB
          · have hstep : collatzStep x = 3 * x + 1 := by rw [collatzStep, if_neg hev]
            have hA' : 3 ^ (o + 1) * y ≤ 2 ^ e * (3 * x + 1) := by
              calc 3 ^ (o + 1) * y = 3 * (3 ^ o * y) := by ring
                _ ≤ 3 * (2 ^ e * x) := Nat.mul_le_mul_left _ hA
                _ ≤ 2 ^ e * (3 * x + 1) := by
                    have : 2 ^ e * (3 * x + 1) = 3 * (2 ^ e * x) + 2 ^ e := by ring
                    rw [this]; exact Nat.le_add_right _ _
            by_cases hbig : 4 * N ≤ 3 * x + 1
            · have hk := ce_large_odd_step N x hN hbig
              refine ⟨e, o + 1, 0, by omega, by rw [hstep]; exact hA', Or.inl ⟨rfl, ?_⟩⟩
              rw [hstep]
              calc 2 ^ e * (3 * x + 1) * (6 * N) ^ (o + 1)
                  = 2 ^ e * (6 * N) ^ o * ((3 * x + 1) * (6 * N)) := by rw [pow_succ]; ring
                _ ≤ 2 ^ e * (6 * N) ^ o * (x * (18 * N + 5)) := Nat.mul_le_mul_left _ hk
                _ = (18 * N + 5) * (2 ^ e * x * (6 * N) ^ o) := by ring
                _ ≤ (18 * N + 5) * ((18 * N + 5) ^ o * y) := Nat.mul_le_mul_left _ hB
                _ = (18 * N + 5) ^ (o + 1) * y := by rw [pow_succ]; ring
            · have hsmall : 3 * x + 1 < 4 * N := Nat.lt_of_not_le hbig
              have hev1 : Even (3 * x + 1) := by
                rw [Nat.even_iff] at hev ⊢
                omega
              have hodd2 : ¬ Even ((3 * x + 1) / 2) := by
                intro hev2
                have h1 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by
                  rw [collatzStep, if_pos hev1]
                have h2 : collatzStep ((3 * x + 1) / 2) = (3 * x + 1) / 2 / 2 := by
                  rw [collatzStep, if_pos hev2]
                have hiter : collatzStep^[3] x = (3 * x + 1) / 2 / 2 := by
                  show collatzStep (collatzStep (collatzStep x)) = (3 * x + 1) / 2 / 2
                  rw [hstep, h1, h2]
                rw [hiter] at hx3
                omega
              have hge1 : 3 * N + 1 ≤ 3 * x + 1 := by omega
              have hk : (3 * x + 1) * N ≤ x * (3 * N + 1) := by
                have e1 : (3 * x + 1) * N = 3 * (x * N) + N := by ring
                have e2 : x * (3 * N + 1) = 3 * (x * N) + x := by ring
                omega
              refine ⟨e, o + 1, 1, by omega, by rw [hstep]; exact hA',
                Or.inr (Or.inl ⟨rfl, by rw [hstep]; exact hev1, by rw [hstep]; exact hodd2,
                  by rw [hstep]; exact hge1, ?_⟩)⟩
              rw [hstep]
              calc 2 ^ e * (3 * x + 1) * (6 * N) ^ (o + 1) * (18 * N + 5)
                  = 6 * (18 * N + 5) * (2 ^ e * (6 * N) ^ o) * ((3 * x + 1) * N) := by
                      rw [pow_succ]; ring
                _ ≤ 6 * (18 * N + 5) * (2 ^ e * (6 * N) ^ o) * (x * (3 * N + 1)) :=
                    Nat.mul_le_mul_left _ hk
                _ = (18 * N + 5) * (6 * (3 * N + 1)) * (2 ^ e * x * (6 * N) ^ o) := by ring
                _ ≤ (18 * N + 5) * (6 * (3 * N + 1)) * ((18 * N + 5) ^ o * y) :=
                    Nat.mul_le_mul_left _ hB
                _ = (18 * N + 5) ^ (o + 1) * y * (6 * (3 * N + 1)) := by rw [pow_succ]; ring
        · -- From state 1: `x` is even, `x / 2` is odd with `3 * N + 1 ≤ 2 * (x / 2)`.
          have hstep : collatzStep x = x / 2 := by rw [collatzStep, if_pos hev]
          have h2 : 2 * (x / 2) = x := Nat.two_mul_div_two_of_even hev
          have e1 : 2 ^ (e + 1) * (x / 2) = 2 ^ e * x := by rw [pow_succ, mul_assoc, h2]
          refine ⟨e + 1, o, 2, by omega, by rw [hstep, e1]; exact hA,
            Or.inr (Or.inr ⟨rfl, by rw [hstep]; exact hodd_half,
              by rw [hstep, h2]; exact hx_ge, by rw [hstep, e1]; exact hB⟩)⟩
        · -- From state 2: `x` is odd with `3 * N + 1 ≤ 2 * x`, redeeming the credit.
          have hstep : collatzStep x = 3 * x + 1 := by rw [collatzStep, if_neg hodd]
          have hA' : 3 ^ (o + 1) * y ≤ 2 ^ e * (3 * x + 1) := by
            calc 3 ^ (o + 1) * y = 3 * (3 ^ o * y) := by ring
              _ ≤ 3 * (2 ^ e * x) := Nat.mul_le_mul_left _ hA
              _ ≤ 2 ^ e * (3 * x + 1) := by
                  have : 2 ^ e * (3 * x + 1) = 3 * (2 ^ e * x) + 2 ^ e := by ring
                  rw [this]; exact Nat.le_add_right _ _
          have hk := ce_paired_second_step N x hx_ge
          have hsq : 36 * N * (9 * N + 5) ≤ (18 * N + 5) * (18 * N + 5) := by
            have e1 : (18 * N + 5) * (18 * N + 5) = 36 * N * (9 * N + 5) + 25 := by ring
            rw [e1]
            exact Nat.le_add_right _ _
          have hpos_fac : 0 < (3 * N + 1) * (18 * N + 5) := by positivity
          have hmul :
              2 ^ e * (3 * x + 1) * (6 * N) ^ (o + 1) * ((3 * N + 1) * (18 * N + 5)) ≤
                ((18 * N + 5) ^ (o + 1) * y) * ((3 * N + 1) * (18 * N + 5)) := by
            calc 2 ^ e * (3 * x + 1) * (6 * N) ^ (o + 1) * ((3 * N + 1) * (18 * N + 5))
                = 6 * N * (2 ^ e * (6 * N) ^ o * (18 * N + 5)) * ((3 * x + 1) * (3 * N + 1)) := by
                    rw [pow_succ]; ring
              _ ≤ 6 * N * (2 ^ e * (6 * N) ^ o * (18 * N + 5)) * (x * (9 * N + 5)) :=
                  Nat.mul_le_mul_left _ hk
              _ = 6 * N * (9 * N + 5) * (2 ^ e * x * (6 * N) ^ o * (18 * N + 5)) := by ring
              _ ≤ 6 * N * (9 * N + 5) * ((18 * N + 5) ^ o * y * (6 * (3 * N + 1))) :=
                  Nat.mul_le_mul_left _ hB
              _ = (36 * N * (9 * N + 5)) * ((18 * N + 5) ^ o * y * (3 * N + 1)) := by ring
              _ ≤ ((18 * N + 5) * (18 * N + 5)) * ((18 * N + 5) ^ o * y * (3 * N + 1)) :=
                  Nat.mul_le_mul_right _ hsq
              _ = ((18 * N + 5) ^ (o + 1) * y) * ((3 * N + 1) * (18 * N + 5)) := by
                  rw [pow_succ]; ring
          refine ⟨e, o + 1, 0, by omega, by rw [hstep]; exact hA',
            Or.inl ⟨rfl, by rw [hstep]; exact Nat.le_of_mul_le_mul_right hmul hpos_fac⟩⟩
    obtain ⟨e, o, s, hsum, hA, hS⟩ := hinv p
    rw [hy_cyc] at hA hS
    have hB : 2 ^ e * y * (6 * N) ^ o ≤ (18 * N + 5) ^ o * y := by
      rcases hS with ⟨_, hB⟩ | ⟨_, hev, _, _, _⟩ | ⟨_, _, hy_ge, _⟩
      · exact hB
      · exact absurd hev hy_odd
      · omega
    have hA' : 3 ^ o ≤ 2 ^ e := Nat.le_of_mul_le_mul_right hA hy_pos
    have hB' : 2 ^ e * (6 * N) ^ o ≤ (18 * N + 5) ^ o := by
      have h : 2 ^ e * (6 * N) ^ o * y ≤ (18 * N + 5) ^ o * y := by
        have e1 : 2 ^ e * (6 * N) ^ o * y = 2 ^ e * y * (6 * N) ^ o := by ring
        rw [e1]; exact hB
      exact Nat.le_of_mul_le_mul_right h hy_pos
    obtain ⟨ho, h3⟩ := ce_counts_strict (6 * N) (18 * N + 5) p e o hp hsum hA' hB'
    exact ⟨e, o, hsum, ho, h3, hB'⟩

/-- General paired-step cycle length lower bound (`N_eff = 6/5 * N`, valid for `3 ≤ N`). -/
theorem ce_cycle_length_of_convergents_paired (N a1 b1 a2 b2 : ℕ) (hN : 3 ≤ N)
    (hver : ∀ n : ℕ, 0 < n → n < N → ∃ m, collatzStep^[m] n = 1)
    (hlow : 2 ^ a1 < 3 ^ b1)
    (hfarey : a2 * b1 = a1 * b2 + 1)
    (hb2 : 5 * b2 < 18 * N)
    (hgap : 3 ^ b2 * (18 * N) < 2 ^ a2 * (18 * N - 5 * b2))
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    a1 + a2 + b1 + b2 ≤ p := by
  have hlarge := cc_orbit_large N hver n p hn hp hcyc hnt
  obtain ⟨e, o, hsum, ho, h3, hB⟩ := ce_cycle_counts_paired N n p hN hp hlarge hcyc
  have hgap_ex : (18 * N + 5) ^ b2 < 2 ^ a2 * (6 * N) ^ b2 := by
    have h18 : 3 * (6 * N) = 18 * N := by ring
    have h := ce_exact_gap_of_bernoulli_mul (6 * N) 5 a2 b2
      (by rwa [h18]) (by rwa [h18])
    rwa [h18] at h
  have hlo := ce_lower_slope a1 b1 e o hlow h3
  have hhi := ce_upper_slope_gen (6 * N) (18 * N + 5) a2 b2 e o ho hgap_ex hB
  obtain ⟨u, v, hu, hv, ho_eq, he_eq⟩ := ce_farey_decomp a1 b1 a2 b2 e o hfarey hlo hhi
  have h1 : b1 + b2 ≤ o := by
    rw [ho_eq]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right b1 hu) (Nat.le_mul_of_pos_right b2 hv)
  have h2 : a1 + a2 ≤ e := by
    rw [he_eq]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right a1 hu) (Nat.le_mul_of_pos_right a2 hv)
  omega

/- ### Part 3: Verified fixed-point binary exponentiation for powers of `3` -/

/-- Normalized lower-bound multiplication for `(m, s)` representing `m * 2 ^ s / W`. -/
def ceMulLo (W : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  let q := (x.1 * y.1) / W
  if Nat.ble (2 * W) q then (q / 2, x.2 + y.2 + 1) else (q, x.2 + y.2)

/-- Normalized upper-bound multiplication for `(M, s)` representing `M * 2 ^ s / W`. -/
def ceMulHi (W : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  let q := (x.1 * y.1 + (W - 1)) / W
  if Nat.ble (2 * W) q then ((q + 1) / 2, x.2 + y.2 + 1) else (q, x.2 + y.2)

/-- Ceiling division inequality `n ≤ ((n + (d - 1)) / d) * d` for `0 < d`. -/
lemma ce_le_ceil_div_mul (n d : ℕ) (hd : 0 < d) : n ≤ ((n + (d - 1)) / d) * d := by
  have hmod : (n + (d - 1)) % d < d := Nat.mod_lt _ hd
  have hdiv := Nat.div_add_mod (n + (d - 1)) d
  have hcomm : d * ((n + (d - 1)) / d) = ((n + (d - 1)) / d) * d := Nat.mul_comm _ _
  omega

lemma ceMulLo_sound (P k1 k2 : ℕ) (x y : ℕ × ℕ)
    (hx : x.1 * 2 ^ x.2 ≤ 3 ^ k1 * 2 ^ P)
    (hy : y.1 * 2 ^ y.2 ≤ 3 ^ k2 * 2 ^ P) :
    (ceMulLo (2 ^ P) x y).1 * 2 ^ (ceMulLo (2 ^ P) x y).2 ≤ 3 ^ (k1 + k2) * 2 ^ P := by
  have hW : 0 < 2 ^ P := Nat.pow_pos (by decide)
  set W := 2 ^ P
  have hprod : (x.1 * y.1) * 2 ^ (x.2 + y.2) ≤ (3 ^ (k1 + k2) * W) * W := by
    calc (x.1 * y.1) * 2 ^ (x.2 + y.2)
        = (x.1 * 2 ^ x.2) * (y.1 * 2 ^ y.2) := by rw [pow_add]; ring
      _ ≤ (3 ^ k1 * W) * (3 ^ k2 * W) := Nat.mul_le_mul hx hy
      _ = (3 ^ (k1 + k2) * W) * W := by rw [pow_add]; ring
  have hq : ((x.1 * y.1) / W) * 2 ^ (x.2 + y.2) ≤ 3 ^ (k1 + k2) * W := by
    apply Nat.le_of_mul_le_mul_right _ hW
    calc ((x.1 * y.1) / W) * 2 ^ (x.2 + y.2) * W
        = ((x.1 * y.1) / W * W) * 2 ^ (x.2 + y.2) := by ring
      _ ≤ (x.1 * y.1) * 2 ^ (x.2 + y.2) :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ (3 ^ (k1 + k2) * W) * W := hprod
  unfold ceMulLo
  dsimp only
  split_ifs
  · calc (x.1 * y.1 / W / 2) * 2 ^ (x.2 + y.2 + 1)
        = (x.1 * y.1 / W / 2 * 2) * 2 ^ (x.2 + y.2) := by rw [pow_succ]; ring
      _ ≤ (x.1 * y.1 / W) * 2 ^ (x.2 + y.2) :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 2)
      _ ≤ 3 ^ (k1 + k2) * W := hq
  · exact hq

lemma ceMulHi_sound (P k1 k2 : ℕ) (x y : ℕ × ℕ)
    (hx : 3 ^ k1 * 2 ^ P ≤ x.1 * 2 ^ x.2)
    (hy : 3 ^ k2 * 2 ^ P ≤ y.1 * 2 ^ y.2) :
    3 ^ (k1 + k2) * 2 ^ P ≤ (ceMulHi (2 ^ P) x y).1 * 2 ^ (ceMulHi (2 ^ P) x y).2 := by
  have hW : 0 < 2 ^ P := Nat.pow_pos (by decide)
  set W := 2 ^ P
  have hprod : (3 ^ (k1 + k2) * W) * W ≤ (x.1 * y.1) * 2 ^ (x.2 + y.2) := by
    calc (3 ^ (k1 + k2) * W) * W
        = (3 ^ k1 * W) * (3 ^ k2 * W) := by rw [pow_add]; ring
      _ ≤ (x.1 * 2 ^ x.2) * (y.1 * 2 ^ y.2) := Nat.mul_le_mul hx hy
      _ = (x.1 * y.1) * 2 ^ (x.2 + y.2) := by rw [pow_add]; ring
  have hq : 3 ^ (k1 + k2) * W ≤ ((x.1 * y.1 + (W - 1)) / W) * 2 ^ (x.2 + y.2) := by
    apply Nat.le_of_mul_le_mul_right _ hW
    calc (3 ^ (k1 + k2) * W) * W
        ≤ (x.1 * y.1) * 2 ^ (x.2 + y.2) := hprod
      _ ≤ (((x.1 * y.1 + (W - 1)) / W) * W) * 2 ^ (x.2 + y.2) :=
          Nat.mul_le_mul_right _ (ce_le_ceil_div_mul (x.1 * y.1) W hW)
      _ = ((x.1 * y.1 + (W - 1)) / W) * 2 ^ (x.2 + y.2) * W := by ring
  unfold ceMulHi
  dsimp only
  split_ifs
  · calc 3 ^ (k1 + k2) * W
        ≤ ((x.1 * y.1 + (W - 1)) / W) * 2 ^ (x.2 + y.2) := hq
      _ ≤ ((((x.1 * y.1 + (W - 1)) / W + 1) / 2) * 2) * 2 ^ (x.2 + y.2) :=
          Nat.mul_le_mul_right _ (ce_le_ceil_div_mul _ 2 (by decide))
      _ = (((x.1 * y.1 + (W - 1)) / W + 1) / 2) * 2 ^ (x.2 + y.2 + 1) := by
          rw [pow_succ]; ring
  · exact hq

/-- Binary exponentiation loop implemented with `Nat.rec` (no equation-compiler recursion). -/
def cePowStep (mul : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (W : ℕ) (steps : ℕ) :
    ℕ × ℕ → ℕ × ℕ → ℕ → (ℕ × ℕ) × ℕ :=
  Nat.rec
    (fun acc _ rem => (acc, rem))
    (fun _ ih acc base rem =>
      let acc' := if Nat.beq (rem % 2) 1 then mul W acc base else acc
      let base' := mul W base base
      ih acc' base' (rem / 2))
    steps

lemma cePowStep_zero (mul : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (W : ℕ)
    (acc base : ℕ × ℕ) (rem : ℕ) :
    cePowStep mul W 0 acc base rem = (acc, rem) := rfl

lemma cePowStep_succ (mul : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (W steps : ℕ)
    (acc base : ℕ × ℕ) (rem : ℕ) :
    cePowStep mul W (steps + 1) acc base rem =
      cePowStep mul W steps
        (if Nat.beq (rem % 2) 1 then mul W acc base else acc)
        (mul W base base) (rem / 2) := rfl

lemma cePowStep_sound (mul : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (W : ℕ)
    (Rel : ℕ → ℕ × ℕ → Prop)
    (hmul : ∀ k1 k2 x y, Rel k1 x → Rel k2 y → Rel (k1 + k2) (mul W x y)) :
    ∀ steps a d acc base rem,
      Rel a acc → Rel d base →
      (cePowStep mul W steps acc base rem).2 = 0 →
      Rel (a + d * rem) (cePowStep mul W steps acc base rem).1 := by
  intro steps
  induction steps with
  | zero =>
    intro a d acc base rem ha _ hrem
    rw [cePowStep_zero] at hrem ⊢
    dsimp only at hrem ⊢
    rw [hrem, mul_zero, add_zero]
    exact ha
  | succ steps ih =>
    intro a d acc base rem ha hd hrem
    rw [cePowStep_succ] at hrem ⊢
    have hbase' : Rel (d + d) (mul W base base) := hmul d d base base hd hd
    cases hbit : Nat.beq (rem % 2) 1
    · have hmod : rem % 2 = 0 := by
        have hne : rem % 2 ≠ 1 := Nat.ne_of_beq_eq_false hbit
        have hlt : rem % 2 < 2 := Nat.mod_lt rem (by decide)
        omega
      have hdiv : 2 * (rem / 2) = rem := by
        have := Nat.div_add_mod rem 2
        omega
      have hrem' : (cePowStep mul W steps acc (mul W base base) (rem / 2)).2 = 0 := by
        simpa [hbit] using hrem
      have hres := ih a (d + d) acc (mul W base base) (rem / 2) ha hbase' hrem'
      have heq : a + (d + d) * (rem / 2) = a + d * rem := by
        calc a + (d + d) * (rem / 2)
            = a + d * (2 * (rem / 2)) := by ring
          _ = a + d * rem := by rw [hdiv]
      simpa [hbit, heq] using hres
    · have hmod : rem % 2 = 1 := Nat.eq_of_beq_eq_true hbit
      have hdiv : 2 * (rem / 2) + 1 = rem := by
        have := Nat.div_add_mod rem 2
        omega
      have hacc' : Rel (a + d) (mul W acc base) := hmul a d acc base ha hd
      have hrem' :
          (cePowStep mul W steps (mul W acc base) (mul W base base) (rem / 2)).2 = 0 := by
        simpa [hbit] using hrem
      have hres :=
        ih (a + d) (d + d) (mul W acc base) (mul W base base) (rem / 2) hacc' hbase' hrem'
      have heq : a + d + (d + d) * (rem / 2) = a + d * rem := by
        calc a + d + (d + d) * (rem / 2)
            = a + d * (2 * (rem / 2) + 1) := by ring
          _ = a + d * rem := by rw [hdiv]
      simpa [hbit, heq] using hres

/-- Boolean kernel certificate for `2 ^ a1 < 3 ^ b1` via `P`-bit fixed-point arithmetic. -/
def ceCheckPow2LtPow3 (P steps a1 b1 : ℕ) : Bool :=
  let W := 2 ^ P
  let half := 2 ^ (P - 1)
  let res := cePowStep ceMulLo W steps (W, 0) (3 * half, 1) b1
  let m := res.1.1
  let s := res.1.2
  let rem := res.2
  Nat.ble 1 P && Nat.beq rem 0 && Nat.ble s (a1 + P) && Nat.blt (2 ^ (a1 + P - s)) m

lemma ceCheckPow2LtPow3_sound (P steps a1 b1 : ℕ)
    (h : ceCheckPow2LtPow3 P steps a1 b1 = true) : 2 ^ a1 < 3 ^ b1 := by
  unfold ceCheckPow2LtPow3 at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hP, hrem⟩, hs⟩, hlt⟩ := h
  have hP' : 1 ≤ P := Nat.le_of_ble_eq_true hP
  have hrem' : (cePowStep ceMulLo (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b1).2 = 0 :=
    Nat.eq_of_beq_eq_true hrem
  have hs' : (cePowStep ceMulLo (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b1).1.2 ≤ a1 + P :=
    Nat.le_of_ble_eq_true hs
  have hlt' :
      2 ^ (a1 + P - (cePowStep ceMulLo (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b1).1.2) <
        (cePowStep ceMulLo (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b1).1.1 := by
    simpa [Nat.blt_eq] using hlt
  have hhalf : 2 ^ (P - 1) * 2 = 2 ^ P := by
    have e1 : P - 1 + 1 = P := Nat.sub_add_cancel hP'
    calc 2 ^ (P - 1) * 2 = 2 ^ (P - 1 + 1) := (pow_succ 2 (P - 1)).symm
      _ = 2 ^ P := by rw [e1]
  have hacc0 : (2 ^ P, 0).1 * 2 ^ (2 ^ P, 0).2 ≤ 3 ^ 0 * 2 ^ P := by simp
  have hbase0 : (3 * 2 ^ (P - 1), 1).1 * 2 ^ (3 * 2 ^ (P - 1), 1).2 ≤ 3 ^ 1 * 2 ^ P := by
    dsimp only
    exact le_of_eq (by
      calc (3 * 2 ^ (P - 1)) * 2 ^ 1
          = 3 * (2 ^ (P - 1) * 2) := by ring
        _ = 3 ^ 1 * 2 ^ P := by rw [hhalf, pow_one])
  have hpow :=
    cePowStep_sound ceMulLo (2 ^ P) (fun k x => x.1 * 2 ^ x.2 ≤ 3 ^ k * 2 ^ P)
      (ceMulLo_sound P) steps 0 1 (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b1 hacc0 hbase0 hrem'
  rw [zero_add, one_mul] at hpow
  set res := cePowStep ceMulLo (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b1
  have hchain : 2 ^ a1 * 2 ^ P < 3 ^ b1 * 2 ^ P := by
    calc 2 ^ a1 * 2 ^ P
        = 2 ^ (a1 + P) := (pow_add 2 a1 P).symm
      _ = 2 ^ (a1 + P - res.1.2 + res.1.2) := by rw [Nat.sub_add_cancel hs']
      _ = 2 ^ (a1 + P - res.1.2) * 2 ^ res.1.2 := pow_add 2 _ _
      _ < res.1.1 * 2 ^ res.1.2 := Nat.mul_lt_mul_of_pos_right hlt' (Nat.pow_pos (by decide))
      _ ≤ 3 ^ b1 * 2 ^ P := hpow
  exact Nat.lt_of_mul_lt_mul_right hchain

/-- Boolean kernel certificate for `r * b2 < M ∧ 3 ^ b2 * M < 2 ^ a2 * (M - r * b2)`. -/
def ceCheckBernoulliGapR (P steps M r a2 b2 : ℕ) : Bool :=
  let W := 2 ^ P
  let half := 2 ^ (P - 1)
  let res := cePowStep ceMulHi W steps (W, 0) (3 * half, 1) b2
  let hi := res.1.1
  let s := res.1.2
  let rem := res.2
  Nat.ble 1 P && Nat.beq rem 0 && Nat.blt (r * b2) M && Nat.ble s (a2 + P) &&
    Nat.blt (hi * M) ((M - r * b2) * 2 ^ (a2 + P - s))

lemma ceCheckBernoulliGapR_sound (P steps M r a2 b2 : ℕ)
    (h : ceCheckBernoulliGapR P steps M r a2 b2 = true) :
    r * b2 < M ∧ 3 ^ b2 * M < 2 ^ a2 * (M - r * b2) := by
  unfold ceCheckBernoulliGapR at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hP, hrem⟩, hb2⟩, hs⟩, hlt⟩ := h
  have hP' : 1 ≤ P := Nat.le_of_ble_eq_true hP
  have hrem' : (cePowStep ceMulHi (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b2).2 = 0 :=
    Nat.eq_of_beq_eq_true hrem
  have hb2' : r * b2 < M := by simpa [Nat.blt_eq] using hb2
  have hs' : (cePowStep ceMulHi (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b2).1.2 ≤ a2 + P :=
    Nat.le_of_ble_eq_true hs
  have hlt' :
      (cePowStep ceMulHi (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b2).1.1 * M <
        (M - r * b2) *
          2 ^ (a2 + P - (cePowStep ceMulHi (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b2).1.2) := by
    simpa [Nat.blt_eq] using hlt
  have hhalf : 2 ^ (P - 1) * 2 = 2 ^ P := by
    have e1 : P - 1 + 1 = P := Nat.sub_add_cancel hP'
    calc 2 ^ (P - 1) * 2 = 2 ^ (P - 1 + 1) := (pow_succ 2 (P - 1)).symm
      _ = 2 ^ P := by rw [e1]
  have hacc0 : 3 ^ 0 * 2 ^ P ≤ (2 ^ P, 0).1 * 2 ^ (2 ^ P, 0).2 := by simp
  have hbase0 : 3 ^ 1 * 2 ^ P ≤ (3 * 2 ^ (P - 1), 1).1 * 2 ^ (3 * 2 ^ (P - 1), 1).2 := by
    dsimp only
    exact le_of_eq (by
      calc 3 ^ 1 * 2 ^ P
          = 3 * (2 ^ (P - 1) * 2) := by rw [hhalf, pow_one]
        _ = (3 * 2 ^ (P - 1)) * 2 ^ 1 := by ring)
  have hpow :=
    cePowStep_sound ceMulHi (2 ^ P) (fun k x => 3 ^ k * 2 ^ P ≤ x.1 * 2 ^ x.2)
      (ceMulHi_sound P) steps 0 1 (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b2 hacc0 hbase0 hrem'
  rw [zero_add, one_mul] at hpow
  set res := cePowStep ceMulHi (2 ^ P) steps (2 ^ P, 0) (3 * 2 ^ (P - 1), 1) b2
  refine ⟨hb2', ?_⟩
  have hchain : (3 ^ b2 * M) * 2 ^ P < (2 ^ a2 * (M - r * b2)) * 2 ^ P := by
    calc (3 ^ b2 * M) * 2 ^ P
        = (3 ^ b2 * 2 ^ P) * M := by ring
      _ ≤ (res.1.1 * 2 ^ res.1.2) * M := Nat.mul_le_mul_right _ hpow
      _ = (res.1.1 * M) * 2 ^ res.1.2 := by ring
      _ < ((M - r * b2) * 2 ^ (a2 + P - res.1.2)) * 2 ^ res.1.2 :=
          Nat.mul_lt_mul_of_pos_right hlt' (Nat.pow_pos (by decide))
      _ = (M - r * b2) * (2 ^ (a2 + P - res.1.2) * 2 ^ res.1.2) := by ring
      _ = (M - r * b2) * 2 ^ (a2 + P) := by
          rw [← pow_add, Nat.sub_add_cancel hs']
      _ = (2 ^ a2 * (M - r * b2)) * 2 ^ P := by rw [pow_add]; ring
  exact Nat.lt_of_mul_lt_mul_right hchain

lemma ceCheckBernoulliGap1_sound (P steps N a2 b2 : ℕ)
    (h : ceCheckBernoulliGapR P steps (3 * N) 1 a2 b2 = true) :
    b2 < 3 * N ∧ 3 ^ b2 * (3 * N) < 2 ^ a2 * (3 * N - b2) := by
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGapR_sound P steps (3 * N) 1 a2 b2 h
  rw [one_mul] at hb2 hgap
  exact ⟨hb2, hgap⟩

attribute [irreducible] cePowStep ceCheckPow2LtPow3 ceCheckBernoulliGapR

/- ### Part 4: Concrete kernel certificates and conditional cycle bounds -/

/- #### 4.1 Verification range `N = 2 ^ 24`: `31733 ≤ p` (plain) and `33452 ≤ p` (paired) -/

private theorem ceCert_low_24 : ceCheckPow2LtPow3 128 20 1054 665 = true := by decide +kernel
private theorem ceCert_gap_24 : ceCheckBernoulliGapR 128 20 (3 * 2 ^ 24) 1 18403 11611 = true := by
  decide +kernel
private theorem ceCert_farey_24 : 18403 * 665 = 1054 * 11611 + 1 := by decide +kernel
private theorem ceCert_sum_24 : 1054 + 18403 + 665 + 11611 = 31733 := by decide +kernel

private theorem ceCert_gap_24_paired :
    ceCheckBernoulliGapR 128 20 (18 * 2 ^ 24) 5 19457 12276 = true := by decide +kernel
private theorem ceCert_farey_24_paired : 19457 * 665 = 1054 * 12276 + 1 := by decide +kernel
private theorem ceCert_sum_24_paired : 1054 + 19457 + 665 + 12276 = 33452 := by decide +kernel
private theorem ceCert_N24_ge3 : 3 ≤ 2 ^ 24 := by decide +kernel

/-- Plain convergent conditional bound for `N = 2 ^ 24`: matches the brute-force optimum `31733`. -/
theorem ce_cycle_length_24_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 24 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    31733 ≤ p := by
  have hlow := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low_24
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGap1_sound _ _ _ _ _ ceCert_gap_24
  have h := ce_cycle_length_of_convergents (2 ^ 24) 1054 665 18403 11611
    hver hlow ceCert_farey_24 hb2 hgap n p hn hp hcyc hnt
  rwa [ceCert_sum_24] at h

/-- Paired-step convergent conditional bound for `N = 2 ^ 24`: yields `33452 ≤ p`, improving
on the plain optimum `31733` by `1719`. -/
theorem ce_cycle_length_24_paired_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 24 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    33452 ≤ p := by
  have hlow := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low_24
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGapR_sound _ _ _ _ _ _ ceCert_gap_24_paired
  have h := ce_cycle_length_of_convergents_paired (2 ^ 24) 1054 665 19457 12276 ceCert_N24_ge3
    hver hlow ceCert_farey_24_paired hb2 hgap n p hn hp hcyc hnt
  rwa [ceCert_sum_24_paired] at h

/- #### 4.2 Eliahou (1993), `N = 2 ^ 40`: `27869189 ≤ p` and three-term linear form -/

private theorem ceCert_low_40 : ceCheckPow2LtPow3 128 25 16785921 10590737 = true := by
  decide +kernel
private theorem ceCert_gap_40 :
    ceCheckBernoulliGapR 128 25 (3 * 2 ^ 40) 1 301994 190537 = true := by
  decide +kernel
private theorem ceCert_farey_40 : 301994 * 10590737 = 16785921 * 190537 + 1 := by decide +kernel
private theorem ceCert_sum_40 : 16785921 + 301994 + 10590737 + 190537 = 27869189 := by
  decide +kernel
private theorem ceCert_low3_40 : ceCheckPow2LtPow3 128 26 85137581 53715833 = true := by
  decide +kernel
private theorem ceCert_a3_40 : (4 + 1) * 16785921 + 4 * 301994 = 85137581 := by decide +kernel
private theorem ceCert_b3_40 : (4 + 1) * 10590737 + 4 * 190537 = 53715833 := by decide +kernel
private theorem ceCert_c1_40 : 301994 + 190537 = 492531 := by decide +kernel
private theorem ceCert_c3_40 :
    (4 + 1) * (16785921 + 10590737) + 4 * (301994 + 190537) = 138853414 := by decide +kernel

/-- Eliahou (1993): assuming convergence below `2 ^ 40`, every nontrivial `collatzStep` cycle
has length at least `27869189` (`17087915` halvings and `10781274` tripling steps). -/
theorem ce_cycle_length_40_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 40 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    27869189 ≤ p := by
  have hlow := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low_40
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGap1_sound _ _ _ _ _ ceCert_gap_40
  have h := ce_cycle_length_of_convergents (2 ^ 40) 16785921 10590737 301994 190537
    hver hlow ceCert_farey_40 hb2 hgap n p hn hp hcyc hnt
  rwa [ceCert_sum_40] at h

/-- Eliahou (1993) Theorem 2.1: assuming convergence below `2 ^ 40`, every nontrivial `collatzStep`
cycle length has the form `492531 * a + 27869189 * b + 138853414 * c` with `1 ≤ b` and `a * c = 0`
(the unaccelerated counterpart of `301994 * a + 17087915 * b + 85137581 * c`). -/
theorem ce_cycle_length_form_40_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 40 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    ∃ a b c : ℕ, 1 ≤ b ∧ a * c = 0 ∧ p = 492531 * a + 27869189 * b + 138853414 * c := by
  have hlow := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low_40
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGap1_sound _ _ _ _ _ ceCert_gap_40
  have hlow3' := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low3_40
  have hlow3 : 2 ^ ((4 + 1) * 16785921 + 4 * 301994) < 3 ^ ((4 + 1) * 10590737 + 4 * 190537) := by
    rw [ceCert_a3_40, ceCert_b3_40]
    exact hlow3'
  have h := ce_cycle_length_form_of_convergents (2 ^ 40) 16785921 10590737 301994 190537 4
    hver hlow ceCert_farey_40 hb2 hgap hlow3 n p hn hp hcyc hnt
  rwa [ceCert_c1_40, ceCert_sum_40, ceCert_c3_40] at h

/- #### 4.3 Hercher (2023) / Barina (2020, 2025), `N = 2 ^ 68` and `2 ^ 71`: `186265759595 ≤ p` -/

private theorem ceCert_low_68 : ceCheckPow2LtPow3 128 37 103768467013 65470613321 = true := by
  decide +kernel
private theorem ceCert_gap_68 :
    ceCheckBernoulliGapR 128 37 (3 * 2 ^ 68) 1 10439860591 6586818670 = true := by
  decide +kernel
private theorem ceCert_farey_68 :
    10439860591 * 65470613321 = 103768467013 * 6586818670 + 1 := by decide +kernel
private theorem ceCert_sum_68 :
    103768467013 + 10439860591 + 65470613321 + 6586818670 = 186265759595 := by decide +kernel

/-- Assuming convergence below `2 ^ 68`, every nontrivial `collatzStep` cycle has length at least
`186265759595` (`114208327604` halvings and `72057431991` tripling steps). -/
theorem ce_cycle_length_68_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ p := by
  have hlow := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low_68
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGap1_sound _ _ _ _ _ ceCert_gap_68
  have h := ce_cycle_length_of_convergents (2 ^ 68) 103768467013 65470613321 10439860591 6586818670
    hver hlow ceCert_farey_68 hb2 hgap n p hn hp hcyc hnt
  rwa [ceCert_sum_68] at h

/-- Assuming convergence below `2 ^ 71` (Barina 2025 verification record), every nontrivial
`collatzStep` cycle has length at least `186265759595`. -/
theorem ce_cycle_length_71_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 71 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ p := by
  have hpow : 2 ^ 68 ≤ 2 ^ 71 := Nat.pow_le_pow_right (by decide) (by decide)
  exact ce_cycle_length_68_cond (fun k hk hlt => hver k hk (lt_of_lt_of_le hlt hpow))
    n p hn hp hcyc hnt

/- #### 4.4 Next Stern-Brocot threshold, `N = 2 ^ 72`: `355504839929 ≤ p` -/

private theorem ceCert_gap_72 :
    ceCheckBernoulliGapR 128 38 (3 * 2 ^ 72) 1 114208327604 72057431991 = true := by
  decide +kernel
private theorem ceCert_farey_72 :
    114208327604 * 65470613321 = 103768467013 * 72057431991 + 1 := by decide +kernel
private theorem ceCert_sum_72 :
    103768467013 + 114208327604 + 65470613321 + 72057431991 = 355504839929 := by decide +kernel

/-- Assuming convergence below `2 ^ 72`, every nontrivial `collatzStep` cycle has length at least
`355504839929` (`217976794617` halvings and `137528045312` tripling steps). -/
theorem ce_cycle_length_72_cond
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 72 → ∃ m, collatzStep^[m] n = 1)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    355504839929 ≤ p := by
  have hlow := ceCheckPow2LtPow3_sound _ _ _ _ ceCert_low_68
  have ⟨hb2, hgap⟩ := ceCheckBernoulliGap1_sound _ _ _ _ _ ceCert_gap_72
  have h :=
    ce_cycle_length_of_convergents (2 ^ 72) 103768467013 65470613321 114208327604 72057431991
      hver hlow ceCert_farey_72 hb2 hgap n p hn hp hcyc hnt
  rwa [ceCert_sum_72] at h

end OpenProofs.Lib.CollatzEliahou
