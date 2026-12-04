import FormalConjectures.OEIS.«248802»

/-!
# `OeisA248802.a_fifty_eight_mul_add_twenty_six_eq`

Upstream: `OeisA248802.a_fifty_eight_mul_add_twenty_six_eq` (category research solved), `FormalConjectures/OEIS/248802.lean` line 88.
Proof idea: Let `N = 2 ^ (2 ^ (58 * n + 26) + 2) + 3`. Since `2 ^ 233 ≡ 1 [MOD 1399]` and
`2 ^ 58 ≡ 1 [MOD 233]`, the exponent `2 ^ (58 * n + 26)` is always congruent to `2 ^ 26 ≡ 204 [MOD 233]`,
which gives `N ≡ 2 ^ 204 * 4 + 3 ≡ 349 * 4 + 3 = 1399 ≡ 0 [MOD 1399]`, so `1399 ∣ N` and hence
`N.minFac ≤ 1399`. Clearly `2 ∤ N` since `N` is odd. For any odd prime `p < 1399`, picking a divisor
`q ∣ (p - 1)` with `m = (p - 1) / q`, Fermat's little theorem implies `(2 ^ m) ^ q ≡ 1 [MOD p]`, so
any solution to `p ∣ N` forces `(2 ^ m) ^ (2 ^ (58 * n + 26) % q) * (2 ^ m) ^ 2 ≡ (p - 3) ^ m [MOD p]`.
The exponent `2 ^ (58 * n + 26) % q` is purely periodic in `n` with a small period `T`.
Checking all residues modulo `T` via binary modular exponentiation shows that every odd prime
`p < 1399` other than `67`, `271`, and `523` never divides `N`, while `67 ∣ N` forces `n % 5 = 2`
(covered by `CoveredByC1`), `271 ∣ N` forces `n % 18 = 11` (covered by `CoveredByC1` or `CoveredByC2`),
and `523 ∣ N` forces `n % 42 = 26` (covered by `CoveredByC1` or `CoveredByC3`). Thus `N.minFac = 1399`.
-/

open OeisA248802

namespace OpenProofs.OeisA248802

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec
    (fun _ _ acc m => acc % m)
    (fun _ ih b e acc m =>
      ih ((b * b) % m) (e / 2) (if e % 2 == 0 then acc else (acc * b) % m) m)

private def powMod (k b e m : ℕ) : ℕ :=
  powModAux k b e 1 m

private lemma powModAux_eq (k : ℕ) :
    ∀ b e acc m : ℕ, e < 2 ^ k → powModAux k b e acc m = (acc * b ^ e) % m := by
  induction k with
  | zero =>
    intro b e acc m he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ k ih =>
    intro b e acc m he
    have hhalf : e / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    change powModAux k ((b * b) % m) (e / 2)
      (if (e % 2 == 0) = true then acc else (acc * b) % m) m = (acc * b ^ e) % m
    rw [ih _ _ _ _ hhalf]
    have hsq : ((b * b) % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
      (Nat.mod_modEq (b * b) m).pow (e / 2)
    have hsq' : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      rw [← pow_two, ← pow_mul]
    rw [hsq'] at hsq
    by_cases hpar : e % 2 = 0
    · simp only [hpar, beq_self_eq_true, ↓reduceIte]
      have hexp : 2 * (e / 2) = e := by omega
      rw [hexp] at hsq
      exact hsq.mul_left acc
    · have hpar1 : e % 2 = 1 := by omega
      simp only [hpar1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have h1 : (acc * b) % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
      have h2 : (acc * b) % m * ((b * b) % m) ^ (e / 2) ≡
          (acc * b) * b ^ (2 * (e / 2)) [MOD m] := h1.mul hsq
      have hexp : (acc * b) * b ^ (2 * (e / 2)) = acc * b ^ e := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega
      rwa [hexp] at h2

private lemma powMod_eq (k b e m : ℕ) (he : e < 2 ^ k) :
    powMod k b e m = b ^ e % m := by
  simpa [powMod] using powModAux_eq k b e 1 m he

private lemma pow_modEq_mod {p q g : ℕ} (hq : g ^ q ≡ 1 [MOD p]) (e : ℕ) :
    g ^ e ≡ g ^ (e % q) [MOD p] := by
  conv_lhs => rw [← Nat.div_add_mod e q, pow_add, pow_mul]
  have h := (hq.pow (e / q)).mul_right (g ^ (e % q))
  rwa [one_pow, one_mul] at h

private lemma pow_add_two_pow (E m : ℕ) :
    (2 ^ (E + 2)) ^ m = (2 ^ m) ^ E * (2 ^ m * 2 ^ m) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact congrArg (2 ^ ·) (by ring)

private lemma two_pow_linear_periodic {q a s T : ℕ}
    (hper : 2 ^ s * 2 ^ (a * T) ≡ 2 ^ s [MOD q]) (r k : ℕ) :
    2 ^ (a * (T * k + r) + s) ≡ 2 ^ (a * r + s) [MOD q] := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    calc
      2 ^ (a * (T * (k + 1) + r) + s)
          = 2 ^ (a * (T * k + r)) * (2 ^ s * 2 ^ (a * T)) := by
              rw [← pow_add, ← pow_add]
              exact congrArg (2 ^ ·) (by ring)
      _ ≡ 2 ^ (a * (T * k + r)) * 2 ^ s [MOD q] := hper.mul_left _
      _ = 2 ^ (a * (T * k + r) + s) := (pow_add 2 _ _).symm
      _ ≡ 2 ^ (a * r + s) [MOD q] := ih

private def iterCheckAux (p q g c rhs step skip : ℕ) : ℕ → ℕ → Bool → ℕ → Bool × ℕ :=
  Nat.rec
    (fun _ ok x => (ok, x))
    (fun _ ih r ok x =>
      let ok' := ok && (r == skip || ((powMod 10 g x p * c) % p != rhs))
      ih (r + 1) ok' ((x * step) % q))

private lemma iterCheckAux_zero (p q g c rhs step skip r : ℕ) (ok : Bool) (x : ℕ) :
    iterCheckAux p q g c rhs step skip 0 r ok x = (ok, x) := rfl

private lemma iterCheckAux_succ (p q g c rhs step skip k r : ℕ) (ok : Bool) (x : ℕ) :
    iterCheckAux p q g c rhs step skip (k + 1) r ok x =
      iterCheckAux p q g c rhs step skip k (r + 1)
        (ok && (r == skip || ((powMod 10 g x p * c) % p != rhs))) ((x * step) % q) := rfl

private lemma iterCheckAux_spec (p q g c rhs step skip : ℕ)
    (hq : q < 1024) (hq0 : 0 < q) (hstep : step = 2 ^ 58 % q) :
    ∀ k r : ℕ, ∀ ok : Bool, ∀ x : ℕ, x = 2 ^ (58 * r + 26) % q →
      (iterCheckAux p q g c rhs step skip k r ok x).2 = 2 ^ (58 * (r + k) + 26) % q ∧
      ((iterCheckAux p q g c rhs step skip k r ok x).1 = true →
        ok = true ∧
        ∀ j : ℕ, r ≤ j → j < r + k → j ≠ skip →
          (g ^ (2 ^ (58 * j + 26) % q) * c) % p ≠ rhs) := by
  intro k
  induction k with
  | zero =>
    intro r ok x hx
    rw [iterCheckAux_zero]
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_zero] using hx
    · intro hok
      exact ⟨hok, fun j h1 h2 _ => by omega⟩
  | succ k ih =>
    intro r ok x hx
    rw [iterCheckAux_succ]
    have hx' : (x * step) % q = 2 ^ (58 * (r + 1) + 26) % q := by
      rw [hx, hstep]
      have h1 : (2 ^ (58 * r + 26) % q) * (2 ^ 58 % q) ≡
          2 ^ (58 * r + 26) * 2 ^ 58 [MOD q] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : 2 ^ (58 * r + 26) * 2 ^ 58 = 2 ^ (58 * (r + 1) + 26) := by
        rw [← pow_add]
        exact congrArg (2 ^ ·) (by ring)
      rw [h2] at h1
      exact h1
    have hrec := ih (r + 1)
      (ok && (r == skip || ((powMod 10 g x p * c) % p != rhs)))
      ((x * step) % q) hx'
    refine ⟨?_, ?_⟩
    · rw [hrec.1]
      exact congrArg (fun t => 2 ^ (58 * t + 26) % q) (by omega)
    · intro hres
      rcases hrec.2 hres with ⟨hok', htail⟩
      rw [Bool.and_eq_true] at hok'
      refine ⟨hok'.1, fun j hj1 hj2 hjne => ?_⟩
      by_cases hjr : j = r
      · subst hjr
        have hbeq : (j == skip) = false := beq_false_of_ne hjne
        have hcur := hok'.2
        rw [hbeq, Bool.false_or, bne_iff_ne] at hcur
        have hxlt : x < 2 ^ 10 := by
          rw [hx]
          have := Nat.mod_lt (2 ^ (58 * j + 26)) hq0
          omega
        rw [powMod_eq 10 g x p hxlt, hx] at hcur
        have hmul : ((g ^ (2 ^ (58 * j + 26) % q) % p) * c) % p =
            (g ^ (2 ^ (58 * j + 26) % q) * c) % p :=
          (Nat.mod_modEq _ p).mul_right c
        rwa [hmul] at hcur
      · exact htail j (by omega) (by omega) hjne

private def checkWitnessLoop (p q T skip : ℕ) : Bool :=
  let m := (p - 1) / q
  let g := powMod 11 2 m p
  let c := (g * g) % p
  let rhs := powMod 11 (p - 3) m p
  let x0 := powMod 6 2 26 q
  let step := powMod 6 2 58 q
  match iterCheckAux p q g c rhs step skip T 0 true x0 with
  | (ok, xEnd) => ok && (xEnd == x0)

private def checkWitness (p q T skip : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p < 1399) && decide (0 < q) && decide (q < 1024) &&
    decide (0 < T) && ((p - 1) % q == 0) && checkWitnessLoop p q T skip

private lemma checkWitnessLoop_unpack {p q T skip : ℕ}
    (hloop : checkWitnessLoop p q T skip = true) :
    let m := (p - 1) / q
    let g := powMod 11 2 m p
    let c := (g * g) % p
    let rhs := powMod 11 (p - 3) m p
    let x0 := powMod 6 2 26 q
    let step := powMod 6 2 58 q
    (iterCheckAux p q g c rhs step skip T 0 true x0).1 = true ∧
      (iterCheckAux p q g c rhs step skip T 0 true x0).2 = x0 := by
  dsimp only [checkWitnessLoop] at hloop ⊢
  cases hres : iterCheckAux p q (powMod 11 2 ((p - 1) / q) p)
      ((powMod 11 2 ((p - 1) / q) p * powMod 11 2 ((p - 1) / q) p) % p)
      (powMod 11 (p - 3) ((p - 1) / q) p)
      (powMod 6 2 58 q) skip T 0 true (powMod 6 2 26 q) with
  | mk ok xEnd =>
    rw [hres] at hloop
    simpa only [Bool.and_eq_true, beq_iff_eq] using hloop

private lemma not_dvd_of_witness {p q T skip : ℕ}
    (hp : p.Prime)
    (hcheck : checkWitness p q T skip = true)
    (n : ℕ) (hskip : n % T ≠ skip) :
    ¬ p ∣ (2 ^ (2 ^ (58 * n + 26) + 2) + 3) := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨hp3, hp1399⟩, hq0⟩, hq1024⟩, hT0⟩, hqdvd⟩, hloop⟩
  have hmatch' := checkWitnessLoop_unpack hloop
  dsimp only at hmatch'
  generalize hm_def : (p - 1) / q = m at hmatch'
  generalize hg_def : powMod 11 2 m p = g at hmatch'
  generalize hc_def : (g * g) % p = c at hmatch'
  generalize hrhs_def : powMod 11 (p - 3) m p = rhs at hmatch'
  generalize hx0_def : powMod 6 2 26 q = x0 at hmatch'
  generalize hstep_def : powMod 6 2 58 q = step at hmatch'
  have hm_lt : m < 2 ^ 11 := by
    have : (p - 1) / q ≤ p - 1 := Nat.div_le_self (p - 1) q
    omega
  have hmq : m * q = p - 1 := by
    rw [← hm_def]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hqdvd)
  have hg : g = 2 ^ m % p := by
    rw [← hg_def]
    exact powMod_eq 11 2 m p hm_lt
  have hrhs : rhs = (p - 3) ^ m % p := by
    rw [← hrhs_def]
    exact powMod_eq 11 (p - 3) m p hm_lt
  have hx0 : x0 = 2 ^ 26 % q := by
    rw [← hx0_def]
    exact powMod_eq 6 2 26 q (by decide)
  have hstep : step = 2 ^ 58 % q := by
    rw [← hstep_def]
    exact powMod_eq 6 2 58 q (by decide)
  have hspec := iterCheckAux_spec p q g c rhs step skip hq1024 hq0 hstep T 0 true x0
    (by simpa only [Nat.mul_zero, Nat.zero_add] using hx0)
  have hper_eq : 2 ^ (58 * T + 26) % q = 2 ^ 26 % q := by
    have h1 := hspec.1
    rw [Nat.zero_add, hmatch'.2, hx0] at h1
    exact h1.symm
  have hper : 2 ^ 26 * 2 ^ (58 * T) ≡ 2 ^ 26 [MOD q] := by
    change (2 ^ 26 * 2 ^ (58 * T)) % q = 2 ^ 26 % q
    rw [← pow_add, add_comm]
    exact hper_eq
  have hn_mod : 2 ^ (58 * n + 26) ≡ 2 ^ (58 * (n % T) + 26) [MOD q] := by
    have hdiv := two_pow_linear_periodic (a := 58) (s := 26) hper (n % T) (n / T)
    rwa [Nat.div_add_mod] at hdiv
  have havoid := (hspec.2 hmatch'.1).2 (n % T) (Nat.zero_le _)
    (by simpa only [Nat.zero_add] using Nat.mod_lt n hT0) hskip
  have hg_mod : g ≡ 2 ^ m [MOD p] := by
    rw [hg]
    exact Nat.mod_modEq (2 ^ m) p
  have hcop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hflt : 2 ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hgq : g ^ q ≡ 1 [MOD p] := by
    calc
      g ^ q ≡ (2 ^ m) ^ q [MOD p] := hg_mod.pow q
      _ = 2 ^ (m * q) := (pow_mul 2 m q).symm
      _ = 2 ^ (p - 1) := by rw [hmq]
      _ ≡ 1 [MOD p] := hflt
  intro hdvd
  generalize hE : 2 ^ (58 * n + 26) = E at hdvd hn_mod
  have hsum0 : 2 ^ (E + 2) + 3 ≡ 0 [MOD p] := by
    change (2 ^ (E + 2) + 3) % p = 0 % p
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mod]
  have h2E : 2 ^ (E + 2) ≡ p - 3 [MOD p] := by
    calc
      2 ^ (E + 2) ≡ 2 ^ (E + 2) + p [MOD p] := by
        change 2 ^ (E + 2) % p = (2 ^ (E + 2) + p) % p
        rw [Nat.add_mod_right]
      _ = (2 ^ (E + 2) + 3) + (p - 3) := by omega
      _ ≡ 0 + (p - 3) [MOD p] := hsum0.add_right (p - 3)
      _ = p - 3 := Nat.zero_add (p - 3)
  have h2Em : (2 ^ (E + 2)) ^ m ≡ (p - 3) ^ m [MOD p] := h2E.pow m
  have hc_mod : c ≡ g * g [MOD p] := by
    rw [← hc_def]
    exact Nat.mod_modEq (g * g) p
  have hfinal : g ^ (E % q) * c ≡ (p - 3) ^ m [MOD p] := by
    calc
      g ^ (E % q) * c
          ≡ g ^ E * (g * g) [MOD p] := (pow_modEq_mod hgq E).symm.mul hc_mod
      _ ≡ (2 ^ m) ^ E * (2 ^ m * 2 ^ m) [MOD p] := (hg_mod.pow E).mul (hg_mod.mul hg_mod)
      _ = (2 ^ (E + 2)) ^ m := (pow_add_two_pow E m).symm
      _ ≡ (p - 3) ^ m [MOD p] := h2Em
  have hfinal_eq : (g ^ (E % q) * c) % p = rhs := by
    rw [hrhs]
    exact hfinal
  have hEq : E % q = 2 ^ (58 * (n % T) + 26) % q := hn_mod
  rw [hEq] at hfinal_eq
  exact havoid hfinal_eq

private lemma not_dvd_of_witness_all {p q T : ℕ}
    (hp : p.Prime)
    (hcheck : checkWitness p q T T = true)
    (n : ℕ) :
    ¬ p ∣ (2 ^ (2 ^ (58 * n + 26) + 2) + 3) := by
  have hT0 : 0 < T := by
    simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck.1.1.2
  exact not_dvd_of_witness hp hcheck n (Nat.ne_of_lt (Nat.mod_lt n hT0))

private lemma dvd_1399 (n : ℕ) : 1399 ∣ (2 ^ (2 ^ (58 * n + 26) + 2) + 3) := by
  have h233 : 2 ^ 233 ≡ 1 [MOD 1399] := by
    have h := powMod_eq 11 2 233 1399 (by decide)
    have hv : powMod 11 2 233 1399 = 1 := by decide
    change 2 ^ 233 % 1399 = 1 % 1399
    rw [← h, hv]
  have h58 : 2 ^ 58 ≡ 1 [MOD 233] := by
    have h := powMod_eq 6 2 58 233 (by decide)
    have hv : powMod 6 2 58 233 = 1 := by decide
    change 2 ^ 58 % 233 = 1 % 233
    rw [← h, hv]
  have hexp : 2 ^ (58 * n + 26) ≡ 2 ^ 26 [MOD 233] := by
    rw [pow_add, pow_mul]
    have h := (h58.pow n).mul_right (2 ^ 26)
    rwa [one_pow, one_mul] at h
  have he0 : 2 ^ 26 % 233 = 204 := by
    rw [← powMod_eq 6 2 26 233 (by decide)]
    decide
  have hmod233 : 2 ^ (58 * n + 26) % 233 = 204 := Eq.trans hexp he0
  have h1 : 2 ^ (2 ^ (58 * n + 26)) ≡ 2 ^ 204 [MOD 1399] := by
    have h := pow_modEq_mod h233 (2 ^ (58 * n + 26))
    rwa [hmod233] at h
  have h204 : 2 ^ 204 % 1399 = 349 := by
    rw [← powMod_eq 11 2 204 1399 (by decide)]
    decide
  have h2 : 2 ^ (2 ^ (58 * n + 26) + 2) + 3 ≡ 349 * 4 + 3 [MOD 1399] := by
    have hsplit : 2 ^ (2 ^ (58 * n + 26) + 2) = 2 ^ (2 ^ (58 * n + 26)) * 4 := by
      rw [pow_add]
      norm_num
    rw [hsplit]
    have h1' : 2 ^ (2 ^ (58 * n + 26)) ≡ 349 [MOD 1399] := by
      change 2 ^ (2 ^ (58 * n + 26)) % 1399 = 349 % 1399
      have h1eq : 2 ^ (2 ^ (58 * n + 26)) % 1399 = 2 ^ 204 % 1399 := h1
      rw [h1eq, h204]
    exact (h1'.mul_right 4).add_right 3
  have hzero : (349 * 4 + 3) % 1399 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (Eq.trans h2 hzero)

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def hasSmallFactor (p : ℕ) : Bool :=
  smallPrimes.any (fun d => decide (d < p) && (p % d == 0))

private lemma hasSmallFactor_eq_false_of_prime {p : ℕ} (hp : p.Prime) :
    hasSmallFactor p = false := by
  rw [hasSmallFactor, List.any_eq_false]
  intro d hd
  have hd2 : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
  intro hlt hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def coverRange : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool :=
  Nat.rec (fun _ _ => true) fun _ ih hi ws =>
    let k := hi - 1
    if decide (k < 3) || (k == 67) || (k == 271) || (k == 523) || hasSmallFactor k then
      ih k ws
    else
      match ws with
      | [] => false
      | w :: ws' => (w.1 == k) && ih k ws'

private lemma coverRange_succ (len hi : ℕ) (ws : List (ℕ × ℕ × ℕ)) :
    coverRange (len + 1) hi ws =
      if decide (hi - 1 < 3) || (hi - 1 == 67) || (hi - 1 == 271) || (hi - 1 == 523) ||
          hasSmallFactor (hi - 1) then
        coverRange len (hi - 1) ws
      else
        match ws with
        | [] => false
        | w :: ws' => (w.1 == hi - 1) && coverRange len (hi - 1) ws' := rfl

private lemma coverRange_mem :
    ∀ len hi : ℕ, ∀ ws : List (ℕ × ℕ × ℕ), coverRange len hi ws = true →
      ∀ p : ℕ, hi - len ≤ p → p < hi → ¬ p < 3 → p ≠ 67 → p ≠ 271 → p ≠ 523 →
        hasSmallFactor p = false → ∃ w ∈ ws, w.1 = p := by
  intro len
  induction len with
  | zero =>
    intro hi ws _ p hlo hhi
    omega
  | succ len ih =>
    intro hi ws hcov p hlo hhi h3 h67 h271 h523 hfac
    rw [coverRange_succ] at hcov
    split at hcov
    · rename_i hcond
      have hne : p ≠ hi - 1 := by
        intro heq
        subst heq
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hfac, Bool.false_eq_true,
          or_false] at hcond
        omega
      exact ih (hi - 1) ws hcov p (by omega) (by omega) h3 h67 h271 h523 hfac
    · cases ws with
      | nil => simp at hcov
      | cons w ws' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcov
        by_cases hpk : p = hi - 1
        · exact ⟨w, List.mem_cons_self, hcov.1.trans hpk.symm⟩
        · rcases ih (hi - 1) ws' hcov.2 p (by omega) (by omega) h3 h67 h271 h523 hfac with
            ⟨w', hw'mem, hw'eq⟩
          exact ⟨w', List.mem_cons_of_mem w hw'mem, hw'eq⟩

private def witnessChunk1 : List (ℕ × ℕ × ℕ) :=
  [(1381, 3, 1), (1373, 2, 1), (1367, 2, 1), (1361, 2, 1), (1327, 3, 1), (1321, 5, 2),
   (1319, 2, 1), (1307, 2, 1), (1303, 7, 3), (1301, 2, 1), (1297, 3, 1), (1291, 3, 1),
   (1289, 2, 1), (1283, 2, 1), (1279, 3, 1), (1277, 2, 1), (1259, 2, 1), (1249, 4, 1),
   (1237, 3, 1), (1231, 3, 1), (1229, 2, 1), (1223, 2, 1), (1217, 2, 1), (1213, 3, 1),
   (1201, 3, 1), (1193, 2, 1), (1187, 2, 1), (1181, 2, 1), (1171, 3, 1), (1163, 2, 1)]

private def witnessChunk2 : List (ℕ × ℕ × ℕ) :=
  [(1153, 3, 1), (1151, 2, 1), (1129, 3, 1), (1123, 3, 1), (1117, 31, 5), (1109, 2, 1),
   (1103, 2, 1), (1097, 2, 1), (1093, 7, 3), (1091, 2, 1), (1087, 3, 1), (1069, 3, 1),
   (1063, 3, 1), (1061, 2, 1), (1051, 3, 1), (1049, 2, 1), (1039, 3, 1), (1033, 3, 1),
   (1031, 2, 1), (1021, 4, 1), (1019, 2, 1), (1013, 2, 1), (1009, 4, 1), (997, 4, 1),
   (991, 5, 2), (983, 2, 1), (977, 2, 1), (971, 2, 1), (967, 7, 3), (953, 2, 1)]

private def witnessChunk3 : List (ℕ × ℕ × ℕ) :=
  [(947, 2, 1), (941, 2, 1), (937, 3, 1), (929, 2, 1), (919, 9, 3), (911, 2, 1),
   (907, 3, 1), (887, 2, 1), (883, 3, 1), (881, 2, 1), (877, 3, 1), (863, 2, 1),
   (859, 3, 1), (857, 2, 1), (853, 4, 1), (839, 2, 1), (829, 3, 1), (827, 2, 1),
   (823, 3, 1), (821, 2, 1), (811, 3, 1), (809, 2, 1), (797, 2, 1)]

private def witnessChunk4 : List (ℕ × ℕ × ℕ) :=
  [(787, 131, 65)]

private def witnessChunk5 : List (ℕ × ℕ × ℕ) :=
  [(773, 2, 1), (769, 3, 1), (761, 2, 1), (757, 7, 3), (751, 3, 1), (743, 2, 1),
   (739, 3, 1), (733, 3, 1), (727, 11, 5), (719, 2, 1), (709, 3, 1), (701, 2, 1),
   (691, 3, 1), (683, 2, 1), (677, 2, 1), (673, 3, 1), (661, 4, 1), (659, 2, 1),
   (653, 2, 1), (647, 2, 1)]

private def witnessChunk6 : List (ℕ × ℕ × ℕ) :=
  [(643, 107, 53), (641, 2, 1), (631, 3, 1)]

private def witnessChunk7 : List (ℕ × ℕ × ℕ) :=
  [(619, 103, 51), (617, 2, 1), (613, 4, 1), (607, 3, 1), (601, 3, 1), (599, 2, 1),
   (593, 2, 1), (587, 2, 1), (577, 8, 1), (571, 3, 1), (569, 2, 1), (563, 2, 1),
   (557, 2, 1)]

private def witnessChunk8 : List (ℕ × ℕ × ℕ) :=
  [(547, 7, 3), (541, 3, 1), (521, 2, 1), (509, 2, 1), (503, 2, 1), (499, 83, 41),
   (491, 2, 1), (487, 3, 1), (479, 2, 1), (467, 2, 1), (463, 3, 1), (461, 2, 1),
   (457, 3, 1), (449, 2, 1), (443, 2, 1)]

private def witnessChunk9 : List (ℕ × ℕ × ℕ) :=
  [(439, 73, 9), (433, 3, 1), (431, 2, 1), (421, 3, 1), (419, 2, 1), (409, 3, 1),
   (401, 2, 1), (397, 3, 1), (389, 2, 1), (383, 2, 1), (379, 3, 1), (373, 3, 1),
   (367, 61, 30), (359, 2, 1), (353, 2, 1), (349, 3, 1), (347, 2, 1), (337, 3, 1),
   (331, 3, 1), (317, 2, 1), (313, 3, 1), (311, 2, 1), (307, 17, 4), (293, 2, 1),
   (283, 3, 1)]

private def witnessChunk10 : List (ℕ × ℕ × ℕ) :=
  [(281, 2, 1), (277, 3, 1), (269, 2, 1), (263, 2, 1), (257, 2, 1), (251, 2, 1),
   (241, 3, 1), (239, 2, 1), (233, 2, 1), (229, 3, 1), (227, 2, 1), (223, 3, 1),
   (211, 3, 1), (199, 3, 1), (197, 2, 1), (193, 32, 1), (191, 2, 1), (181, 3, 1),
   (179, 2, 1), (173, 2, 1), (167, 2, 1), (163, 3, 1), (157, 3, 1), (151, 5, 2),
   (149, 2, 1), (139, 3, 1), (137, 2, 1), (131, 2, 1), (127, 3, 1), (113, 2, 1)]

private def witnessChunk11 : List (ℕ × ℕ × ℕ) :=
  [(109, 3, 1), (107, 2, 1), (103, 17, 4), (101, 2, 1), (97, 3, 1), (89, 2, 1),
   (83, 2, 1), (79, 3, 1), (73, 4, 1), (71, 2, 1), (61, 4, 1), (59, 2, 1),
   (53, 2, 1), (47, 2, 1), (43, 3, 1), (41, 2, 1), (37, 3, 1), (31, 3, 1),
   (29, 2, 1), (23, 2, 1), (19, 3, 1), (17, 2, 1), (13, 3, 1), (11, 2, 1),
   (7, 3, 1), (5, 2, 1), (3, 1, 1)]

private lemma checkChunk1 : witnessChunk1.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk2 : witnessChunk2.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk3 : witnessChunk3.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk4 : witnessChunk4.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk5 : witnessChunk5.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk6 : witnessChunk6.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk7 : witnessChunk7.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk8 : witnessChunk8.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk9 : witnessChunk9.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk10 : witnessChunk10.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide
private lemma checkChunk11 : witnessChunk11.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true := by decide

private lemma cover_r1 : coverRange 236 1399 witnessChunk1 = true := by decide
private lemma cover_r2 : coverRange 210 1163 witnessChunk2 = true := by decide
private lemma cover_r3 : coverRange 166 953 (witnessChunk3 ++ witnessChunk4) = true := by decide
private lemma cover_r4 : coverRange 230 787 (witnessChunk5 ++ witnessChunk6 ++ witnessChunk7) = true := by decide
private lemma cover_r5 : coverRange 274 557 (witnessChunk8 ++ witnessChunk9) = true := by decide
private lemma cover_r6 : coverRange 283 283 (witnessChunk10 ++ witnessChunk11) = true := by decide

private lemma check_67 : checkWitness 67 11 5 2 = true := by decide
private lemma check_271 : checkWitness 271 135 18 11 = true := by decide
private lemma check_523 : checkWitness 523 261 42 26 = true := by decide

private lemma not_dvd_of_coverRange {len hi p n : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (hp : p.Prime)
    (hcov : coverRange len hi ws = true)
    (hall : ws.all (fun w => checkWitness w.1 w.2.1 w.2.2 w.2.2) = true)
    (hlo : hi - len ≤ p) (hhi : p < hi)
    (h3 : ¬ p < 3) (h67 : p ≠ 67) (h271 : p ≠ 271) (h523 : p ≠ 523) :
    ¬ p ∣ (2 ^ (2 ^ (58 * n + 26) + 2) + 3) := by
  have hfac : hasSmallFactor p = false := hasSmallFactor_eq_false_of_prime hp
  rcases coverRange_mem len hi ws hcov p hlo hhi h3 h67 h271 h523 hfac with ⟨w, hwmem, hweq⟩
  have hwcheck : checkWitness w.1 w.2.1 w.2.2 w.2.2 = true :=
    List.all_eq_true.mp hall w hwmem
  rw [hweq] at hwcheck
  exact not_dvd_of_witness_all hp hwcheck n

private lemma not_dvd_of_prime_lt_1399 {p n : ℕ}
    (hp : p.Prime) (hlt : p < 1399)
    (h1 : ¬CoveredByC1 (58 * n + 26))
    (h2 : ¬CoveredByC2 (58 * n + 26))
    (h3 : ¬CoveredByC3 (58 * n + 26)) :
    ¬ p ∣ (2 ^ (2 ^ (58 * n + 26) + 2) + 3) := by
  by_cases hp2 : p = 2
  · subst hp2
    intro hdvd
    have heven : 2 ∣ 2 ^ (2 ^ (58 * n + 26) + 2) :=
      ⟨2 ^ (2 ^ (58 * n + 26) + 1), by rw [← pow_succ']⟩
    have h3dvd : 2 ∣ 3 := (Nat.dvd_add_right heven).mp hdvd
    revert h3dvd
    decide
  by_cases hp67 : p = 67
  · subst hp67
    have hn5 : n % 5 ≠ 2 := by
      intro hmod
      exact h1 ⟨29 * (n / 5) + 14, by omega⟩
    exact not_dvd_of_witness hp check_67 n hn5
  by_cases hp271 : p = 271
  · subst hp271
    have hn18 : n % 18 ≠ 11 := by
      intro hmod
      set m := 29 * (n / 18) + 18
      by_cases hm5 : m % 5 = 1
      · exact h1 ⟨18 * (m / 5) + 5, by omega⟩
      · exact h2 ⟨m, by omega, hm5⟩
    exact not_dvd_of_witness hp check_271 n hn18
  by_cases hp523 : p = 523
  · subst hp523
    have hn42 : n % 42 ≠ 26 := by
      intro hmod
      set m := 29 * (n / 42) + 18
      by_cases hm5 : m % 5 = 0
      · exact h1 ⟨42 * (m / 5) + 2, by omega⟩
      · exact h3 ⟨m, by omega, hm5⟩
    exact not_dvd_of_witness hp check_523 n hn42
  have hge3 : ¬ p < 3 := by
    have := hp.two_le
    omega
  by_cases hr1 : 1163 ≤ p
  · exact not_dvd_of_coverRange hp cover_r1 checkChunk1 (by omega) hlt hge3 hp67 hp271 hp523
  by_cases hr2 : 953 ≤ p
  · exact not_dvd_of_coverRange hp cover_r2 checkChunk2 (by omega) (by omega) hge3 hp67 hp271 hp523
  by_cases hr3 : 787 ≤ p
  · exact not_dvd_of_coverRange hp cover_r3
      (by simp only [List.all_append, checkChunk3, checkChunk4, Bool.and_self])
      (by omega) (by omega) hge3 hp67 hp271 hp523
  by_cases hr4 : 557 ≤ p
  · exact not_dvd_of_coverRange hp cover_r4
      (by simp only [List.all_append, checkChunk5, checkChunk6, checkChunk7, Bool.and_self])
      (by omega) (by omega) hge3 hp67 hp271 hp523
  by_cases hr5 : 283 ≤ p
  · exact not_dvd_of_coverRange hp cover_r5
      (by simp only [List.all_append, checkChunk8, checkChunk9, Bool.and_self])
      (by omega) (by omega) hge3 hp67 hp271 hp523
  · exact not_dvd_of_coverRange hp cover_r6
      (by simp only [List.all_append, checkChunk10, checkChunk11, Bool.and_self])
      (by omega) (by omega) hge3 hp67 hp271 hp523

theorem a_fifty_eight_mul_add_twenty_six_eq (n : ℕ) :
    (¬CoveredByC1 (58 * n + 26) ∧ ¬CoveredByC2 (58 * n + 26) ∧
    ¬CoveredByC3 (58 * n + 26)) → a (58 * n + 26) = 1399 := by
  rintro ⟨h1, h2, h3⟩
  change (2 ^ (2 ^ (58 * n + 26) + 2) + 3).minFac = 1399
  have hne1 : (2 : ℕ) ^ (2 ^ (58 * n + 26) + 2) + 3 ≠ 1 :=
    ne_of_gt (Nat.lt_add_left _ (by decide : 1 < 3))
  have hle : (2 ^ (2 ^ (58 * n + 26) + 2) + 3).minFac ≤ 1399 :=
    Nat.minFac_le_of_dvd (by decide) (dvd_1399 n)
  rcases eq_or_lt_of_le hle with hEq | hLt
  · exact hEq
  · exact absurd (Nat.minFac_dvd _)
      (not_dvd_of_prime_lt_1399 (Nat.minFac_prime hne1) hLt h1 h2 h3)

end OpenProofs.OeisA248802
