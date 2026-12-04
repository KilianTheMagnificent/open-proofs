import FormalConjectures.OEIS.«100478»

/-!
# `OeisA100478.conjecture`

Upstream: `OeisA100478.conjecture` (category research solved), `FormalConjectures/OEIS/100478.lean` line 99.
Proof idea:
1. Monotone sliding-sum convergence: for any solution of `f (k + 5) = π (f (k+4) + ... + f k)`
   bounded above by `U` for `k ≥ N`, either some `k₀ ≥ N` achieves `f (k₀ + 5) = U`—in which case
   the sliding sum satisfies `s (k₀ + t + 1) = s (k₀ + t) + U - f (k₀ + t) ≥ s (k₀ + t) ≥ s k₀`,
   locking `f (k₀ + 5 + t) = U` forever by monotonicity of `π`—or `f k ≤ U - 1` for all
   `k ≥ N + 5`. Induction on `U` shows every upper-bounded solution is eventually constant at some
   fixed point `c = π (5 * c)`.
2. Exact/upper 8-prime trial-division filter `a100_surv` (primes `≤ 19`), which agrees with
   `Nat.Prime` below `23 ^ 2 = 529` and overcounts primes everywhere. A depth-12 non-recursive
   binary-tree evaluator (`a100_chk2048 : ℕ → ℕ → Option ℕ`) verifies via kernel `decide` that
   `m < π (5 * m)` for `1 ≤ m ≤ 65`, `π 345 ≤ 68`, `π 360 ≤ 72`, and `5 * π x < x` for
   `365 ≤ x < 2048`.
3. Central-binomial strong induction extends `5 * π x < x` to all `x ≥ 2048`: for `n ≥ 1024 = 4^5`,
   `∏_{n < p ≤ 2n} p ≤ C(2n, n) < 4^n` and `∏_{n+1 < p ≤ 2n+1} p ≤ C(2n+1, n+1) < 4^n` yield
   `5 * (π (2n) - π n) < n` and `5 * (π (2n+1) - π (n+1)) < n`.
4. Thus for any positive initial `v : Fin 5 → ℕ`, `aGeneral v` stays in `[1, max 72 (max v)]`,
   stabilizes at some `c ≥ 1` with `π (5 * c) = c`, and eliminating `1..65`, `69`, and `≥ 73`
   gives `c ∈ {66, 67, 68, 70, 71, 72}`.
-/

open scoped Nat.Prime
open OeisA100478

namespace OpenProofs.OeisA100478

/- ### Section 1: Monotone sliding-sum convergence -/

private def a100_sum (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  f (k + 4) + f (k + 3) + f (k + 2) + f (k + 1) + f k

private lemma a100_sum_step (f : ℕ → ℕ) (k : ℕ) :
    a100_sum f (k + 1) + f k = a100_sum f k + f (k + 5) := by
  unfold a100_sum
  rw [show k + 1 + 4 = k + 5 by omega, show k + 1 + 3 = k + 4 by omega,
    show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
  omega

private lemma a100_eventually_const_of_bounded (f : ℕ → ℕ)
    (hrec : ∀ k : ℕ, f (k + 5) = π (a100_sum f k)) :
    ∀ (U N : ℕ), (∀ k : ℕ, N ≤ k → f k ≤ U) →
      ∃ c : ℕ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → f k = c := by
  intro U
  induction U with
  | zero =>
    intro N hU
    exact ⟨0, N, fun k hk => Nat.eq_zero_of_le_zero (hU k hk)⟩
  | succ U ih =>
    intro N hU
    by_cases hit : ∃ k : ℕ, N ≤ k ∧ f (k + 5) = U + 1
    · obtain ⟨k₀, hk₀N, hk₀⟩ := hit
      have hlock : ∀ t : ℕ, a100_sum f k₀ ≤ a100_sum f (k₀ + t) ∧ f (k₀ + t + 5) = U + 1 := by
        intro t
        induction t with
        | zero => exact ⟨le_rfl, hk₀⟩
        | succ t iht =>
          have hstep := a100_sum_step f (k₀ + t)
          have hle_prev : f (k₀ + t) ≤ U + 1 := hU (k₀ + t) (by omega)
          have hsum_le : a100_sum f k₀ ≤ a100_sum f (k₀ + (t + 1)) := by
            rw [show k₀ + (t + 1) = k₀ + t + 1 by omega]
            omega
          have hge : U + 1 ≤ f (k₀ + (t + 1) + 5) := by
            rw [hrec (k₀ + (t + 1)), ← hk₀, hrec k₀]
            exact Nat.monotone_primeCounting hsum_le
          have hle : f (k₀ + (t + 1) + 5) ≤ U + 1 := hU _ (by omega)
          exact ⟨hsum_le, by omega⟩
      refine ⟨U + 1, k₀ + 5, fun k hk => ?_⟩
      have h := (hlock (k - (k₀ + 5))).2
      rwa [show k₀ + (k - (k₀ + 5)) + 5 = k by omega] at h
    · push Not at hit
      refine ih (N + 5) fun k hk => ?_
      have hne := hit (k - 5) (by omega)
      rw [show k - 5 + 5 = k by omega] at hne
      have hle := hU k (by omega)
      omega

/- ### Section 2: 8-prime filter and depth-12 binary-tree verification on `[0, 2048)` -/

private def a100_surv (x : ℕ) : Bool :=
  (x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13 || x == 17 || x == 19) ||
  (x != 0 && x != 1 && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 &&
    x % 11 != 0 && x % 13 != 0 && x % 17 != 0 && x % 19 != 0)

private lemma a100_prime_imp_surv {x : ℕ} (hx : x.Prime) : a100_surv x = true := by
  unfold a100_surv
  by_cases hs : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 ∨ x = 19
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hnd : ∀ p : ℕ, p.Prime → x ≠ p → x % p ≠ 0 := fun p hp hne hmod =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hx).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
    have h0 : x ≠ 0 := hx.ne_zero
    have h1 : x ≠ 1 := hx.ne_one
    have h2 : x % 2 ≠ 0 := hnd 2 (by decide) (by omega)
    have h3 : x % 3 ≠ 0 := hnd 3 (by decide) (by omega)
    have h5 : x % 5 ≠ 0 := hnd 5 (by decide) (by omega)
    have h7 : x % 7 ≠ 0 := hnd 7 (by decide) (by omega)
    have h11 : x % 11 ≠ 0 := hnd 11 (by decide) (by omega)
    have h13 : x % 13 ≠ 0 := hnd 13 (by decide) (by omega)
    have h17 : x % 17 ≠ 0 := hnd 17 (by decide) (by omega)
    have h19 : x % 19 ≠ 0 := hnd 19 (by decide) (by omega)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    exact Or.inr ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩

private lemma a100_small_primes :
    ∀ p : ℕ, p < 23 → p.Prime →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  decide

private lemma a100_surv_imp_prime {x : ℕ} (hx : x < 529) (hs : a100_surv x = true) : x.Prime := by
  unfold a100_surv at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hs
  rcases hs with hsmall | hrest
  · simp only [or_assoc] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [and_assoc] at hrest
    rcases hrest with ⟨h0, h1, h2, h3, h5, h7, h11, h13, h17, h19⟩
    by_contra hnp
    have hmp : x.minFac.Prime := Nat.minFac_prime h1
    rcases Nat.minFac_dvd x with ⟨m, hm⟩
    have hm_ne0 : m ≠ 0 := by
      intro h; rw [h, mul_zero] at hm; exact h0 hm
    have hm_ne1 : m ≠ 1 := by
      intro h; rw [h, mul_one] at hm; exact hnp (hm ▸ hmp)
    have hmf_le_m : x.minFac ≤ m :=
      Nat.minFac_le_of_dvd (by omega) ⟨x.minFac, by linarith⟩
    have hsq : x.minFac * x.minFac ≤ x := by nlinarith
    have hlt23 : x.minFac < 23 := by nlinarith
    have hmod : x % x.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)
    rcases a100_small_primes x.minFac hlt23 hmp with h | h | h | h | h | h | h | h <;>
      rw [h] at hmod <;> contradiction

private def a100_survCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => a100_surv k = true)).card

private lemma a100_survCount_succ (n : ℕ) :
    a100_survCount (n + 1) = if a100_surv n then a100_survCount n + 1 else a100_survCount n := by
  unfold a100_survCount
  rw [Finset.range_add_one, Finset.filter_insert]
  cases h : a100_surv n
  · simp
  · simp

private lemma a100_primeCounting_le_survCount (x : ℕ) :
    π x ≤ a100_survCount (x + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  unfold a100_survCount
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨hk.1, a100_prime_imp_surv hk.2⟩

private lemma a100_primeCounting_eq_survCount {x : ℕ} (hx : x < 529) :
    π x = a100_survCount (x + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  unfold a100_survCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun ⟨hk, hp⟩ => ⟨hk, a100_prime_imp_surv hp⟩
  · exact fun ⟨hk, hs⟩ => ⟨hk, a100_surv_imp_prime (by omega) hs⟩

private def a100_checkPt (x c : ℕ) : Bool :=
  (if (x % 5 == 0) && (x != 0) && Nat.ble x 325 then Nat.blt (x / 5) c else true) &&
  (if x == 345 then Nat.ble c 68 else true) &&
  (if x == 360 then Nat.ble c 72 else true) &&
  (if Nat.ble 365 x then Nat.blt (5 * c) x else true)

private def a100_chk1 (a c : ℕ) : Option ℕ :=
  let c' := if a100_surv a then c + 1 else c
  if a100_checkPt a c' then some c' else none

private def a100_comb (f : ℕ → ℕ → Option ℕ) (step a c : ℕ) : Option ℕ :=
  match f a c with
  | none => none
  | some c1 => f (a + step) c1

private def a100_chk2 : ℕ → ℕ → Option ℕ := a100_comb a100_chk1 1
private def a100_chk4 : ℕ → ℕ → Option ℕ := a100_comb a100_chk2 2
private def a100_chk8 : ℕ → ℕ → Option ℕ := a100_comb a100_chk4 4
private def a100_chk16 : ℕ → ℕ → Option ℕ := a100_comb a100_chk8 8
private def a100_chk32 : ℕ → ℕ → Option ℕ := a100_comb a100_chk16 16
private def a100_chk64 : ℕ → ℕ → Option ℕ := a100_comb a100_chk32 32
private def a100_chk128 : ℕ → ℕ → Option ℕ := a100_comb a100_chk64 64
private def a100_chk256 : ℕ → ℕ → Option ℕ := a100_comb a100_chk128 128
private def a100_chk512 : ℕ → ℕ → Option ℕ := a100_comb a100_chk256 256
private def a100_chk1024 : ℕ → ℕ → Option ℕ := a100_comb a100_chk512 512
private def a100_chk2048 : ℕ → ℕ → Option ℕ := a100_comb a100_chk1024 1024

private def A100Ok (f : ℕ → ℕ → Option ℕ) (len : ℕ) : Prop :=
  ∀ a c c' : ℕ, f a c = some c' → c = a100_survCount a →
    c' = a100_survCount (a + len) ∧
      ∀ x : ℕ, a ≤ x → x < a + len → a100_checkPt x (a100_survCount (x + 1)) = true

private lemma a100_chk1_ok : A100Ok a100_chk1 1 := by
  intro a c c' heq hc
  unfold a100_chk1 at heq
  dsimp only at heq
  have hc'eq : (if a100_surv a = true then c + 1 else c) = a100_survCount (a + 1) := by
    rw [hc, ← a100_survCount_succ]
  rw [hc'eq] at heq
  by_cases hp : a100_checkPt a (a100_survCount (a + 1)) = true
  · rw [if_pos hp] at heq
    have hcc : a100_survCount (a + 1) = c' := Option.some.inj heq
    refine ⟨hcc.symm, fun x hxa hxlt => ?_⟩
    have hxa' : x = a := by omega
    rwa [hxa']
  · rw [if_neg hp] at heq
    contradiction

private lemma a100_comb_ok {f : ℕ → ℕ → Option ℕ} {step : ℕ} (hf : A100Ok f step) :
    A100Ok (a100_comb f step) (step + step) := by
  intro a c c' heq hc
  unfold a100_comb at heq
  cases h1 : f a c with
  | none => rw [h1] at heq; contradiction
  | some c1 =>
    rw [h1] at heq
    obtain ⟨hc1, hok1⟩ := hf a c c1 h1 hc
    obtain ⟨hc', hok2⟩ := hf (a + step) c1 c' heq hc1
    refine ⟨by rwa [add_assoc] at hc', fun x hxa hxlt => ?_⟩
    by_cases hmid : x < a + step
    · exact hok1 x hxa hmid
    · exact hok2 x (by omega) (by omega)

private lemma a100_chk2048_ok : A100Ok a100_chk2048 2048 :=
  a100_comb_ok (a100_comb_ok (a100_comb_ok (a100_comb_ok (a100_comb_ok
    (a100_comb_ok (a100_comb_ok (a100_comb_ok (a100_comb_ok (a100_comb_ok
      (a100_comb_ok a100_chk1_ok))))))))))

private lemma a100_chk2048_isSome : (a100_chk2048 0 0).isSome = true := by decide

private lemma a100_all_checkPt {x : ℕ} (hx : x < 2048) :
    a100_checkPt x (a100_survCount (x + 1)) = true := by
  cases h : a100_chk2048 0 0 with
  | none => have := a100_chk2048_isSome; rw [h] at this; contradiction
  | some c' =>
    have h0 : (0 : ℕ) = a100_survCount 0 := by simp [a100_survCount]
    exact (a100_chk2048_ok 0 0 c' h h0).2 x (Nat.zero_le x) (by omega)

private lemma a100_lower_small {m : ℕ} (hm1 : 1 ≤ m) (hm65 : m ≤ 65) :
    m < π (5 * m) := by
  have hchk := a100_all_checkPt (x := 5 * m) (by omega)
  unfold a100_checkPt at hchk
  simp only [Bool.and_eq_true] at hchk
  have hlo := hchk.1.1.1
  simp only [beq_iff_eq, bne_iff_ne, ne_eq, Nat.ble_eq] at hlo
  rw [if_pos (by omega), Nat.blt_eq] at hlo
  rw [a100_primeCounting_eq_survCount (by omega)]
  have hdiv : 5 * m / 5 = m := by omega
  rwa [hdiv] at hlo

private lemma a100_pi_345_le : π 345 ≤ 68 := by
  have hchk := a100_all_checkPt (x := 345) (by omega)
  unfold a100_checkPt at hchk
  simp only [Bool.and_eq_true] at hchk
  have h := hchk.1.1.2
  simp only [beq_self_eq_true, ↓reduceIte, Nat.ble_eq] at h
  exact (a100_primeCounting_le_survCount 345).trans h

private lemma a100_pi_360_le : π 360 ≤ 72 := by
  have hchk := a100_all_checkPt (x := 360) (by omega)
  unfold a100_checkPt at hchk
  simp only [Bool.and_eq_true] at hchk
  have h := hchk.1.2
  simp only [beq_self_eq_true, ↓reduceIte, Nat.ble_eq] at h
  exact (a100_primeCounting_le_survCount 360).trans h

private lemma a100_upper_small {x : ℕ} (hx1 : 365 ≤ x) (hx2 : x < 2048) :
    5 * π x < x := by
  have hchk := a100_all_checkPt hx2
  unfold a100_checkPt at hchk
  simp only [Bool.and_eq_true] at hchk
  have hhi := hchk.2
  have hcond : Nat.ble 365 x = true := Nat.ble_eq.mpr hx1
  rw [if_pos hcond, Nat.blt_eq] at hhi
  have hle := a100_primeCounting_le_survCount x
  omega

/- ### Section 3: Binomial bound extending `5 * π x < x` to all `x ≥ 365` -/

private lemma a100_prod_primes_dvd (S : Finset ℕ) (M : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ M) :
    ∏ p ∈ S, p ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hpp : p.Prime := hp p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hndvd : ¬ p ∣ ∏ q ∈ s, q := by
      intro hdiv
      have hmem : ∀ u : Finset ℕ, (∀ q ∈ u, q.Prime) → p ∣ ∏ q ∈ u, q → p ∈ u := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _ hd0
          simp only [Finset.prod_empty] at hd0
          exact absurd (Nat.eq_one_of_dvd_one hd0) hpp.ne_one
        | @insert q t hqt iht =>
          intro hu hdu
          rw [Finset.prod_insert hqt] at hdu
          rcases hpp.dvd_mul.mp hdu with hpq | hpt
          · have heq := (Nat.prime_dvd_prime_iff_eq hpp (hu q (Finset.mem_insert_self q t))).mp hpq
            exact heq ▸ Finset.mem_insert_self q t
          · exact Finset.mem_insert_of_mem
              (iht (fun r hr => hu r (Finset.mem_insert_of_mem hr)) hpt)
      exact hps (hmem s hsp hdiv)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := hpp.coprime_iff_not_dvd.mpr hndvd
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p s))
      (ih hsp fun q hq => hd q (Finset.mem_insert_of_mem hq))

private lemma a100_pow_diff_le_choose {m k : ℕ} (hkm : k ≤ m) (hmk : m ≤ 2 * k) :
    k ^ (π m - π k) ≤ m.choose k := by
  let S : Finset ℕ := (Finset.Ioc k m).filter Nat.Prime
  have hsplit : (Finset.range (k + 1)).filter Nat.Prime ∪ S =
      (Finset.range (m + 1)).filter Nat.Prime := by
    ext p
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩
      by_cases hk : p ≤ k
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.range (k + 1)).filter Nat.Prime) S := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  have hcard : S.card = π m - π k := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hsplit] at hu
    have hpm : π m = ((Finset.range (m + 1)).filter Nat.Prime).card :=
      Nat.count_eq_card_filter_range Nat.Prime (m + 1)
    have hpk : π k = ((Finset.range (k + 1)).filter Nat.Prime).card :=
      Nat.count_eq_card_filter_range Nat.Prime (k + 1)
    rw [hpm, hpk]
    omega
  have hdvd : ∏ p ∈ S, p ∣ m.choose k := by
    refine a100_prod_primes_dvd S (m.choose k) (fun p hp => (Finset.mem_filter.mp hp).2) ?_
    intro p hp
    have ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
    have ⟨hkp, hpm⟩ := Finset.mem_Ioc.mp hIoc
    have hfac : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkm
    have hd_m : p ∣ m.factorial := Nat.dvd_factorial hpp.pos hpm
    have hnd_k : ¬ p ∣ k.factorial := fun h => by
      have := hpp.dvd_factorial.mp h; omega
    have hnd_mk : ¬ p ∣ (m - k).factorial := fun h => by
      have := hpp.dvd_factorial.mp h; omega
    rw [← hfac] at hd_m
    exact (hpp.dvd_mul.mp ((hpp.dvd_mul.mp hd_m).resolve_right hnd_mk)).resolve_right hnd_k
  calc k ^ (π m - π k)
      = k ^ S.card := by rw [hcard]
    _ = ∏ _p ∈ S, k := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
    _ ≤ m.choose k := Nat.le_of_dvd (Nat.choose_pos hkm) hdvd

private lemma a100_choose_two_mul_lt {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).choose n < 4 ^ n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (2 * n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    rcases hk with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => (2 * n).choose k) hsub
  rw [Finset.sum_pair (show (0 : ℕ) ≠ n by omega), Nat.choose_zero_right, hsum] at hle
  have hpow : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; rfl
  omega

private lemma a100_choose_two_mul_add_one_lt {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 1).choose (n + 1) < 4 ^ n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 2), (2 * n + 1).choose k = 2 ^ (2 * n + 1) :=
    Nat.sum_range_choose (2 * n + 1)
  have hsub : ({0, n, n + 1} : Finset ℕ) ⊆ Finset.range (2 * n + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    rcases hk with rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => (2 * n + 1).choose k) hsub
  have h0not : (0 : ℕ) ∉ ({n, n + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.sum_insert h0not, Finset.sum_pair (show n ≠ n + 1 by omega),
    Nat.choose_zero_right, Nat.choose_symm_half n, hsum] at hle
  have hpow : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl, mul_comm]
  rw [Nat.choose_symm_half n]
  omega

private lemma a100_five_mul_pi_lt : ∀ x : ℕ, 365 ≤ x → 5 * π x < x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hlt : x < 2048
    · exact a100_upper_small hx hlt
    · rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h45 : 4 ^ 5 ≤ k := by omega
        have hxeq : x = 2 * k := by omega
        rw [hxeq]
        have hpow_lt : 4 ^ (5 * (π (2 * k) - π k)) < 4 ^ k := by
          calc 4 ^ (5 * (π (2 * k) - π k))
              = (4 ^ 5) ^ (π (2 * k) - π k) := pow_mul 4 5 _
            _ ≤ k ^ (π (2 * k) - π k) := Nat.pow_le_pow_left h45 _
            _ ≤ (2 * k).choose k := a100_pow_diff_le_choose (by omega) (by omega)
            _ < 4 ^ k := a100_choose_two_mul_lt (by omega)
        have hdiff : 5 * (π (2 * k) - π k) < k :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 4)).mp hpow_lt
        have hih : 5 * π k < k := ih k (by omega) (by omega)
        have hmono : π k ≤ π (2 * k) := Nat.monotone_primeCounting (by omega)
        omega
      · have h45 : 4 ^ 5 ≤ k + 1 := by omega
        rw [hk]
        have hpow_lt : 4 ^ (5 * (π (2 * k + 1) - π (k + 1))) < 4 ^ k := by
          calc 4 ^ (5 * (π (2 * k + 1) - π (k + 1)))
              = (4 ^ 5) ^ (π (2 * k + 1) - π (k + 1)) := pow_mul 4 5 _
            _ ≤ (k + 1) ^ (π (2 * k + 1) - π (k + 1)) := Nat.pow_le_pow_left h45 _
            _ ≤ (2 * k + 1).choose (k + 1) := a100_pow_diff_le_choose (by omega) (by omega)
            _ < 4 ^ k := a100_choose_two_mul_add_one_lt (by omega)
        have hdiff : 5 * (π (2 * k + 1) - π (k + 1)) < k :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 4)).mp hpow_lt
        have hih : 5 * π (k + 1) < k + 1 := ih (k + 1) (by omega) (by omega)
        have hmono : π (k + 1) ≤ π (2 * k + 1) := Nat.monotone_primeCounting (by omega)
        omega

/- ### Section 4: Main theorem -/

private lemma a100_aGeneral_add_five (v : Fin 5 → ℕ) (i : ℕ) :
    aGeneral v (i + 5) = π (a100_sum (aGeneral v) i) := rfl

theorem conjecture :
    ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ),
    ∀ᶠ n in Filter.atTop, aGeneral v n = c := by
  intro v hv
  have hpos : ∀ k : ℕ, 1 ≤ aGeneral v k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | _ | _ | _ | i
      · exact hv 0
      · exact hv 1
      · exact hv 2
      · exact hv 3
      · exact hv 4
      · rw [a100_aGeneral_add_five]
        have h0 := ih i (by omega)
        have h1 := ih (i + 1) (by omega)
        have h2 := ih (i + 2) (by omega)
        have h3 := ih (i + 3) (by omega)
        have h4 := ih (i + 4) (by omega)
        have hsum : 5 ≤ a100_sum (aGeneral v) i := by unfold a100_sum; omega
        have hpi5 : 1 < π 5 := a100_lower_small (m := 1) le_rfl (by omega)
        have hmono : π 5 ≤ π (a100_sum (aGeneral v) i) := Nat.monotone_primeCounting hsum
        omega
  let U : ℕ := max 72 (max (v 0) (max (v 1) (max (v 2) (max (v 3) (v 4)))))
  have hpiU : π (5 * U) ≤ U := by
    have hU72 : 72 ≤ U := le_max_left _ _
    by_cases heq : U = 72
    · rw [heq]; exact a100_pi_360_le
    · have h := a100_five_mul_pi_lt (5 * U) (by omega)
      omega
  have hbdd : ∀ k : ℕ, aGeneral v k ≤ U := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | _ | _ | _ | i
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
      · rw [a100_aGeneral_add_five]
        have h0 := ih i (by omega)
        have h1 := ih (i + 1) (by omega)
        have h2 := ih (i + 2) (by omega)
        have h3 := ih (i + 3) (by omega)
        have h4 := ih (i + 4) (by omega)
        have hsum : a100_sum (aGeneral v) i ≤ 5 * U := by unfold a100_sum; omega
        exact (Nat.monotone_primeCounting hsum).trans hpiU
  obtain ⟨c, M, hM⟩ := a100_eventually_const_of_bounded (aGeneral v)
    (a100_aGeneral_add_five v) U 0 (fun k _ => hbdd k)
  have hc_pos : 1 ≤ c := by rw [← hM M le_rfl]; exact hpos M
  have hfix : π (5 * c) = c := by
    have h5 := hM (M + 5) (by omega)
    rw [a100_aGeneral_add_five] at h5
    have hs : a100_sum (aGeneral v) M = 5 * c := by
      unfold a100_sum
      rw [hM (M + 4) (by omega), hM (M + 3) (by omega), hM (M + 2) (by omega),
        hM (M + 1) (by omega), hM M le_rfl]
      omega
    rwa [hs] at h5
  have hc_ge66 : 66 ≤ c := by
    by_contra hlt
    have h := a100_lower_small hc_pos (by omega)
    omega
  have hc_le72 : c ≤ 72 := by
    by_contra hgt
    have h := a100_five_mul_pi_lt (5 * c) (by omega)
    omega
  have hc_ne69 : c ≠ 69 := by
    intro h69
    rw [h69] at hfix
    change π 345 = 69 at hfix
    have h := a100_pi_345_le
    omega
  refine ⟨c, ?_, Filter.eventually_atTop.mpr ⟨M, hM⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end OpenProofs.OeisA100478
