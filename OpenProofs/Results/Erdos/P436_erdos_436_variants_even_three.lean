import FormalConjectures.ErdosProblems.«436»
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# `Erdos436.erdos_436.variants.even_three`

Upstream: `Erdos436.erdos_436.variants.even_three` (category research solved), `FormalConjectures/ErdosProblems/436.lean` line 127.
Proof idea: Following Lehmer and Lehmer (1962), since `k` is even every `k`th power residue modulo a
prime `p` is a quadratic residue modulo `p`. Given any `N` and `B`, we use the Chinese Remainder
Theorem and Dirichlet's theorem on primes in arithmetic progressions to find a prime `p > B`
satisfying `p ≡ 5 (mod 8)`, `p ≡ 1 (mod q)` for all primes `5 ≤ q ≤ N + 2` with `q ≡ 1 (mod 3)`, and
`p ≡ r_q (mod q)` (a quadratic nonresidue mod `q`) for all primes `5 ≤ q ≤ N + 2` with `q ≡ 2 (mod 3)`.
By quadratic reciprocity and the supplementary law for `2`, every prime `q ≤ N + 2` with `q ≠ 3` has
Legendre symbol `(q / p) = 1` if `q ≡ 1 (mod 3)` and `-1` if `q ≡ 2 (mod 3)`. By multiplicativity of
the Legendre symbol, every integer `m ∈ [1, N + 2]` with `m ≡ 2 (mod 3)` is a quadratic nonresidue
mod `p`, hence not a `k`th power residue mod `p`. Because every block `{n, n + 1, n + 2}` contains an
element congruent to `2 (mod 3)`, no run of three `k`th power residues can start below `N`, giving
`r k 3 p ≥ N` for infinitely many primes `p`, and therefore `runLimsup k 3 = ⊤`.
-/

open Filter
open Erdos436
open scoped Function

namespace OpenProofs.Erdos436

private lemma p436_coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb

private lemma p436_exists_nat_legendreSym_eq_neg_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    ∃ r : ℕ, legendreSym q r = -1 ∧ r.Coprime q := by
  have hq : q.Prime := Fact.out
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨x.val, ?_, ?_⟩
  · rw [legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]
    exact hx
  · refine (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    apply hx
    have hx0 : x = 0 := by
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.natCast_eq_zero_iff x.val q).mpr hdvd
    rw [hx0]
    exact IsSquare.zero

private noncomputable def p436_targetRes (q : ℕ) : ℕ :=
  if h : q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 then
    have : Fact q.Prime := ⟨h.1⟩
    (p436_exists_nat_legendreSym_eq_neg_one h.2.1).choose
  else
    1

private lemma p436_targetRes_coprime {q : ℕ} :
    (p436_targetRes q).Coprime q := by
  unfold p436_targetRes
  split_ifs with h
  · have : Fact q.Prime := ⟨h.1⟩
    exact (p436_exists_nat_legendreSym_eq_neg_one h.2.1).choose_spec.2
  · exact Nat.coprime_one_left q

private lemma p436_targetRes_legendreSym {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    legendreSym q (p436_targetRes q : ℕ) = if q % 3 = 1 then 1 else -1 := by
  have hq : q.Prime := Fact.out
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have hndvd : ¬ 3 ∣ q := by
      intro hdvd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdvd
      exact hq3 this.symm
    omega
  unfold p436_targetRes
  rcases hq_mod3 with h1 | h2
  · have hcond : ¬ (q.Prime ∧ q ≠ 2 ∧ q % 3 = 2) := by omega
    rw [dif_neg hcond, if_pos h1]
    simp [legendreSym.at_one]
  · have hcond : q.Prime ∧ q ≠ 2 ∧ q % 3 = 2 := ⟨hq, hq2, h2⟩
    rw [dif_pos hcond, if_neg (by omega)]
    exact (p436_exists_nat_legendreSym_eq_neg_one hq2).choose_spec.1

private lemma p436_legendreSym_mod_three {p N : ℕ} [Fact p.Prime]
    (hprime : ∀ q : ℕ, q.Prime → q ≤ N + 2 → q ≠ 3 →
      legendreSym p (q : ℕ) = if q % 3 = 1 then 1 else -1) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N + 2 → m % 3 ≠ 0 →
      legendreSym p (m : ℕ) = if m % 3 = 1 then 1 else -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmN hm3
    by_cases h1 : m = 1
    · subst h1
      simp [legendreSym.at_one]
    · set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime h1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      set d := m / q
      have hqd : q * d = m := Nat.mul_div_cancel' hq_dvd
      have hq_ge2 : 2 ≤ q := hq_prime.two_le
      have hd_pos : 1 ≤ d :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
      have hd_lt : d < m := by nlinarith
      have hd_le : d ≤ N + 2 := by omega
      have hq_le : q ≤ N + 2 := le_trans (Nat.le_of_dvd (by omega) hq_dvd) hmN
      have hm_mod : m % 3 = (q % 3 * (d % 3)) % 3 := by
        rw [← hqd, Nat.mul_mod]
      have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
        by_contra h
        have hq0 : q % 3 = 0 := by omega
        rw [hq0, zero_mul, Nat.zero_mod] at hm_mod
        exact hm3 hm_mod
      have hd_mod3 : d % 3 = 1 ∨ d % 3 = 2 := by
        by_contra h
        have hd0 : d % 3 = 0 := by omega
        rw [hd0, mul_zero, Nat.zero_mod] at hm_mod
        exact hm3 hm_mod
      have hq_ne3 : q ≠ 3 := by omega
      have hleg_q : legendreSym p (q : ℕ) = if q % 3 = 1 then 1 else -1 :=
        hprime q hq_prime hq_le hq_ne3
      have hleg_d : legendreSym p (d : ℕ) = if d % 3 = 1 then 1 else -1 :=
        ih d hd_lt hd_pos hd_le (by omega)
      have hleg_m : legendreSym p (m : ℕ) = legendreSym p (q : ℕ) * legendreSym p (d : ℕ) := by
        rw [← hqd, Nat.cast_mul, legendreSym.mul]
      rw [hleg_m, hleg_q, hleg_d]
      rcases hq_mod3 with hq1 | hq2 <;> rcases hd_mod3 with hd1 | hd2 <;>
        simp [*]

private lemma p436_isSquare_of_isPowerResidue_even {k p a : ℕ} (hk : Even k)
    (ha : IsPowerResidue k p a) : IsSquare (a : ZMod p) := by
  rcases hk with ⟨t, rfl⟩
  rcases ha.2 with ⟨x, hx⟩
  refine ⟨x ^ t, ?_⟩
  rw [← pow_add, hx]

private lemma p436_exists_prime_ge_r {k N B : ℕ} (hk : Even k) :
    ∃ p > B, p.Prime ∧ (N : ℕ∞) ≤ r k 3 p := by
  let S : Finset ℕ := (Finset.Icc 5 (N + 2)).filter Nat.Prime
  have hS_ne0 : ∀ q ∈ S, id q ≠ 0 := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hS_pw : Set.Pairwise (S : Set ℕ) (Nat.Coprime on id) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hp₁ : q₁.Prime := (Finset.mem_filter.mp hq₁).2
    have hp₂ : q₂.Prime := (Finset.mem_filter.mp hq₂).2
    exact (Nat.coprime_primes hp₁ hp₂).mpr hne
  let b := Nat.chineseRemainderOfFinset p436_targetRes id S hS_ne0 hS_pw
  let P : ℕ := ∏ q ∈ S, q
  have h8P : Nat.Coprime 8 P := by
    refine Nat.Coprime.prod_right ?_
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq5 : 5 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2q.pow_left 3
  let a₀ := Nat.chineseRemainder h8P 5 b.1
  let M : ℕ := 8 * P
  have hP_ne0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hM_ne0 : M ≠ 0 := mul_ne_zero (by norm_num) hP_ne0
  have ha₀_cop8 : a₀.1.Coprime 8 :=
    p436_coprime_of_modEq a₀.2.1 (by decide)
  have ha₀_copP : a₀.1.Coprime P := by
    refine Nat.Coprime.prod_right ?_
    intro q hq
    have hmod : a₀.1 ≡ p436_targetRes q [MOD q] :=
      (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hq) a₀.2.2).trans (b.2 q hq)
    exact p436_coprime_of_modEq hmod p436_targetRes_coprime
  have ha₀_copM : a₀.1.Coprime M := ha₀_cop8.mul_right ha₀_copP
  obtain ⟨p, hp_gtB, hp_prime, hp_modM⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B hM_ne0 ha₀_copM
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_mod8 : p ≡ 5 [MOD 8] :=
    (Nat.ModEq.of_dvd (dvd_mul_right 8 P) hp_modM).trans a₀.2.1
  have hp8 : p % 8 = 5 := by
    simpa [Nat.ModEq] using hp_mod8
  have hp4 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  have hprime_leg : ∀ q : ℕ, q.Prime → q ≤ N + 2 → q ≠ 3 →
      legendreSym p (q : ℕ) = if q % 3 = 1 then 1 else -1 := by
    intro q hq hqN hq3
    by_cases hq2 : q = 2
    · subst hq2
      rw [if_neg (by norm_num), legendreSym.eq_neg_one_iff', Nat.cast_ofNat,
        ZMod.exists_sq_eq_two_iff hp2]
      omega
    · have hq5 : 5 ≤ q := by
        have := hq.two_le
        have hq4 : q ≠ 4 := by
          intro h4
          subst h4
          exact absurd hq (by decide)
        omega
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, hqN⟩, hq⟩
      have : Fact q.Prime := ⟨hq⟩
      have hp_modq : p ≡ p436_targetRes q [MOD q] :=
        (Nat.ModEq.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) 8) hp_modM).trans
          ((Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hqS) a₀.2.2).trans (b.2 q hqS))
      rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2]
      have hleg_mod : legendreSym q (p : ℕ) = legendreSym q (p436_targetRes q : ℕ) := by
        rw [legendreSym.mod q (p : ℤ), legendreSym.mod q (p436_targetRes q : ℤ),
          ← Int.natCast_mod, ← Int.natCast_mod]
        exact congrArg (fun x : ℕ => legendreSym q (x : ℤ)) hp_modq
      rw [hleg_mod]
      exact p436_targetRes_legendreSym hq2 hq3
  have hnonres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 2 → m % 3 = 2 → ¬ IsPowerResidue k p m := by
    intro m hm1 hmN hm3 hres
    have hsq : IsSquare (m : ZMod p) := p436_isSquare_of_isPowerResidue_even hk hres
    have hleg : legendreSym p (m : ℕ) = -1 := by
      have := p436_legendreSym_mod_three hprime_leg m hm1 hmN (by omega)
      simpa [hm3] using this
    exact ((legendreSym.eq_neg_one_iff' p).mp hleg) hsq
  refine ⟨p, hp_gtB, hp_prime, ?_⟩
  unfold r
  refine le_iInf₂ ?_
  rintro n ⟨hn1, hn⟩
  have hN_le : N ≤ n := by
    by_contra hlt
    have hlt' : n < N := by omega
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact hnonres (n + 2) (by omega) (by omega) (by omega) (hn 2 (by norm_num))
    · exact hnonres (n + 1) (by omega) (by omega) (by omega) (hn 1 (by norm_num))
    · exact hnonres (n + 0) (by omega) (by omega) (by omega) (hn 0 (by norm_num))
  exact_mod_cast hN_le

theorem erdos_436.variants.even_three : ∀ k ≥ 2, Even k → runLimsup k 3 = ⊤ := by
  intro k _hk2 hk_even
  have hle : ∀ N : ℕ, (N : ℕ∞) ≤ runLimsup k 3 := by
    intro N
    unfold runLimsup
    apply Filter.le_limsup_of_frequently_le'
    rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
    intro B
    obtain ⟨p, hpB, hp_prime, hpr⟩ := p436_exists_prime_ge_r (k := k) (N := N) (B := B) hk_even
    exact ⟨p, le_of_lt hpB, hp_prime, hpr⟩
  cases hx : runLimsup k 3 with
  | top => rfl
  | coe m =>
    have hm := hle (m + 1)
    rw [hx] at hm
    have : m + 1 ≤ m := by exact_mod_cast hm
    omega

end OpenProofs.Erdos436
