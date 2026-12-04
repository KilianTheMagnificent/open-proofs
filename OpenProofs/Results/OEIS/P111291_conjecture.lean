import FormalConjectures.OEIS.«111291»
import Mathlib.NumberTheory.PrimeCounting

/-!
# `OeisA111291.conjecture`

Upstream: `OeisA111291.conjecture` (category research solved), `FormalConjectures/OEIS/111291.lean` line 88.
Proof idea:
1. Elementary Chebyshev lower bound: from `4^k ≤ 2k * centralBinom k` and
   `p^(v_p(centralBinom k)) ≤ 2k`, we obtain `π(m) ≥ (m - 1) * log 2 / log m - 1` for `m ≥ 4`.
2. Divergence of `∑_{q odd prime} 1/q`: finite Euler product over primes `≤ 2^k` and the harmonic
   lower bound `∑_{n=1}^{2^k} 1/n ≥ 1 + k/2` give a finite set `Q` of odd primes with
   `∑_{q ∈ Q} 1/q > 200`.
3. Refactorable family `128 * q * p`: for distinct odd primes `q, p`,
   `τ(2^7 * q * p) = 8 * 2 * 2 = 32 ∣ 128 * q * p`. Taking `q ∈ Q` and primes `p` with
   `max Q + 2 < p ≤ ⌊x⌋ / (128 * q)` produces pairwise distinct refactorable integers `≤ ⌊x⌋`,
   whose count is at least `∑_{q ∈ Q} (π(⌊x⌋ / (128 * q)) - (max Q + 3))`.
4. Combining with Chebyshev's bound and `log 2 > 1/2` gives slope
   `(3/4) * (1/2) * (200/128) = 75/128 > 1/2`, exceeding `x / (2 * log x)` for all sufficiently
   large `x` (using `log x ≤ 2 * √x`).
-/

open Nat Finset Real
open OeisA111291

namespace OpenProofs.OeisA111291

private lemma o111291_chebyshev_lower {m : ℕ} (hm : 4 ≤ m) :
    ((m - 1 : ℕ) : ℝ) * Real.log 2 / Real.log (m : ℝ) - 1 ≤ (m.primeCounting : ℝ) := by
  set k : ℕ := m / 2
  have hk2 : 2 ≤ k := by omega
  have h2k_le : 2 * k ≤ m := by omega
  have hm1_le : m - 1 ≤ 2 * k := by omega
  have hprod_eq : ∏ p ∈ Nat.primesLE (2 * k), p ^ (k.centralBinom).factorization p =
      k.centralBinom := by
    have hsub : k.centralBinom.primeFactors ⊆ Nat.primesLE (2 * k) := by
      intro p hp
      obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hfac_dvd : p ∣ (2 * k).factorial := by
        have hcm := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rw [show 2 * k - k = k by omega] at hcm
        refine dvd_trans hpdvd ⟨k.factorial * k.factorial, ?_⟩
        change (2 * k).factorial = (2 * k).choose k * (k.factorial * k.factorial)
        rw [← mul_assoc, hcm]
      have hple : p ≤ 2 * k := hpp.dvd_factorial.mp hfac_dvd
      rw [Nat.primesLE_eq_filter_range]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    calc ∏ p ∈ Nat.primesLE (2 * k), p ^ (k.centralBinom).factorization p
        = ∏ p ∈ k.centralBinom.primeFactors, p ^ (k.centralBinom).factorization p := by
          symm
          refine Finset.prod_subset hsub fun p _ hpnot => ?_
          have h0 : k.centralBinom.factorization p = 0 := by
            rw [Nat.primeFactors] at hpnot
            exact Finsupp.notMem_support_iff.mp hpnot
          rw [h0, pow_zero]
      _ = k.centralBinom.factorization.prod (· ^ ·) := by
          rw [Finsupp.prod, Nat.support_factorization]
      _ = k.centralBinom := Nat.factorization_prod_pow_eq_self (Nat.centralBinom_ne_zero k)
  have hcb_le : k.centralBinom ≤ (2 * k) ^ (Nat.primesLE (2 * k)).card := by
    rw [← hprod_eq]
    calc ∏ p ∈ Nat.primesLE (2 * k), p ^ (k.centralBinom).factorization p
        ≤ ∏ _p ∈ Nat.primesLE (2 * k), (2 * k) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * k) ^ (Nat.primesLE (2 * k)).card := by rw [Finset.prod_const]
  have hcard_le : (Nat.primesLE (2 * k)).card ≤ m.primeCounting := by
    have hcard_eq : (Nat.primesLE (2 * k)).card = (2 * k).primeCounting := by
      rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
        Nat.count_eq_card_filter_range]
    rw [hcard_eq]
    exact Nat.monotone_primeCounting h2k_le
  have h4 : 2 ^ (2 * k) ≤ m ^ (m.primeCounting + 1) := by
    calc 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      _ ≤ 2 * k * k.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
      _ ≤ 2 * k * (2 * k) ^ (Nat.primesLE (2 * k)).card := Nat.mul_le_mul_left _ hcb_le
      _ = (2 * k) ^ ((Nat.primesLE (2 * k)).card + 1) := by rw [_root_.pow_succ']
      _ ≤ m ^ ((Nat.primesLE (2 * k)).card + 1) := Nat.pow_le_pow_left h2k_le _
      _ ≤ m ^ (m.primeCounting + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4_r : (2 : ℝ) ^ (2 * k) ≤ (m : ℝ) ^ (m.primeCounting + 1) := by exact_mod_cast h4
  have hlog := Real.log_le_log (by positivity) h4_r
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hm1_r : ((m - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hm1_le
  have hlog' : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ ((m.primeCounting : ℝ) + 1) * Real.log (m : ℝ) := by
    have : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ ((2 * k : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hm1_r hlog2_pos.le
    push_cast at hlog this
    linarith
  have hdiv : ((m - 1 : ℕ) : ℝ) * Real.log 2 / Real.log (m : ℝ) ≤ (m.primeCounting : ℝ) + 1 :=
    (div_le_iff₀ hlogm_pos).mpr hlog'
  linarith

private lemma o111291_harmonic_lower (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
      have hle : ∀ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
          (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.2)
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (k + 1) + 1 - (2 ^ k + 1) = 2 ^ k := by omega
      rw [hcard] at hsum
      have heq : ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
        have hpos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow2]
        push_cast
        field_simp [hpos]
      linarith
    push_cast
    linarith

private lemma o111291_sum_smooth_le_prod (M : ℕ) :
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
    ∀ (T : Finset ℕ), (∀ n ∈ T, 0 < n ∧ n ≤ M ∧ ∀ p ∈ n.primeFactors, p ∈ S) →
      ∑ n ∈ T, (1 : ℝ) / (n : ℝ) ≤
        ∏ p ∈ S, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ T hT
    rw [Finset.prod_empty]
    have hsub : T ⊆ {1} := by
      intro n hn
      obtain ⟨hn_pos, _, hpf⟩ := hT n hn
      have hemp : n.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
        Finset.notMem_empty p (hpf p hp)
      have h01 := Nat.primeFactors_eq_empty.mp hemp
      rw [Finset.mem_singleton]
      omega
    calc ∑ n ∈ T, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p S hp_not ih =>
    intro hS T hT
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let T' : Finset ℕ := (Finset.Icc (1 : ℕ) M).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ S)
    let splitP : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hsplitP_sub : T.image splitP ⊆ Finset.range (M + 1) ×ˢ T' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      obtain ⟨hn_pos, hn_le, hn_pf⟩ := hT n hn
      set e := n.factorization p
      set m := n / p ^ e
      have hord : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' hord
      have he_lt : e < M + 1 := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ n := Nat.le_of_dvd hn_pos hord
        omega
      have hm_pos : 0 < m := by
        rcases m with _ | m
        · rw [mul_zero] at hmul; omega
        · omega
      have hm_le : m ≤ M := by
        have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
        have : m ≤ p ^ e * m := Nat.le_mul_of_pos_left m h1
        omega
      have hm_pf : ∀ q ∈ m.primeFactors, q ∈ S := by
        intro q hq
        obtain ⟨hq_p, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
        have hq_n : q ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_p, hmul ▸ dvd_mul_of_dvd_right hq_dvd (p ^ e), hn_pos.ne'⟩
        rcases Finset.mem_insert.mp (hn_pf q hq_n) with rfl | hqS
        · exfalso
          obtain ⟨c, hc⟩ := hq_dvd
          have hdvd1 : q ^ (e + 1) ∣ n := ⟨c, by rw [← hmul, hc, pow_succ]; ring⟩
          have hle1 : e + 1 ≤ n.factorization q :=
            (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hdvd1
          omega
        · exact hqS
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hsplitP_inj : Set.InjOn splitP T := by
      intro n₁ _ n₂ _ heq
      have h1 : n₁.factorization p = n₂.factorization p := congrArg Prod.fst heq
      have h2 : n₁ / p ^ (n₁.factorization p) = n₂ / p ^ (n₂.factorization p) := congrArg Prod.snd heq
      calc n₁ = p ^ (n₁.factorization p) * (n₁ / p ^ (n₁.factorization p)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p)).symm
        _ = p ^ (n₂.factorization p) * (n₂ / p ^ (n₂.factorization p)) := by rw [h2, h1]
        _ = n₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p)
    have hsum_img : ∑ n ∈ T, (1 : ℝ) / (n : ℝ) =
        ∑ x ∈ T.image splitP, ((1 : ℝ) / (p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_image hsplitP_inj]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hcast : (n : ℝ) = (p : ℝ) ^ (n.factorization p) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hmul.symm
      dsimp only [splitP]
      rw [hcast]
      ring
    have hprod_sum : ∑ x ∈ Finset.range (M + 1) ×ˢ T',
          ((1 : ℝ) / (p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) =
        (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e) *
          (∑ m ∈ T', (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
    have hT'_ih := ih hS' T' fun m hm => by
      have hm' := Finset.mem_filter.mp hm
      have hIcc := Finset.mem_Icc.mp hm'.1
      exact ⟨hIcc.1, hIcc.2, hm'.2⟩
    have hgeom_nonneg : 0 ≤ ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [Finset.prod_insert hp_not, hsum_img]
    calc ∑ x ∈ T.image splitP, ((1 : ℝ) / (p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ))
        ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ T', ((1 : ℝ) / (p : ℝ) ^ x.1) * ((1 : ℝ) / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplitP_sub fun _ _ _ => by positivity
      _ = (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e) *
            (∑ m ∈ T', (1 : ℝ) / (m : ℝ)) := hprod_sum
      _ ≤ (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e) *
            ∏ q ∈ S, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e :=
          mul_le_mul_of_nonneg_left hT'_ih hgeom_nonneg

private lemma o111291_geom_bound {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
    intro h
    have : (p : ℝ) = 1 := by field_simp [hp0] at h; linarith
    linarith
  have hrew : ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e =
      ∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e :=
    Finset.sum_congr rfl fun e _ => by rw [one_div_pow]
  rw [hrew, geom_sum_eq hne (M + 1)]
  have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    linarith
  have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (M + 1) := by positivity
  have hbound : (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) / (1 - 1 / (p : ℝ)) ≤
      1 / (1 - 1 / (p : ℝ)) := by
    gcongr
    linarith
  have heq1 : (((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) / (1 - 1 / (p : ℝ)) := by
    have hne1 : (1 : ℝ) / (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_div_iff hne1 hpos.ne']
    ring
  have heq2 : (1 : ℝ) / (1 - 1 / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [div_eq_div_iff hpos.ne' hp1_ne]
    field_simp [hp0]
    all_goals ring
  linarith

private lemma o111291_exists_odd_primes_sum_inv_gt (B : ℝ) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ≠ 2) ∧ B < ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
  obtain ⟨k0, hk0⟩ := exists_nat_gt (4 * Real.exp (2 * max B 0))
  set k : ℕ := max k0 2
  set M : ℕ := 2 ^ k
  have hk_ge : 2 ≤ k := le_max_right _ _
  have hM_ge : 4 ≤ M := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge
  let Q : Finset ℕ := (Finset.Icc (3 : ℕ) M).filter Nat.Prime
  have hQ_odd : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := by
    intro q hq
    have hf := Finset.mem_filter.mp hq
    have hi := Finset.mem_Icc.mp hf.1
    exact ⟨hf.2, by omega⟩
  have h2_not_Q : 2 ∉ Q := by simp [Q]
  have hS_prime : ∀ p ∈ insert 2 Q, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hq
    · exact Nat.prime_two
    · exact (hQ_odd p hq).1
  have hsmooth := o111291_sum_smooth_le_prod M (insert 2 Q) hS_prime (Finset.Icc (1 : ℕ) M) fun n hn => by
    have hi := Finset.mem_Icc.mp hn
    refine ⟨hi.1, hi.2, fun p hp => ?_⟩
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hple : p ≤ M := le_trans (Nat.le_of_dvd hi.1 hpdvd) hi.2
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Finset.mem_insert_self 2 Q
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := hpp.two_le; omega, hple⟩, hpp⟩)
  rw [Finset.prod_insert h2_not_Q] at hsmooth
  have h2_bound : ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (2 : ℝ) ^ e ≤ 2 := by
    have h := o111291_geom_bound (by omega : 2 ≤ 2) M
    rw [Nat.cast_ofNat] at h
    have h2 : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
    linarith
  have hQ_bound : ∏ q ∈ Q, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e ≤
      Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
    have hstep : ∀ q ∈ Q, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e ≤
        Real.exp (2 * ((1 : ℝ) / (q : ℝ))) := by
      intro q hq
      have hqp := (hQ_odd q hq).1
      have hq3 : 3 ≤ q := by have := hqp.two_le; have := (hQ_odd q hq).2; omega
      have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have h1 : ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e ≤ (q : ℝ) / ((q : ℝ) - 1) :=
        o111291_geom_bound hqp.two_le M
      have h2 : (q : ℝ) / ((q : ℝ) - 1) ≤ 1 + 2 * ((1 : ℝ) / (q : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        field_simp [hq0]
        nlinarith
      have h3 : 1 + 2 * ((1 : ℝ) / (q : ℝ)) ≤ Real.exp (2 * ((1 : ℝ) / (q : ℝ))) := by
        linarith [Real.add_one_le_exp (2 * ((1 : ℝ) / (q : ℝ)))]
      linarith
    have hprod_le : ∏ q ∈ Q, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e ≤
        ∏ q ∈ Q, Real.exp (2 * ((1 : ℝ) / (q : ℝ))) :=
      Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hstep
    rw [← Real.exp_sum, ← Finset.mul_sum] at hprod_le
    exact hprod_le
  have hprod_nonneg : 0 ≤ ∏ q ∈ Q, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e :=
    Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hharm := o111291_harmonic_lower k
  have hk_r : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k0 2
  have hchain : 2 * Real.exp (2 * max B 0) < 2 * Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
    have hmul_le : (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (2 : ℝ) ^ e) *
          (∏ q ∈ Q, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e) ≤
        2 * Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by
      calc _ ≤ 2 * (∏ q ∈ Q, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_right h2_bound hprod_nonneg
        _ ≤ 2 * Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hQ_bound (by norm_num)
    linarith
  have hexp_lt : Real.exp (2 * max B 0) < Real.exp (2 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := by linarith
  have hlt := Real.exp_lt_exp.mp hexp_lt
  exact ⟨Q, hQ_odd, lt_of_le_of_lt (le_max_left B 0) (by linarith)⟩

private lemma o111291_refactorable_128_mul {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hq2 : q ≠ 2) (hp2 : p ≠ 2) (hqp : q ≠ p) :
    (128 * q * p).divisors.card ∣ 128 * q * p := by
  have hcop2q : (128 : ℕ).Coprime q := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left 7
  have hcop2p : (128 : ℕ).Coprime p := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left 7
  have hcopqp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hqp
  have hcop_left : (128 * q).Coprime p := hcop2p.mul_left hcopqp
  have h128_card : (128 : ℕ).divisors.card = 8 := by decide
  have hq_card : q.divisors.card = 2 := by
    rw [hq.divisors, Finset.card_pair hq.ne_one.symm]
  have hp_card : p.divisors.card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  rw [hcop_left.card_divisors_mul, hcop2q.card_divisors_mul, h128_card, hq_card, hp_card]
  exact ⟨4 * q * p, by ring⟩

private lemma o111291_log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  nlinarith

private lemma o111291_log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  linarith

theorem conjecture : ∀ᶠ x in Filter.atTop,
    (countRefactorable x : ℝ) ≥ x / (2 * Real.log x) := by
  obtain ⟨Q, hQ_odd, hQ_sum⟩ := o111291_exists_odd_primes_sum_inv_gt 200
  let qmax : ℕ := Q.sup id + 2
  let C : ℝ := (Q.card : ℝ) * ((qmax + 2 : ℕ) : ℝ)
  let A : ℝ := 128 * (C + 1) / 11
  let X₀ : ℝ := max (max 4 (1536 * ((qmax + 1 : ℕ) : ℝ))) ((2 * A) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨X₀, fun x hx => ?_⟩
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_qmax : 1536 * ((qmax + 1 : ℕ) : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_A : (2 * A) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set m : ℕ := Nat.floor x
  have hm_gt : x - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hcr_eq : countRefactorable x = countRefactorableNat m := by
    unfold countRefactorable
    rw [dif_pos hx1]
    simp [m]
  rw [hcr_eq]
  let F : ℕ → Finset ℕ := fun q =>
    ((Nat.primesLE (m / (128 * q))).filter (qmax < ·)).image (fun p => 128 * q * p)
  have hF_sub : Q.biUnion F ⊆ (Finset.Icc (1 : ℕ) m).filter (fun k => k.divisors.card ∣ k) := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨q, hqQ, hkq⟩
    rcases Finset.mem_image.mp hkq with ⟨p, hp, rfl⟩
    have hpf := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primesLE hpf.1
    have hple := Nat.le_of_mem_primesLE hpf.1
    have hqp_gt : qmax < p := hpf.2
    have hq_le_sup : q ≤ Q.sup id := Finset.le_sup (f := id) hqQ
    have hqp_ne : q ≠ p := by omega
    have hp2 : p ≠ 2 := by omega
    have hprod_le : 128 * q * p ≤ m :=
      le_trans (Nat.mul_le_mul_left (128 * q) hple) (Nat.mul_div_le m (128 * q))
    have hprod_pos : 1 ≤ 128 * q * p := by
      have := (hQ_odd q hqQ).1.pos
      have := hpp.pos
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩,
      o111291_refactorable_128_mul (hQ_odd q hqQ).1 hpp (hQ_odd q hqQ).2 hp2 hqp_ne⟩
  have hF_disj : (Q : Set ℕ).PairwiseDisjoint F := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨p₂, hp₂, heq⟩
    have hmul_eq : q₁ * p₁ = q₂ * p₂ := by
      have h128 : 128 * (q₁ * p₁) = 128 * (q₂ * p₂) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h128
    have hq₁p := (hQ_odd q₁ hq₁).1
    have hq₂p := (hQ_odd q₂ hq₂).1
    have hp₂p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp₂).1
    have hp₂_gt : qmax < p₂ := (Finset.mem_filter.mp hp₂).2
    have hq₁_le : q₁ ≤ Q.sup id := Finset.le_sup (f := id) hq₁
    have hdvd : q₁ ∣ q₂ * p₂ := ⟨p₁, hmul_eq.symm⟩
    rcases hq₁p.dvd_mul.mp hdvd with h12 | h1p
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq₁p hq₂p).mp h12)
    · have := (Nat.prime_dvd_prime_iff_eq hq₁p hp₂p).mp h1p
      omega
  have hcard_ge : ∑ q ∈ Q, ((m / (128 * q)).primeCounting - (qmax + 1)) ≤ countRefactorableNat m := by
    calc ∑ q ∈ Q, ((m / (128 * q)).primeCounting - (qmax + 1))
        ≤ ∑ q ∈ Q, (F q).card := by
          refine Finset.sum_le_sum fun q hqQ => ?_
          have hq_pos : 0 < 128 * q := by have := (hQ_odd q hqQ).1.pos; omega
          have hcard_img : (F q).card = ((Nat.primesLE (m / (128 * q))).filter (qmax < ·)).card :=
            Finset.card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left hq_pos h
          rw [hcard_img]
          have hcov : Nat.primesLE (m / (128 * q)) ⊆
              (Nat.primesLE (m / (128 * q))).filter (qmax < ·) ∪ Finset.range (qmax + 1) := by
            intro p hp
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
            by_cases hlt : qmax < p
            · exact Or.inl ⟨hp, hlt⟩
            · exact Or.inr (by omega)
          have hle_u := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          have hcard_p : (Nat.primesLE (m / (128 * q))).card = (m / (128 * q)).primeCounting := by
            rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
              Nat.count_eq_card_filter_range]
          rw [hcard_p, Finset.card_range] at hle_u
          omega
      _ = (Q.biUnion F).card := (Finset.card_biUnion hF_disj).symm
      _ ≤ countRefactorableNat m := Finset.card_le_card hF_sub
  have hcard_r : ∑ q ∈ Q, (((m / (128 * q)).primeCounting : ℝ) - ((qmax + 1 : ℕ) : ℝ)) ≤
      (countRefactorableNat m : ℝ) := by
    have hnat_r : ((∑ q ∈ Q, ((m / (128 * q)).primeCounting - (qmax + 1)) : ℕ) : ℝ) ≤
        (countRefactorableNat m : ℝ) := by exact_mod_cast hcard_ge
    refine le_trans ?_ hnat_r
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hle : qmax + 1 ≤ (m / (128 * q)).primeCounting
    · rw [Nat.cast_sub hle]
    · have : (m / (128 * q)).primeCounting - (qmax + 1) = 0 := by omega
      rw [this, Nat.cast_zero]
      have hlt : ((m / (128 * q)).primeCounting : ℝ) < ((qmax + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (m / (128 * q)).primeCounting < qmax + 1)
      linarith
  have hterm : ∀ q ∈ Q,
      (3 / 1024 : ℝ) * (x / Real.log x) * ((1 : ℝ) / (q : ℝ)) - ((qmax + 2 : ℕ) : ℝ) ≤
        ((m / (128 * q)).primeCounting : ℝ) - ((qmax + 1 : ℕ) : ℝ) := by
    intro q hqQ
    have hq_p := (hQ_odd q hqQ).1
    have hq3 : 3 ≤ q := by have := hq_p.two_le; have := (hQ_odd q hqQ).2; omega
    have hq_le : q ≤ qmax := by
      have : q ≤ Q.sup id := Finset.le_sup (f := id) hqQ
      omega
    have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
    have hq_le_r : (q : ℝ) ≤ (qmax : ℝ) := by exact_mod_cast hq_le
    set nq : ℕ := m / (128 * q)
    have hnq_ge4 : 4 ≤ nq := by
      have hmul_le : 4 * (128 * q) ≤ m := by
        have hr : ((4 * (128 * q) : ℕ) : ℝ) < (m : ℝ) := by
          push_cast at hx_qmax ⊢
          linarith
        have hlt_n : 4 * (128 * q) < m := by exact_mod_cast hr
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
    have hnq_sub : (3 / 4 : ℝ) * (x / (128 * (q : ℝ))) ≤ ((nq - 1 : ℕ) : ℝ) := by
      have hdiv_nat : m ≤ 128 * q * nq + 128 * q := by
        have h1 : m % (128 * q) + 128 * q * nq = m := Nat.mod_add_div m (128 * q)
        have h2 : m % (128 * q) < 128 * q := Nat.mod_lt m (by omega)
        linarith
      have hdiv_r : (m : ℝ) ≤ 128 * (q : ℝ) * (nq : ℝ) + 128 * (q : ℝ) := by exact_mod_cast hdiv_nat
      have hsub_cast : ((nq - 1 : ℕ) : ℝ) = (nq : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ nq), Nat.cast_one]
      rw [hsub_cast]
      have h128q : (0 : ℝ) < 128 * (q : ℝ) := by positivity
      have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hkey : (3 / 4 : ℝ) * x ≤ 128 * (q : ℝ) * ((nq : ℝ) - 1) := by
        push_cast at hx_qmax
        nlinarith
      rw [show (3 / 4 : ℝ) * (x / (128 * (q : ℝ))) = ((3 / 4 : ℝ) * x) / (128 * (q : ℝ)) by ring,
        div_le_iff₀ h128q]
      linarith
    have hlog_nq_pos : 0 < Real.log (nq : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < nq))
    have hlog_nq_le : Real.log (nq : ℝ) ≤ Real.log x := by
      have hnq_le_m : nq ≤ m := Nat.div_le_self m (128 * q)
      have hnq_le_x : (nq : ℝ) ≤ x := le_trans (by exact_mod_cast hnq_le_m) hm_le
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < nq)) hnq_le_x
    have hcheb := o111291_chebyshev_lower hnq_ge4
    have hlog2 := o111291_log_two_gt_half
    have hstep1 : (3 / 1024 : ℝ) * (x / Real.log x) * ((1 : ℝ) / (q : ℝ)) ≤
        ((nq - 1 : ℕ) : ℝ) * Real.log 2 / Real.log (nq : ℝ) := by
      have hnum : (3 / 1024 : ℝ) * x * ((1 : ℝ) / (q : ℝ)) ≤ ((nq - 1 : ℕ) : ℝ) * Real.log 2 := by
        have hlhs : (3 / 1024 : ℝ) * x * ((1 : ℝ) / (q : ℝ)) =
            (3 / 4 : ℝ) * (x / (128 * (q : ℝ))) * (1 / 2 : ℝ) := by ring
        rw [hlhs]
        have hpos_left : (0 : ℝ) ≤ (3 / 4 : ℝ) * (x / (128 * (q : ℝ))) := by positivity
        calc (3 / 4 : ℝ) * (x / (128 * (q : ℝ))) * (1 / 2 : ℝ)
            ≤ ((nq - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hnq_sub (by norm_num)
          _ ≤ ((nq - 1 : ℕ) : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2.le (by positivity)
      have hlhs2 : (3 / 1024 : ℝ) * (x / Real.log x) * ((1 : ℝ) / (q : ℝ)) =
          ((3 / 1024 : ℝ) * x * ((1 : ℝ) / (q : ℝ))) / Real.log x := by ring
      rw [hlhs2]
      calc ((3 / 1024 : ℝ) * x * ((1 : ℝ) / (q : ℝ))) / Real.log x
          ≤ (((nq - 1 : ℕ) : ℝ) * Real.log 2) / Real.log x :=
            div_le_div_of_nonneg_right hnum hlogx_pos.le
        _ ≤ (((nq - 1 : ℕ) : ℝ) * Real.log 2) / Real.log (nq : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog_nq_pos hlog_nq_le
    push_cast
    linarith
  have hsum_ge : (3 / 1024 : ℝ) * (x / Real.log x) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) - C ≤
      (countRefactorableNat m : ℝ) := by
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    exact le_trans h1 hcard_r
  have hslope : (75 / 128 : ℝ) * (x / Real.log x) - C ≤ (countRefactorableNat m : ℝ) := by
    have hxlog_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
    have hmul : (3 / 1024 : ℝ) * (x / Real.log x) * 200 ≤
        (3 / 1024 : ℝ) * (x / Real.log x) * (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hQ_sum.le (by positivity)
    linarith
  have hC_le : C ≤ (11 / 128 : ℝ) * (x / Real.log x) := by
    have hC_nn : 0 ≤ C := by positivity
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hsqrt_ge : 2 * A ≤ Real.sqrt x := by
      have h1 := Real.sqrt_le_sqrt hx_A
      rwa [Real.sqrt_sq (by linarith : 0 ≤ 2 * A)] at h1
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := o111291_log_le_two_sqrt hx_pos
    have hAx : A * Real.log x ≤ x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      calc A * Real.log x ≤ A * (2 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hlog_le hA_pos.le
        _ = (2 * A) * Real.sqrt x := by ring
        _ ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg x)
        _ = x := hsq
    have hClog : C * Real.log x ≤ (11 / 128 : ℝ) * x := by
      have hA_def : (11 / 128 : ℝ) * A = C + 1 := by dsimp only [A]; ring
      have : (C + 1) * Real.log x ≤ (11 / 128 : ℝ) * x := by
        calc (C + 1) * Real.log x = (11 / 128 : ℝ) * (A * Real.log x) := by rw [← hA_def]; ring
          _ ≤ (11 / 128 : ℝ) * x := mul_le_mul_of_nonneg_left hAx (by norm_num)
      linarith
    rw [show (11 / 128 : ℝ) * (x / Real.log x) = ((11 / 128 : ℝ) * x) / Real.log x by ring,
      le_div_iff₀ hlogx_pos]
    exact hClog
  have hgoal : x / (2 * Real.log x) = (64 / 128 : ℝ) * (x / Real.log x) := by ring
  linarith

end OpenProofs.OeisA111291
