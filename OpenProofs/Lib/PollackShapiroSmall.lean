import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OpenProofs.Lib.ChebyshevExplicit

/-!
# Verified Small-Range Proof of `2 log A₁(n) + 2 log 2 ≤ log (n !)` for `4 ≤ n ≤ 15000`

Here `A₁(n)` is the `p ≡ 1 (mod 4)` part of `n !`:
`logA1 n = ∑_{p ≤ n, p prime, p ≡ 1 (mod 4)} v_p(n !) * log p`.

We verify:
- `4 ≤ n ≤ 30` by exact natural-number arithmetic (`4 * A₁(n)^2 ≤ n !`).
- `30 ≤ n ≤ 15000` via 39 checkpoints (split into 3 fast batches) using scale-6 integer
  `log₂` bounds (`2^l ≤ p^6 < 2^(l+1)`) and the elementary step bound
  `margin(n) ≥ margin(N₁) - (n - N₁) * log N₂`.
-/

open Finset Real
open scoped Nat

namespace OpenProofs.Lib.PollackShapiroSmall

/-! ## Section 1: `logA1`, factorial decomposition, and checkpoint step bound -/

/-- The `p ≡ 1 (mod 4)` contribution to `log (n !)`. -/
noncomputable def logA1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 1),
    ((n !).factorization p : ℝ) * Real.log (p : ℝ)

/-- The `p ≡ 3 (mod 4)` contribution to `log (n !)`. -/
noncomputable def logA3 (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 3),
    ((n !).factorization p : ℝ) * Real.log (p : ℝ)

/-- Margin `log (n !) - 2 log A₁(n) - 2 log 2`. We prove this is `≥ 0` for `n ≥ 4`. -/
noncomputable def psMargin (n : ℕ) : ℝ :=
  Real.log ((n ! : ℕ) : ℝ) - 2 * logA1 n - 2 * Real.log 2

lemma log_eq_sum_factorization {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod := Nat.prod_factorization_pow_eq_self hm
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  conv_lhs => rw [← hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast (pow_pos hpp.pos _).ne'

lemma primeFactors_factorial_eq (n : ℕ) :
    (n !).primeFactors = (Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_Icc, ne_eq, Nat.factorial_ne_zero,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hpn⟩

lemma log_factorial_decomp (n : ℕ) (hn : 2 ≤ n) :
    Real.log ((n ! : ℕ) : ℝ) =
      ((n !).factorization 2 : ℝ) * Real.log 2 + logA3 n + logA1 n := by
  rw [log_eq_sum_factorization (Nat.factorial_ne_zero n), primeFactors_factorial_eq]
  let P := (Icc 1 n).filter Nat.Prime
  let P2 := ({2} : Finset ℕ)
  let P3 := (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 3)
  let P1 := (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 1)
  have hpart : P = P2 ∪ (P3 ∪ P1) := by
    ext p
    simp only [P, P2, P3, P1, mem_filter, mem_Icc, mem_union, mem_singleton]
    constructor
    · rintro ⟨⟨h1, hpn⟩, hp⟩
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact Or.inl rfl
      · right
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h4 | h4
        · exact Or.inr ⟨⟨h1, hpn⟩, hp, h4⟩
        · exact Or.inl ⟨⟨h1, hpn⟩, hp, h4⟩
    · rintro (rfl | ⟨⟨h1, hpn⟩, hp, _⟩ | ⟨⟨h1, hpn⟩, hp, _⟩)
      · exact ⟨⟨by omega, hn⟩, Nat.prime_two⟩
      · exact ⟨⟨h1, hpn⟩, hp⟩
      · exact ⟨⟨h1, hpn⟩, hp⟩
  have hd2 : Disjoint P2 (P3 ∪ P1) := by
    rw [Finset.disjoint_left]
    intro p hp2 hp31
    simp only [P2, P3, P1, mem_singleton, mem_union, mem_filter] at hp2 hp31
    subst hp2
    rcases hp31 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hd31 : Disjoint P3 P1 := by
    rw [Finset.disjoint_left]
    intro p hp3 hp1
    simp only [P3, P1, mem_filter] at hp3 hp1
    omega
  change ∑ p ∈ P, ((n !).factorization p : ℝ) * Real.log (p : ℝ) = _
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd31]
  simp only [P2, Finset.sum_singleton, Nat.cast_ofNat]
  unfold logA3 logA1
  ring

lemma psMargin_eq_decomp {n : ℕ} (hn : 2 ≤ n) :
    psMargin n =
      (((n !).factorization 2 : ℝ) - 2) * Real.log 2 + logA3 n - logA1 n := by
  unfold psMargin
  rw [log_factorial_decomp n hn]
  ring

/-- Single-step lower bound: `psMargin (k + 1) ≥ psMargin k - log (k + 1)`. -/
lemma psMargin_succ_ge (k : ℕ) :
    psMargin k - Real.log ((k + 1 : ℕ) : ℝ) ≤ psMargin (k + 1) := by
  have hfac : Real.log (((k + 1) ! : ℕ) : ℝ) - Real.log ((k ! : ℕ) : ℝ) =
      Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring
  have hA1_diff : logA1 (k + 1) - logA1 k ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    unfold logA1
    have hsub : (Icc 1 k).filter (fun p => p.Prime ∧ p % 4 = 1) ⊆
        (Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1) :=
      filter_subset_filter _ (Icc_subset_Icc_right (Nat.le_succ k))
    have hzero : ∑ p ∈ (Icc 1 k).filter (fun p => p.Prime ∧ p % 4 = 1),
          ((k !).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1),
          ((k !).factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_subset hsub fun p hp hp' => ?_
      simp only [mem_filter, mem_Icc] at hp hp'
      have hgt : k < p := by
        by_contra hle
        exact hp' ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      rw [Nat.factorization_factorial_eq_zero_of_lt hgt]
      simp
    rw [hzero, ← Finset.sum_sub_distrib]
    have hterm : ∑ p ∈ (Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1),
          ((((k + 1) !).factorization p : ℝ) * Real.log (p : ℝ) -
            ((k !).factorization p : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ (Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1),
          ((k + 1).factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
      ring
    rw [hterm]
    have hle_pf : ∑ p ∈ (Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1),
          ((k + 1).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ (k + 1).primeFactors, ((k + 1).factorization p : ℝ) * Real.log (p : ℝ) := by
      calc ∑ p ∈ (Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1),
              ((k + 1).factorization p : ℝ) * Real.log (p : ℝ)
          = ∑ p ∈ ((Icc 1 (k + 1)).filter (fun p => p.Prime ∧ p % 4 = 1)).filter
              (fun p => p ∈ (k + 1).primeFactors),
              ((k + 1).factorization p : ℝ) * Real.log (p : ℝ) := by
            refine (Finset.sum_subset (filter_subset _ _) fun p hp hp' => ?_).symm
            have hnot : p ∉ (k + 1).primeFactors := fun h => hp' (mem_filter.mpr ⟨hp, h⟩)
            have hp_prime : p.Prime := (mem_filter.mp hp).2.1
            have hndvd : ¬ p ∣ (k + 1) := by
              intro hdvd
              exact hnot (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.succ_ne_zero k⟩)
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
            simp
        _ ≤ ∑ p ∈ (k + 1).primeFactors, ((k + 1).factorization p : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
              fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    rw [← log_eq_sum_factorization (Nat.succ_ne_zero k)] at hle_pf
    exact hle_pf
  unfold psMargin
  linarith

/-- Block checkpoint step: for `n1 ≤ n ≤ n2`, `psMargin n1 - (n2 - n1) * log n2 ≤ psMargin n`. -/
lemma psMargin_block_ge {n1 n n2 : ℕ} (h1 : n1 ≤ n) (h2 : n ≤ n2) :
    psMargin n1 - ((n2 - n1 : ℕ) : ℝ) * Real.log (n2 : ℝ) ≤ psMargin n := by
  have hstep : psMargin n1 - ((n - n1 : ℕ) : ℝ) * Real.log (n2 : ℝ) ≤ psMargin n := by
    induction n, h1 using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk2 : k ≤ n2 := by omega
      have ih' := ih hk2
      have hsucc := psMargin_succ_ge k
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (n2 : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2)
      have hsub : ((k + 1 - n1 : ℕ) : ℝ) = ((k - n1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k + 1 - n1 = (k - n1) + 1 by omega)
      rw [hsub]
      linarith
  have hle : ((n - n1 : ℕ) : ℝ) ≤ ((n2 - n1 : ℕ) : ℝ) := by exact_mod_cast (show n - n1 ≤ n2 - n1 by omega)
  have hlog0 : 0 ≤ Real.log (n2 : ℝ) := Real.log_natCast_nonneg n2
  nlinarith

/-! ## Section 2: Computable Legendre valuation `vpAux` and exact check for `4 ≤ n ≤ 30` -/

/-- Legendre sum `∑_{i=1}^f ⌊n / p^i⌋`, via `Nat.rec`. -/
def vpAux (f n p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0)
    (fun _ ih n => if n < p then 0 else n / p + ih (n / p))
    f n

lemma vpAux_zero (n p : ℕ) : vpAux 0 n p = 0 := rfl

lemma vpAux_succ (f n p : ℕ) :
    vpAux (f + 1) n p = if n < p then 0 else n / p + vpAux f (n / p) p := rfl

lemma vpAux_eq_sum (f n p : ℕ) (_hp : 2 ≤ p) :
    vpAux f n p = ∑ i ∈ Ico 1 (f + 1), n / p ^ i := by
  induction f generalizing n with
  | zero => simp [vpAux_zero]
  | succ f ih =>
    rw [vpAux_succ]
    by_cases hn : n < p
    · simp only [hn, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
      have hlt : n < p ^ i := lt_of_lt_of_le hn (Nat.le_self_pow (by omega) p)
      exact Nat.div_eq_of_lt hlt
    · simp only [hn, ↓reduceIte, ih (n / p)]
      have hsplit : Ico 1 (f + 1 + 1) = insert 1 (Ico 2 (f + 2)) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      · simp
      · refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico] at hi ⊢; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; simp only [mem_Ico] at hj; exact ⟨j - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _
          rw [Nat.div_div_eq_div_mul, pow_succ']

lemma vpAux_eq_factorization {n p : ℕ} (hp : p.Prime) (hn : n < 2 ^ 15) :
    vpAux 15 n p = (n !).factorization p := by
  rw [vpAux_eq_sum 15 n p hp.two_le]
  symm
  apply Nat.factorization_factorial hp
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [Nat.log_lt_iff_lt_pow hp.one_lt hn0]
    calc n < 2 ^ 15 := hn
      _ ≤ p ^ 15 := Nat.pow_le_pow_left hp.two_le 15
      _ < p ^ 16 := Nat.pow_lt_pow_right hp.one_lt (by norm_num)

/-- Exact `A₁(n)` for `n ≤ 30` (the only primes `≤ 30` with `p ≡ 1 (mod 4)` are `5, 13, 17, 29`). -/
def A1Small30 (n : ℕ) : ℕ :=
  5 ^ vpAux 15 n 5 * 13 ^ vpAux 15 n 13 * 17 ^ vpAux 15 n 17 * 29 ^ vpAux 15 n 29

lemma check_small_4_30 : ∀ n : Fin 31, 4 ≤ n.val → 4 * (A1Small30 n.val) ^ 2 ≤ n.val ! := by
  decide

lemma psMargin_nonneg_of_le_30 {n : ℕ} (h4 : 4 ≤ n) (h30 : n ≤ 30) : 0 ≤ psMargin n := by
  have hnat : 4 * (A1Small30 n) ^ 2 ≤ n ! := check_small_4_30 ⟨n, by omega⟩ h4
  have hA1_eq : Real.log (A1Small30 n : ℝ) = logA1 n := by
    have hset : (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 1) ⊆ ({5, 13, 17, 29} : Finset ℕ) := by
      intro p hp
      simp only [mem_filter, mem_Icc] at hp
      have hp30 : p ≤ 30 := hp.1.2.trans h30
      have hfin : ∀ q : Fin 31, q.val.Prime → q.val % 4 = 1 →
          q.val ∈ ({5, 13, 17, 29} : Finset ℕ) := by decide
      exact hfin ⟨p, by omega⟩ hp.2.1 hp.2.2
    have hlogA1 : logA1 n = ∑ p ∈ ({5, 13, 17, 29} : Finset ℕ),
        ((n !).factorization p : ℝ) * Real.log (p : ℝ) := by
      unfold logA1
      refine Finset.sum_subset hset fun p hp hp' => ?_
      simp only [mem_filter, mem_Icc] at hp'
      have hp_p : p.Prime ∧ p % 4 = 1 := by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide
      have hgt : n < p := by
        by_contra hle; push Not at hle
        exact hp' ⟨⟨hp_p.1.one_le, hle⟩, hp_p⟩
      rw [Nat.factorization_factorial_eq_zero_of_lt hgt]
      simp
    rw [hlogA1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have h5 := vpAux_eq_factorization (n := n) (p := 5) (by decide) (by omega)
    have h13 := vpAux_eq_factorization (n := n) (p := 13) (by decide) (by omega)
    have h17 := vpAux_eq_factorization (n := n) (p := 17) (by decide) (by omega)
    have h29 := vpAux_eq_factorization (n := n) (p := 29) (by decide) (by omega)
    unfold A1Small30
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, h5, h13, h17, h29]
    ring
  have hR : (4 : ℝ) * (A1Small30 n : ℝ) ^ 2 ≤ ((n ! : ℕ) : ℝ) := by exact_mod_cast hnat
  have hA1_pos : (0 : ℝ) < (A1Small30 n : ℝ) := by unfold A1Small30; positivity
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hA1_eq,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  unfold psMargin
  linarith

/-! ## Section 3: Fast O(1)-depth `bitLen`, early-exit primality, and batched checkpoints -/

/-- Fast 7-step exact floor of `log₂ n` via halving the bit-width (`2^6, ..., 2^0`), via `Nat.rec`. -/
def bitLenPow2 (m n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0)
    (fun m ih n =>
      let k := 2 ^ m
      if 2 ^ k ≤ n then k + ih (n / 2 ^ k)
      else ih n)
    m n

lemma bitLenPow2_zero (n : ℕ) : bitLenPow2 0 n = 0 := rfl

lemma bitLenPow2_succ (m n : ℕ) :
    bitLenPow2 (m + 1) n =
      (let k := 2 ^ m
       if 2 ^ k ≤ n then k + bitLenPow2 m (n / 2 ^ k)
       else bitLenPow2 m n) := rfl

def bitLen128 (n : ℕ) : ℕ := bitLenPow2 7 n

lemma bitLenPow2_spec (m n : ℕ) (h1 : 1 ≤ n) (h2 : n < 2 ^ (2 ^ m)) :
    2 ^ bitLenPow2 m n ≤ n ∧ n < 2 ^ (bitLenPow2 m n + 1) := by
  induction m generalizing n with
  | zero =>
    have hn1 : n = 1 := by simp at h2; omega
    subst hn1
    simp [bitLenPow2_zero]
  | succ m ih =>
    rw [bitLenPow2_succ]
    dsimp only
    set k := 2 ^ m
    have h2k : 2 ^ (m + 1) = k + k := by dsimp [k]; rw [pow_succ]; omega
    rw [h2k] at h2
    by_cases hle : 2 ^ k ≤ n
    · simp only [hle, ↓reduceIte]
      have hpos : 0 < 2 ^ k := by positivity
      have hm1 : 1 ≤ n / 2 ^ k := Nat.div_pos hle hpos
      have hm2 : n / 2 ^ k < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add]
        exact h2
      obtain ⟨hlo, hhi⟩ := ih (n / 2 ^ k) hm1 hm2
      constructor
      · rw [pow_add]
        exact (Nat.mul_le_mul_left (2 ^ k) hlo).trans (Nat.mul_div_le n (2 ^ k))
      · rw [show k + bitLenPow2 m (n / 2 ^ k) + 1 = k + (bitLenPow2 m (n / 2 ^ k) + 1) by omega,
          pow_add]
        have hlt : n < 2 ^ k * (n / 2 ^ k + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
          exact Nat.lt_div_mul_add hpos
        exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (2 ^ k) hhi)
    · simp only [hle, ↓reduceIte]
      push Not at hle
      exact ih n h1 hle

lemma bitLen128_spec {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 2 ^ 128) :
    2 ^ bitLen128 n ≤ n ∧ n < 2 ^ (bitLen128 n + 1) :=
  bitLenPow2_spec 7 n h1 (by simpa using h2)

/-- Scale-6 integer `log₂` bounds valid up to `15000` (`15000^6 < 2^128`). -/
def log2Lo6Big (p : ℕ) : ℕ := bitLen128 (p ^ 6)
def log2Hi6Big (p : ℕ) : ℕ := bitLen128 (p ^ 6) + 1

lemma log2Lo6Big_le_log {p : ℕ} (hp1 : 1 ≤ p) (hp_le : p ≤ 15000) :
    (log2Lo6Big p : ℝ) * (Real.log 2 / 6) ≤ Real.log (p : ℝ) := by
  have h1 : 1 ≤ p ^ 6 := one_le_pow₀ hp1
  have h2 : p ^ 6 < 2 ^ 128 := by
    have : p ^ 6 ≤ 15000 ^ 6 := Nat.pow_le_pow_left hp_le 6
    omega
  have hlo : (2 : ℝ) ^ (log2Lo6Big p) ≤ (p : ℝ) ^ 6 := by
    exact_mod_cast (bitLen128_spec h1 h2).1
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma log_le_log2Hi6Big {p : ℕ} (hp1 : 1 ≤ p) (hp_le : p ≤ 15000) :
    Real.log (p : ℝ) ≤ (log2Hi6Big p : ℝ) * (Real.log 2 / 6) := by
  have h1 : 1 ≤ p ^ 6 := one_le_pow₀ hp1
  have h2 : p ^ 6 < 2 ^ 128 := by
    have : p ^ 6 ≤ 15000 ^ 6 := Nat.pow_le_pow_left hp_le 6
    omega
  have hhi : (p : ℝ) ^ 6 ≤ (2 : ℝ) ^ (log2Hi6Big p) := by
    exact_mod_cast (bitLen128_spec h1 h2).2.le
  have hlog := Real.log_le_log (by positivity) hhi
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- All 31 primes `≤ 127`. Since `131^2 = 17161 > 15000`, every composite `≤ 15000` has a factor here. -/
def smallPrimes130 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

lemma mem_smallPrimes130_prime {p : ℕ} (hp : p ∈ smallPrimes130) : p.Prime := by
  simp only [smallPrimes130, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Binary-tree range checker of depth `d` over `[lo, lo + 2^d)`, via `Nat.rec`. -/
def allTree (P : ℕ → Bool) (d lo : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun lo => P lo)
    (fun d ih lo => ih lo && ih (lo + 2 ^ d))
    d lo

lemma allTree_succ (P : ℕ → Bool) (d lo : ℕ) :
    allTree P (d + 1) lo = (allTree P d lo && allTree P d (lo + 2 ^ d)) := rfl

lemma allTree_spec (P : ℕ → Bool) (d lo : ℕ) (h : allTree P d lo = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ d → P k = true := by
  induction d generalizing lo with
  | zero =>
    intro k h1 h2
    have : k = lo := by omega
    subst this
    exact h
  | succ d ih =>
    rw [allTree_succ] at h
    rw [Bool.and_eq_true] at h
    have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    intro k h1 h2
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo h.1 k h1 hlt
    · exact ih (lo + 2 ^ d) h.2 k (by omega) (by omega)

def isCoveredSmall130 (p : ℕ) : Bool :=
  p < 2 || smallPrimes130.contains p || p % 2 == 0 || p % 3 == 0 || p % 5 == 0 ||
    p % 7 == 0 || p % 11 == 0

lemma allTree_small130 : allTree isCoveredSmall130 7 0 = true := by decide

lemma exists_mem_smallPrimes130 {p : ℕ} (hp : p.Prime) (h127 : p ≤ 127) :
    p ∈ smallPrimes130 := by
  by_contra hnot
  have hcov := allTree_spec isCoveredSmall130 7 0 allTree_small130 p (Nat.zero_le _) (by norm_num; omega)
  unfold isCoveredSmall130 at hcov
  have hge2 : ¬ (p < 2) := by have := hp.two_le; omega
  have hnc : smallPrimes130.contains p = false := by
    rw [List.contains_eq_mem, decide_eq_false hnot]
  simp only [hge2, decide_false, hnc, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with (((h2 | h3) | h5) | h7) | h11
  · have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2)).symm
    subst this; exact hnot (by decide)
  · have : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h3)).symm
    subst this; exact hnot (by decide)
  · have : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h5)).symm
    subst this; exact hnot (by decide)
  · have : p = 7 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h7)).symm
    subst this; exact hnot (by decide)
  · have : p = 11 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h11)).symm
    subst this; exact hnot (by decide)

/-- Early-exit trial division: stops once `p * p > q`, via `List.rec`. -/
def hasDivSq (ps : List ℕ) (q : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool)
    false
    (fun p _ ih => if q < p * p then false else if q % p == 0 then true else ih)
    ps

lemma hasDivSq_nil (q : ℕ) : hasDivSq [] q = false := rfl

lemma hasDivSq_cons (p : ℕ) (ps : List ℕ) (q : ℕ) :
    hasDivSq (p :: ps) q = (if q < p * p then false else if q % p == 0 then true else hasDivSq ps q) := rfl

lemma hasDivSq_true {ps : List ℕ} {q : ℕ} (h : hasDivSq ps q = true) :
    ∃ p ∈ ps, p * p ≤ q ∧ p ∣ q := by
  induction ps with
  | nil => simp [hasDivSq_nil] at h
  | cons a as ih =>
    rw [hasDivSq_cons] at h
    by_cases hsq : q < a * a
    · simp [hsq] at h
    · simp only [hsq, ↓reduceIte] at h
      by_cases hmod : q % a = 0
      · exact ⟨a, List.mem_cons_self, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
      · simp only [beq_iff_eq, hmod, ↓reduceIte] at h
        obtain ⟨p, hp, hpsq, hpdvd⟩ := ih h
        exact ⟨p, List.mem_cons_of_mem a hp, hpsq, hpdvd⟩

lemma hasDivSq_false {ps : List ℕ} {q : ℕ} (hsort : ps.Pairwise (· ≤ ·))
    (h : hasDivSq ps q = false) :
    ∀ p ∈ ps, p * p ≤ q → ¬ p ∣ q := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hsort
    rw [hasDivSq_cons] at h
    by_cases hsq : q < a * a
    · intro p hp hpsq
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · have hap : a ≤ p := hsort.1 p hp'
        have : a * a ≤ p * p := Nat.mul_le_mul hap hap
        omega
    · simp only [hsq, ↓reduceIte] at h
      by_cases hmod : q % a = 0
      · simp [hmod] at h
      · simp only [beq_iff_eq, hmod, ↓reduceIte] at h
        intro p hp hpsq
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
        · exact ih hsort.2 h p hp' hpsq

lemma smallPrimes130_pairwise : smallPrimes130.Pairwise (· ≤ ·) := by decide

def isPrime15k (q : ℕ) : Bool :=
  if q < 2 then false else !hasDivSq smallPrimes130 q

lemma isPrime15k_iff {q : ℕ} (hq : q ≤ 15000) : isPrime15k q = true ↔ q.Prime := by
  unfold isPrime15k
  by_cases hq2 : q < 2
  · simp only [hq2, ↓reduceIte, Bool.false_eq_true, false_iff]
    interval_cases q <;> decide
  · simp only [hq2, ↓reduceIte, Bool.not_eq_true']
    constructor
    · intro hfalse
      have hndvd := hasDivSq_false smallPrimes130_pairwise hfalse
      by_contra hnp
      have hmf := Nat.minFac_prime (by omega : q ≠ 1)
      have hmf_sq : q.minFac * q.minFac ≤ q := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_127 : q.minFac ≤ 127 := by nlinarith
      exact hndvd q.minFac (exists_mem_smallPrimes130 hmf hmf_127) hmf_sq (Nat.minFac_dvd q)
    · intro hqp
      by_contra hne
      have htrue : hasDivSq smallPrimes130 q = true := by
        cases h : hasDivSq smallPrimes130 q <;> simp_all
      obtain ⟨p, hp_mem, hpsq, hpdvd⟩ := hasDivSq_true htrue
      have hp_prime : p.Prime := mem_smallPrimes130_prime hp_mem
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hqp).mp hpdvd
      subst heq
      have hp2 : 2 ≤ p := hp_prime.two_le
      nlinarith

/-- Contribution of an odd integer `p` to the scale-6 lower bound on `psMargin N`. -/
def primeContrib (N p : ℕ) : ℤ :=
  if p ≤ N && isPrime15k p then
    if p % 4 == 3 then (vpAux 15 N p : ℤ) * (log2Lo6Big p : ℤ)
    else if p % 4 == 1 then -((vpAux 15 N p : ℤ) * (log2Hi6Big p : ℤ))
    else 0
  else 0

/-- Sparse vector of contributions (`none` represents the all-zero vector, skipping composites in O(1)). -/
def primeContribVecOpt (maxN : ℕ) (Ns : List ℕ) (p : ℕ) : Option (List ℤ) :=
  if p ≤ maxN && isPrime15k p then
    if p % 4 == 3 then
      let b := log2Lo6Big p
      some (Ns.map fun N => if p ≤ N then (vpAux 15 N p : ℤ) * (b : ℤ) else 0)
    else if p % 4 == 1 then
      let b := log2Hi6Big p
      some (Ns.map fun N => if p ≤ N then -((vpAux 15 N p : ℤ) * (b : ℤ)) else 0)
    else none
  else none

def mergeOptVec : Option (List ℤ) → Option (List ℤ) → Option (List ℤ)
  | none, r => r
  | l, none => l
  | some l, some r => some (List.zipWith (· + ·) l r)

/-- Sparse depth-`d` binary-tree vector sum over odd `2 * j + 1`, `j ∈ [lo, lo + 2^d)`, via `Nat.rec`. -/
def treeSumOpt (maxN : ℕ) (Ns : List ℕ) (d lo : ℕ) : Option (List ℤ) :=
  Nat.rec (motive := fun _ => ℕ → Option (List ℤ))
    (fun lo => primeContribVecOpt maxN Ns (2 * lo + 1))
    (fun d ih lo =>
      if 2 * lo + 1 > maxN then none
      else mergeOptVec (ih lo) (ih (lo + 2 ^ d)))
    d lo

lemma treeSumOpt_zero (maxN : ℕ) (Ns : List ℕ) (lo : ℕ) :
    treeSumOpt maxN Ns 0 lo = primeContribVecOpt maxN Ns (2 * lo + 1) := rfl

lemma treeSumOpt_succ (maxN : ℕ) (Ns : List ℕ) (d lo : ℕ) :
    treeSumOpt maxN Ns (d + 1) lo =
      if 2 * lo + 1 > maxN then none
      else mergeOptVec (treeSumOpt maxN Ns d lo) (treeSumOpt maxN Ns d (lo + 2 ^ d)) := rfl

def evalOpt (Ns : List ℕ) : Option (List ℤ) → List ℤ
  | none => Ns.map fun _ => 0
  | some v => v

lemma primeContribVecOpt_length (maxN : ℕ) (Ns : List ℕ) (p : ℕ) :
    (evalOpt Ns (primeContribVecOpt maxN Ns p)).length = Ns.length := by
  unfold primeContribVecOpt
  by_cases h1 : (p ≤ maxN && isPrime15k p) = true
  · rw [if_pos h1]
    by_cases h3 : (p % 4 == 3) = true
    · rw [if_pos h3]; simp [evalOpt]
    · rw [if_neg h3]
      by_cases h1m : (p % 4 == 1) = true
      · rw [if_pos h1m]; simp [evalOpt]
      · rw [if_neg h1m]; simp [evalOpt]
  · rw [if_neg h1]; simp [evalOpt]

lemma primeContribVecOpt_spec (maxN : ℕ) (Ns : List ℕ) (p : ℕ) :
    (evalOpt Ns (primeContribVecOpt maxN Ns p)).length = Ns.length ∧
    ∀ (i : ℕ) (hi : i < Ns.length), Ns[i] ≤ maxN →
      (evalOpt Ns (primeContribVecOpt maxN Ns p))[i]'(by rw [primeContribVecOpt_length]; exact hi) =
        primeContrib Ns[i] p := by
  refine ⟨primeContribVecOpt_length maxN Ns p, fun i hi hN => ?_⟩
  have hlen := primeContribVecOpt_length maxN Ns p
  suffices hopt : (evalOpt Ns (primeContribVecOpt maxN Ns p))[i]? = some (primeContrib Ns[i] p) by
    rw [List.getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  unfold primeContribVecOpt primeContrib
  by_cases hpN : p ≤ Ns[i]
  · have hpm : p ≤ maxN := hpN.trans hN
    by_cases hpr : isPrime15k p = true
    · have hc1 : (decide (p ≤ maxN) && isPrime15k p) = true := by simp [hpm, hpr]
      have hc2 : (decide (p ≤ Ns[i]) && isPrime15k p) = true := by simp [hpN, hpr]
      rw [if_pos hc1, if_pos hc2]
      by_cases h3 : (p % 4 == 3) = true
      · rw [if_pos h3, if_pos h3]; simp [evalOpt, List.getElem?_eq_getElem hi, hpN]
      · rw [if_neg h3, if_neg h3]
        by_cases h1m : (p % 4 == 1) = true
        · rw [if_pos h1m, if_pos h1m]; simp [evalOpt, List.getElem?_eq_getElem hi, hpN]
        · rw [if_neg h1m, if_neg h1m]; simp [evalOpt, hi]
    · have hf : isPrime15k p = false := Bool.eq_false_iff.mpr hpr
      have hc1 : ¬ (decide (p ≤ maxN) && isPrime15k p) = true := by simp [hf]
      have hc2 : ¬ (decide (p ≤ Ns[i]) && isPrime15k p) = true := by simp [hf]
      rw [if_neg hc1, if_neg hc2]
      simp [evalOpt, hi]
  · have hf : decide (p ≤ Ns[i]) = false := decide_eq_false hpN
    have hc2 : ¬ (decide (p ≤ Ns[i]) && isPrime15k p) = true := by simp [hf]
    rw [if_neg hc2]
    by_cases h1 : (decide (p ≤ maxN) && isPrime15k p) = true
    · rw [if_pos h1]
      by_cases h3 : (p % 4 == 3) = true
      · rw [if_pos h3]; simp [evalOpt, List.getElem?_eq_getElem hi, hpN]
      · rw [if_neg h3]
        by_cases h1m : (p % 4 == 1) = true
        · rw [if_pos h1m]; simp [evalOpt, List.getElem?_eq_getElem hi, hpN]
        · rw [if_neg h1m]; simp [evalOpt, hi]
    · rw [if_neg h1]; simp [evalOpt, hi]

lemma evalOpt_merge (Ns : List ℕ) (a b : Option (List ℤ))
    (ha : (evalOpt Ns a).length = Ns.length) (hb : (evalOpt Ns b).length = Ns.length) :
    (evalOpt Ns (mergeOptVec a b)).length = Ns.length ∧
    ∀ (i : ℕ) (hi : i < Ns.length),
      (evalOpt Ns (mergeOptVec a b))[i]'(by
        cases a <;> cases b <;> simp_all [mergeOptVec, evalOpt]) =
        (evalOpt Ns a)[i]'(by omega) + (evalOpt Ns b)[i]'(by omega) := by
  cases a with
  | none =>
    cases b with
    | none => simp [mergeOptVec, evalOpt]
    | some vb =>
      simp only [mergeOptVec, evalOpt] at hb ⊢
      refine ⟨hb, fun i hi => by simp⟩
  | some va =>
    cases b with
    | none =>
      simp only [mergeOptVec, evalOpt] at ha ⊢
      refine ⟨ha, fun i hi => by simp⟩
    | some vb =>
      simp only [mergeOptVec, evalOpt] at ha hb ⊢
      refine ⟨by simp [ha, hb], fun i hi => by simp [List.getElem_zipWith]⟩

lemma treeSumOpt_length (maxN : ℕ) (Ns : List ℕ) (d lo : ℕ) :
    (evalOpt Ns (treeSumOpt maxN Ns d lo)).length = Ns.length := by
  induction d generalizing lo with
  | zero => exact (primeContribVecOpt_spec maxN Ns _).1
  | succ d ih =>
    rw [treeSumOpt_succ]
    split_ifs
    · simp [evalOpt]
    · exact (evalOpt_merge Ns _ _ (ih lo) (ih (lo + 2 ^ d))).1

lemma treeSumOpt_getElem (maxN : ℕ) (Ns : List ℕ) (d lo : ℕ) {i : ℕ} (hi : i < Ns.length)
    (hN : Ns[i] ≤ maxN) :
    (evalOpt Ns (treeSumOpt maxN Ns d lo))[i]'(by rw [treeSumOpt_length]; exact hi) =
      ∑ j ∈ Ico lo (lo + 2 ^ d), primeContrib Ns[i] (2 * j + 1) := by
  induction d generalizing lo with
  | zero =>
    simp only [treeSumOpt_zero]
    rw [(primeContribVecOpt_spec maxN Ns (2 * lo + 1)).2 i hi hN]
    simp
  | succ d ih =>
    simp only [treeSumOpt_succ]
    by_cases hgt : 2 * lo + 1 > maxN
    · simp only [hgt, ↓reduceIte, evalOpt, List.getElem_map]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlo : lo ≤ j := (mem_Ico.mp hj).1
      unfold primeContrib
      have hnot : ¬ (2 * j + 1 ≤ Ns[i]) := by omega
      simp [hnot]
    · simp only [hgt, ↓reduceIte]
      have hm := (evalOpt_merge Ns _ _ (treeSumOpt_length maxN Ns d lo)
        (treeSumOpt_length maxN Ns d (lo + 2 ^ d))).2 i hi
      rw [hm, ih lo, ih (lo + 2 ^ d)]
      have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      rw [hpow]
      have hsplit : Ico lo (lo + 2 ^ d + 2 ^ d) =
          Ico lo (lo + 2 ^ d) ∪ Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
        ext x; simp only [mem_Ico, mem_union]; omega
      have hdisj : Disjoint (Ico lo (lo + 2 ^ d)) (Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ico] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]

/-- Three batches of checkpoints covering `[30, 1261]`, `[1261, 4667]`, `[4667, 15000]`. -/
def batch1 : List (ℕ × ℕ) :=
  [(30, 37), (37, 45), (45, 55), (55, 67), (67, 83), (83, 103), (103, 127), (127, 153),
   (153, 186), (186, 225), (225, 272), (272, 329), (329, 393), (393, 468), (468, 554),
   (554, 658), (658, 780), (780, 917), (917, 1075), (1075, 1261)]

def batch2 : List (ℕ × ℕ) :=
  [(1261, 1465), (1465, 1704), (1704, 1982), (1982, 2301), (2301, 2662),
   (2662, 3071), (3071, 3540), (3540, 4070), (4070, 4667)]

def batch3 : List (ℕ × ℕ) :=
  [(4667, 5341), (5341, 6098), (6098, 6959), (6959, 7922), (7922, 9008),
   (9008, 10220), (10220, 11585), (11585, 13109), (13109, 14796), (14796, 15000)]

def checkBatchWithSums (cps : List (ℕ × ℕ)) (sums : List ℤ) : Bool :=
  (cps.zip sums).all fun ((n1, n2), s) =>
    decide (((n2 - n1 : ℕ) : ℤ) * (log2Hi6Big n2 : ℤ) ≤
      6 * ((vpAux 15 n1 2 : ℤ) - 2) + s)

def checkBatch (cps : List (ℕ × ℕ)) (maxN d : ℕ) : Bool :=
  let Ns := cps.map Prod.fst
  checkBatchWithSums cps (evalOpt Ns (treeSumOpt maxN Ns d 0))

lemma checkBatch1_true : checkBatch batch1 1075 10 = true := by decide
lemma checkBatch2_true : checkBatch batch2 4070 11 = true := by decide

-- Split batch3 into 4 fast depth-11 quarters so each `decide` stays well under default heartbeats.
def batch3Ns : List ℕ := batch3.map Prod.fst
def batch3Q0 : List ℤ := [22708, 25652, 29437, 33437, 38740, 43831, 49725, 56098, 63770, 72274]
def batch3Q1 : List ℤ := [-105, -72, 408, 58, -386, -713, -237, -201, -633, -413]
def batch3Q2 : List ℤ := [0, 0, 0, 0, 0, -124, 129, 1185, 658, 658]
def batch3Q3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -617, -455]

lemma batch3_q0_eq : evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 11 0) = batch3Q0 := by decide
lemma batch3_q1_eq : evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 11 2048) = batch3Q1 := by decide
lemma batch3_q2_eq : evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 11 4096) = batch3Q2 := by decide
lemma batch3_q3_eq : evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 11 6144) = batch3Q3 := by decide

def batch3Total : List ℤ :=
  List.zipWith (· + ·) (List.zipWith (· + ·) batch3Q0 batch3Q1)
    (List.zipWith (· + ·) batch3Q2 batch3Q3)

lemma checkBatch3_sums_true : checkBatchWithSums batch3 batch3Total = true := by decide

lemma batch3Ns_le : ∀ j : Fin batch3Ns.length, batch3Ns[j.val] ≤ 14796 := by decide
lemma batch3_lens : batch3Q0.length = 10 ∧ batch3Q1.length = 10 ∧ batch3Q2.length = 10 ∧
    batch3Q3.length = 10 ∧ batch3Ns.length = 10 ∧ batch3Total.length = 10 := by decide

lemma getElem_of_list_eq {α : Type*} {a b : List α} (h : a = b) {i : ℕ}
    (ha : i < a.length) (hb : i < b.length) : b[i]'hb = a[i]'ha := by
  subst h; rfl

lemma checkBatch3_true : checkBatch batch3 14796 13 = true := by
  unfold checkBatch
  change checkBatchWithSums batch3 (evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 13 0)) = true
  obtain ⟨hl0, hl1, hl2, hl3, hlN, hlT⟩ := batch3_lens
  have hlen : (evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 13 0)).length = batch3Total.length := by
    rw [treeSumOpt_length, hlN, hlT]
  have heq : evalOpt batch3Ns (treeSumOpt 14796 batch3Ns 13 0) = batch3Total := by
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    have hi : i < batch3Ns.length := by rw [treeSumOpt_length] at hi1; exact hi1
    have hN : batch3Ns[i]'hi ≤ 14796 := batch3Ns_le ⟨i, hi⟩
    rw [treeSumOpt_getElem 14796 batch3Ns 13 0 hi hN]
    have hi0 : i < batch3Q0.length := by omega
    have hi1' : i < batch3Q1.length := by omega
    have hi2' : i < batch3Q2.length := by omega
    have hi3' : i < batch3Q3.length := by omega
    have hg0 : batch3Q0[i]'hi0 = ∑ j ∈ Ico 0 (0 + 2 ^ 11), primeContrib (batch3Ns[i]'hi) (2 * j + 1) := by
      have he := getElem_of_list_eq batch3_q0_eq (by rw [treeSumOpt_length]; exact hi) hi0
      rw [he, treeSumOpt_getElem 14796 batch3Ns 11 0 hi hN]
    have hg1 : batch3Q1[i]'hi1' = ∑ j ∈ Ico 2048 (2048 + 2 ^ 11), primeContrib (batch3Ns[i]'hi) (2 * j + 1) := by
      have he := getElem_of_list_eq batch3_q1_eq (by rw [treeSumOpt_length]; exact hi) hi1'
      rw [he, treeSumOpt_getElem 14796 batch3Ns 11 2048 hi hN]
    have hg2 : batch3Q2[i]'hi2' = ∑ j ∈ Ico 4096 (4096 + 2 ^ 11), primeContrib (batch3Ns[i]'hi) (2 * j + 1) := by
      have he := getElem_of_list_eq batch3_q2_eq (by rw [treeSumOpt_length]; exact hi) hi2'
      rw [he, treeSumOpt_getElem 14796 batch3Ns 11 4096 hi hN]
    have hg3 : batch3Q3[i]'hi3' = ∑ j ∈ Ico 6144 (6144 + 2 ^ 11), primeContrib (batch3Ns[i]'hi) (2 * j + 1) := by
      have he := getElem_of_list_eq batch3_q3_eq (by rw [treeSumOpt_length]; exact hi) hi3'
      rw [he, treeSumOpt_getElem 14796 batch3Ns 11 6144 hi hN]
    have htot : batch3Total[i]'hi2 =
        (batch3Q0[i]'hi0) + (batch3Q1[i]'hi1') + ((batch3Q2[i]'hi2') + (batch3Q3[i]'hi3')) := by
      simp only [batch3Total, List.getElem_zipWith]
    rw [htot, hg0, hg1, hg2, hg3]
    have hsp1 : Ico 0 (0 + 2 ^ 13) = Ico 0 4096 ∪ Ico 4096 8192 := by
      ext x; simp only [mem_Ico, mem_union]; omega
    have hsp2 : Ico 0 4096 = Ico 0 (0 + 2 ^ 11) ∪ Ico 2048 (2048 + 2 ^ 11) := by
      ext x; simp only [mem_Ico, mem_union]; omega
    have hsp3 : Ico 4096 8192 = Ico 4096 (4096 + 2 ^ 11) ∪ Ico 6144 (6144 + 2 ^ 11) := by
      ext x; simp only [mem_Ico, mem_union]; omega
    have hd1 : Disjoint (Ico 0 4096) (Ico 4096 8192) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Ico 0 (0 + 2 ^ 11)) (Ico 2048 (2048 + 2 ^ 11)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega
    have hd3 : Disjoint (Ico 4096 (4096 + 2 ^ 11)) (Ico 6144 (6144 + 2 ^ 11)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega
    rw [hsp1, Finset.sum_union hd1, hsp2, Finset.sum_union hd2, hsp3, Finset.sum_union hd3]
  have hcongr := congrArg (checkBatchWithSums batch3) heq
  exact hcongr.trans checkBatch3_sums_true

/-- Generic lemma extracting the inequality at index `i` without unfolding `treeSumOpt`. -/
lemma checkBatch_getElem {cps : List (ℕ × ℕ)} {maxN d : ℕ}
    (hchk : checkBatch cps maxN d = true)
    (i : Fin cps.length) (hN : cps[i.val].1 ≤ maxN) :
    ((cps[i.val].2 - cps[i.val].1 : ℕ) : ℤ) * (log2Hi6Big cps[i.val].2 : ℤ) ≤
      6 * ((vpAux 15 cps[i.val].1 2 : ℤ) - 2) +
        ∑ j ∈ Ico 0 (0 + 2 ^ d), primeContrib cps[i.val].1 (2 * j + 1) := by
  unfold checkBatch checkBatchWithSums at hchk
  set Ns := cps.map Prod.fst
  set sums := evalOpt Ns (treeSumOpt maxN Ns d 0)
  have hsums_len : sums.length = cps.length := by
    dsimp [sums, Ns]; rw [treeSumOpt_length, List.length_map]
  have hi_zip : i.val < (cps.zip sums).length := by
    rw [List.length_zip, hsums_len, min_self]; exact i.isLt
  rw [List.all_eq_true] at hchk
  have hpair := hchk _ (List.getElem_mem hi_zip)
  have hget : (cps.zip sums)[i.val]'hi_zip = (cps[i.val], sums[i.val]'(by omega)) := by
    simp [List.getElem_zip]
  rw [hget] at hpair
  simp only [decide_eq_true_eq] at hpair
  have hi_Ns : i.val < Ns.length := by dsimp [Ns]; rw [List.length_map]; exact i.isLt
  have hNs_get : Ns[i.val]'hi_Ns = cps[i.val].1 := by simp [Ns]
  have htree : sums[i.val]'(by omega) =
      ∑ j ∈ Ico 0 (0 + 2 ^ d), primeContrib cps[i.val].1 (2 * j + 1) := by
    dsimp [sums]
    have h := treeSumOpt_getElem maxN Ns d 0 hi_Ns (by rwa [hNs_get])
    rwa [hNs_get] at h
  rwa [htree] at hpair

/-- Generic interval-covering lemma for any contiguous chain of checkpoints. -/
lemma batch_cover (cps : List (ℕ × ℕ)) (lo hi : ℕ)
    (hne : 0 < cps.length)
    (hfirst : cps[0].1 = lo)
    (hlast : (cps[cps.length - 1]'(by omega)).2 = hi)
    (hchain : ∀ j : Fin (cps.length - 1),
      (cps[j.val]'(by omega)).2 = (cps[j.val + 1]'(by omega)).1)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ i : Fin cps.length, cps[i.val].1 ≤ n ∧ n ≤ cps[i.val].2 := by
  suffices h : ∀ k : ℕ, (hk : k < cps.length) → (cps[k]'hk).1 ≤ n →
      ∃ i : Fin cps.length, cps[i.val].1 ≤ n ∧ n ≤ cps[i.val].2 from
    h 0 hne (by simpa [hfirst] using hlo)
  intro k hk
  induction hd : cps.length - 1 - k generalizing k with
  | zero =>
    intro hge
    have hk_eq : k = cps.length - 1 := by omega
    subst hk_eq
    exact ⟨⟨cps.length - 1, hk⟩, hge, by simpa [hlast] using hhi⟩
  | succ m ih =>
    intro hge
    by_cases hn : n ≤ (cps[k]'hk).2
    · exact ⟨⟨k, hk⟩, hge, hn⟩
    · have hk1 : k + 1 < cps.length := by omega
      have hnext : (cps[k + 1]'hk1).1 ≤ n := by
        have := hchain ⟨k, by omega⟩
        dsimp only at this
        omega
      exact ih (k + 1) hk1 (by omega) hnext

/-- For any checkpoint `N` with `2 ≤ N ≤ 14796` and `N < 2 * 2^d`, the tree sum lower-bounds `psMargin N`. -/
lemma psMargin_ge_of_treeSum {N d : ℕ} (hN2 : 2 ≤ N) (hN14 : N ≤ 14796) (hd : N < 2 * 2 ^ d) :
    ((6 * ((vpAux 15 N 2 : ℤ) - 2) +
        ∑ j ∈ Ico 0 (0 + 2 ^ d), primeContrib N (2 * j + 1) : ℤ) : ℝ) * (Real.log 2 / 6) ≤
      psMargin N := by
  rw [psMargin_eq_decomp hN2]
  have hv2 : vpAux 15 N 2 = (N !).factorization 2 :=
    vpAux_eq_factorization Nat.prime_two (by omega)
  have hsum_eq : ∑ j ∈ Ico 0 (0 + 2 ^ d), primeContrib N (2 * j + 1) =
      ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 3),
          ((N !).factorization p : ℤ) * (log2Lo6Big p : ℤ) -
        ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
          ((N !).factorization p : ℤ) * (log2Hi6Big p : ℤ) := by
    let P3 := (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 3)
    let P1 := (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1)
    let f : ℕ → ℤ := fun p =>
      if p % 4 = 3 then ((N !).factorization p : ℤ) * (log2Lo6Big p : ℤ)
      else -(((N !).factorization p : ℤ) * (log2Hi6Big p : ℤ))
    have hdisj : Disjoint P3 P1 := by
      rw [Finset.disjoint_left]; intro p h3 h1; simp only [P3, P1, mem_filter] at h3 h1; omega
    have hRHS : ∑ p ∈ P3, ((N !).factorization p : ℤ) * (log2Lo6Big p : ℤ) -
        ∑ p ∈ P1, ((N !).factorization p : ℤ) * (log2Hi6Big p : ℤ) =
        ∑ p ∈ P3 ∪ P1, f p := by
      rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        have h3 : p % 4 = 3 := (mem_filter.mp hp).2.2
        simp [f, h3]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have h1 : p % 4 = 1 := (mem_filter.mp hp).2.2
        simp [f, show p % 4 ≠ 3 by omega]
    rw [hRHS]
    let S := (Ico 0 (0 + 2 ^ d)).filter (fun j => (2 * j + 1) ∈ P3 ∪ P1)
    have hLHS : ∑ j ∈ Ico 0 (0 + 2 ^ d), primeContrib N (2 * j + 1) =
        ∑ j ∈ S, primeContrib N (2 * j + 1) := by
      refine (Finset.sum_subset (filter_subset _ _) fun j hj hj' => ?_).symm
      have hnot : 2 * j + 1 ∉ P3 ∪ P1 := fun h => hj' (mem_filter.mpr ⟨hj, h⟩)
      unfold primeContrib
      by_cases hle : 2 * j + 1 ≤ N
      · have h15k : 2 * j + 1 ≤ 15000 := by omega
        by_cases hpr : isPrime15k (2 * j + 1) = true
        · exfalso
          have hp : (2 * j + 1).Prime := (isPrime15k_iff h15k).mp hpr
          have hmod : (2 * j + 1) % 4 = 1 ∨ (2 * j + 1) % 4 = 3 := by omega
          apply hnot
          simp only [P3, P1, mem_union, mem_filter, mem_Icc]
          rcases hmod with h1 | h3
          · exact Or.inr ⟨⟨by omega, hle⟩, hp, h1⟩
          · exact Or.inl ⟨⟨by omega, hle⟩, hp, h3⟩
        · have hf : isPrime15k (2 * j + 1) = false := Bool.eq_false_iff.mpr hpr
          simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · have hf : decide (2 * j + 1 ≤ N) = false := decide_eq_false hle
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hLHS]
    refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact (mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; omega
    · intro p hp
      simp only [P3, P1, mem_union, mem_filter, mem_Icc] at hp
      have hodd : p % 2 = 1 := by rcases hp with ⟨_, _, h3⟩ | ⟨_, _, h1⟩ <;> omega
      have hle : p ≤ N := by rcases hp with ⟨⟨_, h⟩, _, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> exact h
      refine ⟨p / 2, ?_, by omega⟩
      simp only [S, mem_filter, mem_Ico]
      refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
      rw [show 2 * (p / 2) + 1 = p by omega]
      simp only [P3, P1, mem_union, mem_filter, mem_Icc]
      exact hp
    · intro j hj
      have hmem := (mem_filter.mp hj).2
      simp only [P3, P1, mem_union, mem_filter, mem_Icc] at hmem
      have hle : 2 * j + 1 ≤ N := by rcases hmem with ⟨⟨_, h⟩, _, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> exact h
      have hp : (2 * j + 1).Prime := by rcases hmem with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
      have hpr : isPrime15k (2 * j + 1) = true := (isPrime15k_iff (by omega)).mpr hp
      have hvp : vpAux 15 N (2 * j + 1) = (N !).factorization (2 * j + 1) :=
        vpAux_eq_factorization hp (by omega)
      have hc : (decide (2 * j + 1 ≤ N) && isPrime15k (2 * j + 1)) = true := by
        simp only [decide_eq_true hle, hpr, Bool.and_self]
      unfold primeContrib
      dsimp only [f]
      rw [if_pos hc, hvp]
      rcases hmem with ⟨_, _, h3⟩ | ⟨_, _, h1⟩
      · have hb3 : ((2 * j + 1) % 4 == 3) = true := beq_iff_eq.mpr h3
        rw [if_pos hb3, if_pos h3]
      · have hne3 : (2 * j + 1) % 4 ≠ 3 := by omega
        have hb3 : ((2 * j + 1) % 4 == 3) = false := beq_false_of_ne hne3
        have hb1 : ((2 * j + 1) % 4 == 1) = true := beq_iff_eq.mpr h1
        rw [if_neg (by simp [hb3]), if_pos hb1, if_neg hne3]
  rw [hsum_eq, hv2]
  push_cast
  have hA3_ge : (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 3),
        ((N !).factorization p : ℝ) * (log2Lo6Big p : ℝ)) * (Real.log 2 / 6) ≤ logA3 N := by
    rw [Finset.sum_mul]
    unfold logA3
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Icc] at hp
    have hlog := log2Lo6Big_le_log hp.1.1 (by omega)
    have hnn : (0 : ℝ) ≤ ((N !).factorization p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hA1_le : logA1 N ≤ (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1),
        ((N !).factorization p : ℝ) * (log2Hi6Big p : ℝ)) * (Real.log 2 / 6) := by
    rw [Finset.sum_mul]
    unfold logA1
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Icc] at hp
    have hlog := log_le_log2Hi6Big hp.1.1 (by omega)
    have hnn : (0 : ℝ) ≤ ((N !).factorization p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : (6 : ℝ) * (((N !).factorization 2 : ℝ) - 2) * (Real.log 2 / 6) =
      (((N !).factorization 2 : ℝ) - 2) * Real.log 2 := by ring
  linarith

/-- Combine batch check + interval coverage to get `0 ≤ psMargin n` on `[lo, hi]`. -/
lemma psMargin_nonneg_of_batch {cps : List (ℕ × ℕ)} {maxN d lo hi : ℕ}
    (hchk : checkBatch cps maxN d = true)
    (hmax : maxN ≤ 14796) (hd : maxN < 2 * 2 ^ d)
    (hb : ∀ i : Fin cps.length, 2 ≤ cps[i.val].1 ∧ cps[i.val].1 ≤ maxN ∧
      1 ≤ cps[i.val].2 ∧ cps[i.val].2 ≤ 15000)
    (hcov : ∀ n, lo ≤ n → n ≤ hi → ∃ i : Fin cps.length, cps[i.val].1 ≤ n ∧ n ≤ cps[i.val].2)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) : 0 ≤ psMargin n := by
  obtain ⟨i, hle1, hle2⟩ := hcov n hlo hhi
  have hbi := hb i
  have hpair := checkBatch_getElem hchk i hbi.2.1
  set n1 := cps[i.val].1
  set n2 := cps[i.val].2
  have hpairR : (((n2 - n1 : ℕ) : ℝ) * (log2Hi6Big n2 : ℝ)) ≤
      ((6 * ((vpAux 15 n1 2 : ℤ) - 2) +
        ∑ j ∈ Ico 0 (0 + 2 ^ d), primeContrib n1 (2 * j + 1) : ℤ) : ℝ) := by
    exact_mod_cast hpair
  have hlog2_pos : 0 ≤ Real.log 2 / 6 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hmul := mul_le_mul_of_nonneg_right hpairR hlog2_pos
  have hmargin1 := psMargin_ge_of_treeSum (d := d) hbi.1 (hbi.2.1.trans hmax) (by omega)
  have hlog_n2 := log_le_log2Hi6Big hbi.2.2.1 hbi.2.2.2
  have hstep_le : ((n2 - n1 : ℕ) : ℝ) * Real.log (n2 : ℝ) ≤
      (((n2 - n1 : ℕ) : ℝ) * (log2Hi6Big n2 : ℝ)) * (Real.log 2 / 6) := by
    have hnn : (0 : ℝ) ≤ ((n2 - n1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hblk := psMargin_block_ge hle1 hle2
  linarith

lemma batch1_bounds : ∀ i : Fin batch1.length,
    2 ≤ batch1[i.val].1 ∧ batch1[i.val].1 ≤ 1075 ∧
      1 ≤ batch1[i.val].2 ∧ batch1[i.val].2 ≤ 15000 := by decide

lemma batch2_bounds : ∀ i : Fin batch2.length,
    2 ≤ batch2[i.val].1 ∧ batch2[i.val].1 ≤ 4070 ∧
      1 ≤ batch2[i.val].2 ∧ batch2[i.val].2 ≤ 15000 := by decide

lemma batch3_bounds : ∀ i : Fin batch3.length,
    2 ≤ batch3[i.val].1 ∧ batch3[i.val].1 ≤ 14796 ∧
      1 ≤ batch3[i.val].2 ∧ batch3[i.val].2 ≤ 15000 := by decide

lemma batch1_chain : ∀ j : Fin (batch1.length - 1),
    (batch1[j.val]'(by omega)).2 = (batch1[j.val + 1]'(by omega)).1 := by decide

lemma batch2_chain : ∀ j : Fin (batch2.length - 1),
    (batch2[j.val]'(by omega)).2 = (batch2[j.val + 1]'(by omega)).1 := by decide

lemma batch3_chain : ∀ j : Fin (batch3.length - 1),
    (batch3[j.val]'(by omega)).2 = (batch3[j.val + 1]'(by omega)).1 := by decide

/-- Main small-range theorem: `2 * logA1 n + 2 * log 2 ≤ log (n !)` for all `4 ≤ n ≤ 15000`. -/
theorem pollack_shapiro_ineq_small {n : ℕ} (h4 : 4 ≤ n) (h15k : n ≤ 15000) :
    2 * logA1 n + 2 * Real.log 2 ≤ Real.log ((n ! : ℕ) : ℝ) := by
  suffices h : 0 ≤ psMargin n by
    unfold psMargin at h
    linarith
  by_cases h30 : n ≤ 30
  · exact psMargin_nonneg_of_le_30 h4 h30
  · by_cases h1 : n ≤ 1261
    · exact psMargin_nonneg_of_batch checkBatch1_true (by norm_num) (by norm_num)
        batch1_bounds
        (fun m hlo hhi => batch_cover batch1 30 1261 (by decide) rfl rfl batch1_chain hlo hhi)
        (by omega) h1
    · by_cases h2 : n ≤ 4667
      · exact psMargin_nonneg_of_batch checkBatch2_true (by norm_num) (by norm_num)
          batch2_bounds
          (fun m hlo hhi => batch_cover batch2 1261 4667 (by decide) rfl rfl batch2_chain hlo hhi)
          (by omega) h2
      · exact psMargin_nonneg_of_batch checkBatch3_true (by norm_num) (by norm_num)
          batch3_bounds
          (fun m hlo hhi => batch_cover batch3 4667 15000 (by decide) rfl rfl batch3_chain hlo hhi)
          (by omega) h15k

end OpenProofs.Lib.PollackShapiroSmall
