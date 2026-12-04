import FormalConjectures.Arxiv.«2607.08366».MinModulus

/-!
# `Arxiv.«2607.08366».exists_isValidMod_minModulus`

Upstream: `Arxiv.«2607.08366».exists_isValidMod_minModulus` (category research solved), `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` line 98.
Proof idea: Take `A = {2^k - 1 mod N : 0 ≤ k < n}` where `N = 2^n - 2^L` and `L = ⌊log₂ n⌋`.
Since `2^L ≤ n ≤ 2^(n-1)`, we have `2^(n-1) ≤ N`, so the `n` residues `2^k - 1` are distinct mod `N`.
Given multiplicities `c_k` summing to `n` whose weighted sum matches `∑ (2^k - 1)` mod `N`, adding `n`
to both sides shows `S = ∑ c_k 2^k ≡ 2^n - 1 (mod N)`. The small cases `n = 2, 3` follow directly by
arithmetic. For `n ≥ 4`, writing `S = t N + (2^L - 1)` with `t ≥ 1` gives `X = (t - 1) 2^L < 2^n` and
`S = (t - 1) 2^n + ((2^n - 1) - X)`, whence the binary digit sum `binPop S` equals
`binPop (t - 1) + (n - binPop X) = n`. A carry-rigidity induction shows `binPop (∑ c_k 2^k) ≤ ∑ c_k`
with equality forcing every `c_k ≤ 1`, and hence `c_k = 1` for all `k < n`.
-/

open Finset
open Arxiv.«2607.08366»

namespace OpenProofs.Arxiv.«2607.08366»

variable {N : ℕ}

private def binPop (x : ℕ) : ℕ := (Nat.digits 2 x).sum

private lemma binPop_zero : binPop 0 = 0 := by
  simp [binPop]

private lemma binPop_two_mul_add (x r : ℕ) (hr : r < 2) :
    binPop (2 * x + r) = binPop x + r := by
  by_cases hxr : r = 0 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := hxr
    simp [binPop]
  · have hne : r ≠ 0 ∨ x ≠ 0 := by omega
    have hdig : Nat.digits 2 (r + 2 * x) = r :: Nat.digits 2 x :=
      Nat.digits_add 2 (by decide) r x hr hne
    unfold binPop
    rw [Nat.add_comm (2 * x) r, hdig, List.sum_cons, Nat.add_comm]

private lemma binPop_two_mul (x : ℕ) : binPop (2 * x) = binPop x := by
  simpa using binPop_two_mul_add x 0 (by decide)

private lemma binPop_one : binPop 1 = 1 := by
  simpa [binPop_zero] using binPop_two_mul_add 0 1 (by decide)

private lemma binPop_mul_two_pow (x k : ℕ) : binPop (x * 2 ^ k) = binPop x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (x * 2 ^ k) 2, binPop_two_mul, ih]

private lemma binPop_le_self (x : ℕ) : binPop x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst hx
      simp [binPop_zero]
    · have h1 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hlt : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (x / 2) hlt
      have hpop : binPop x = binPop (x / 2) + x % 2 := by
        conv_lhs => rw [h1]
        exact binPop_two_mul_add (x / 2) (x % 2) (Nat.mod_lt x (by decide))
      omega

private lemma binPop_add_le (a b : ℕ) : binPop (a + b) ≤ binPop a + binPop b := by
  suffices ∀ s a b : ℕ, a + b = s → binPop (a + b) ≤ binPop a + binPop b from
    this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab
    by_cases hs : s = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      simp [binPop_zero]
    · have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have hb_eq : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have hpa : binPop a = binPop (a / 2) + a % 2 := by
        conv_lhs => rw [ha_eq]
        exact binPop_two_mul_add (a / 2) (a % 2) (Nat.mod_lt a (by decide))
      have hpb : binPop b = binPop (b / 2) + b % 2 := by
        conv_lhs => rw [hb_eq]
        exact binPop_two_mul_add (b / 2) (b % 2) (Nat.mod_lt b (by decide))
      have hih1 : binPop (a / 2 + b / 2) ≤ binPop (a / 2) + binPop (b / 2) :=
        ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      have hmod_a : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hmod_b : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hmod_a with ha0 | ha1 <;> rcases hmod_b with hb0 | hb1
      · have hsum : a + b = 2 * (a / 2 + b / 2) := by omega
        rw [hsum, binPop_two_mul]
        omega
      · have hsum : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        rw [hsum, binPop_two_mul_add (a / 2 + b / 2) 1 (by decide)]
        omega
      · have hsum : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        rw [hsum, binPop_two_mul_add (a / 2 + b / 2) 1 (by decide)]
        omega
      · have hsum : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
        have hih2 : binPop (a / 2 + b / 2 + 1) ≤ binPop (a / 2 + b / 2) + binPop 1 :=
          ih (a / 2 + b / 2 + 1) (by omega) (a / 2 + b / 2) 1 rfl
        have h1 : binPop 1 = 1 := binPop_one
        rw [hsum, binPop_two_mul]
        omega

private lemma binPop_mul_two_pow_add (x y k : ℕ) (hy : y < 2 ^ k) :
    binPop (x * 2 ^ k + y) = binPop x + binPop y := by
  induction k generalizing x y with
  | zero =>
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    simp [binPop_zero]
  | succ k ih =>
    have hy_eq : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
    have hy_div : y / 2 < 2 ^ k := by
      rw [pow_succ'] at hy
      omega
    have hpy : binPop y = binPop (y / 2) + y % 2 := by
      conv_lhs => rw [hy_eq]
      exact binPop_two_mul_add (y / 2) (y % 2) (Nat.mod_lt y (by decide))
    have hsplit : x * 2 ^ (k + 1) + y = 2 * (x * 2 ^ k + y / 2) + y % 2 := by
      calc x * 2 ^ (k + 1) + y
          = x * (2 ^ k * 2) + (2 * (y / 2) + y % 2) := by rw [pow_succ, ← hy_eq]
        _ = 2 * (x * 2 ^ k + y / 2) + y % 2 := by ring
    rw [hsplit, binPop_two_mul_add _ _ (Nat.mod_lt y (by decide)), ih x (y / 2) hy_div, hpy]
    omega

private lemma binPop_complement (x k : ℕ) (hx : x < 2 ^ k) :
    binPop (2 ^ k - 1 - x) + binPop x = k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [binPop_zero]
  | succ k ih =>
    have hx_eq : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
    have hx_div : x / 2 < 2 ^ k := by
      rw [pow_succ'] at hx
      omega
    have hpx : binPop x = binPop (x / 2) + x % 2 := by
      conv_lhs => rw [hx_eq]
      exact binPop_two_mul_add (x / 2) (x % 2) (Nat.mod_lt x (by decide))
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcomp : 2 ^ (k + 1) - 1 - x = 2 * (2 ^ k - 1 - x / 2) + (1 - x % 2) := by
      rw [pow_succ']
      omega
    have hrem : 1 - x % 2 < 2 := by omega
    rw [hcomp, binPop_two_mul_add _ _ hrem, hpx]
    have hih := ih (x / 2) hx_div
    omega

private lemma binPop_sum_pow_le_and_eq (n : ℕ) (c : ℕ → ℕ) :
    binPop (∑ k ∈ Finset.range n, c k * 2 ^ k) ≤ ∑ k ∈ Finset.range n, c k ∧
    (binPop (∑ k ∈ Finset.range n, c k * 2 ^ k) = ∑ k ∈ Finset.range n, c k →
      ∀ k < n, c k ≤ 1) := by
  induction n generalizing c with
  | zero => simp [binPop_zero]
  | succ n ih =>
    let c' : ℕ → ℕ := fun k => c (k + 1)
    obtain ⟨hle', heq'⟩ := ih c'
    have hS : ∑ k ∈ Finset.range (n + 1), c k * 2 ^ k =
        2 * (c 0 / 2 + ∑ k ∈ Finset.range n, c' k * 2 ^ k) + c 0 % 2 := by
      rw [Finset.sum_range_succ']
      have hmul : ∑ k ∈ Finset.range n, c (k + 1) * 2 ^ (k + 1) =
          2 * ∑ k ∈ Finset.range n, c' k * 2 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [c']
        rw [pow_succ]
        ring
      rw [hmul, pow_zero, mul_one]
      omega
    have hC : ∑ k ∈ Finset.range (n + 1), c k = (∑ k ∈ Finset.range n, c' k) + c 0 := by
      rw [Finset.sum_range_succ']
    have hpop : binPop (∑ k ∈ Finset.range (n + 1), c k * 2 ^ k) =
        binPop (c 0 / 2 + ∑ k ∈ Finset.range n, c' k * 2 ^ k) + c 0 % 2 := by
      rw [hS]
      exact binPop_two_mul_add _ _ (Nat.mod_lt (c 0) (by decide))
    have hadd : binPop (c 0 / 2 + ∑ k ∈ Finset.range n, c' k * 2 ^ k) ≤
        binPop (c 0 / 2) + binPop (∑ k ∈ Finset.range n, c' k * 2 ^ k) :=
      binPop_add_le _ _
    have hq : binPop (c 0 / 2) ≤ c 0 / 2 := binPop_le_self (c 0 / 2)
    constructor
    · omega
    · intro heq k hk
      have hq0 : c 0 / 2 = 0 := by omega
      have hpop' : binPop (∑ k ∈ Finset.range n, c' k * 2 ^ k) = ∑ k ∈ Finset.range n, c' k := by
        omega
      cases k with
      | zero => omega
      | succ k => exact heq' hpop' k (by omega)

private lemma sum_two_pow_range (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma le_two_pow_sub_two (n : ℕ) (hn : 4 ≤ n) : n ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ']
    omega

private lemma two_mul_sq_le_three_mul_two_pow (n : ℕ) (hn : 4 ≤ n) :
    2 * n * n ≤ 3 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    have hstep : 2 * (k + 1) * (k + 1) ≤ 2 * (2 * k * k) := by nlinarith
    linarith

theorem exists_isValidMod_minModulus (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Finset (ZMod (minModulus n)), #A = n ∧ IsValidMod A := by
  let L : ℕ := Nat.log 2 n
  let N : ℕ := 2 ^ n - 2 ^ L
  change ∃ A : Finset (ZMod N), #A = n ∧
    ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = #A →
      ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a → ∀ a ∈ A, m a = 1
  have hlog_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_le_pow : n ≤ 2 ^ (n - 1) := by
    have hlt := Nat.lt_two_pow_self (n := n - 1)
    omega
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hN_ge : 2 ^ (n - 1) ≤ N := by
    dsimp only [N]
    omega
  let f : ℕ → ZMod N := fun k => ((2 ^ k - 1 : ℕ) : ZMod N)
  let A : Finset (ZMod N) := (Finset.range n).image f
  have hf_inj : Set.InjOn f (Finset.range n) := by
    intro j hj k hk hjk
    simp only [Finset.mem_coe, Finset.mem_range] at hj hk
    have hj_lt : 2 ^ j - 1 < N := by
      have h1 : 2 ^ j ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have hk_lt : 2 ^ k - 1 < N := by
      have h1 : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hmod : (2 ^ j - 1) % N = (2 ^ k - 1) % N :=
      (ZMod.natCast_eq_natCast_iff' (2 ^ j - 1) (2 ^ k - 1) N).mp hjk
    rw [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hk_lt] at hmod
    have hpow_eq : 2 ^ j = 2 ^ k := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
  have hA_card : #A = n := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  refine ⟨A, hA_card, ?_⟩
  intro m hm_card hm_sum
  let c : ℕ → ℕ := fun k => m (f k)
  have hc_sum : ∑ k ∈ Finset.range n, c k = n := by
    have h1 := hm_card
    rw [hA_card, Finset.sum_image (fun x hx y hy h => hf_inj hx hy h)] at h1
    exact h1
  have hc_zmod :
      ∑ k ∈ Finset.range n, (c k : ZMod N) * f k = ∑ k ∈ Finset.range n, f k := by
    have h1 := hm_sum
    rw [Finset.sum_image (fun x hx y hy h => hf_inj hx hy h),
      Finset.sum_image (fun x hx y hy h => hf_inj hx hy h)] at h1
    exact h1
  let S : ℕ := ∑ k ∈ Finset.range n, c k * 2 ^ k
  have hS_zmod : (S : ZMod N) = ((2 ^ n - 1 : ℕ) : ZMod N) := by
    have hLHS : (S : ZMod N) =
        (∑ k ∈ Finset.range n, (c k : ZMod N) * f k) + (n : ZMod N) := by
      have h1 : (S : ZMod N) =
          ∑ k ∈ Finset.range n, ((c k : ZMod N) * f k + (c k : ZMod N)) := by
        dsimp only [S, f]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hcast : ((2 ^ k - 1 : ℕ) : ZMod N) + 1 = (2 : ZMod N) ^ k := by
          calc ((2 ^ k - 1 : ℕ) : ZMod N) + 1
              = ((2 ^ k - 1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) := by simp
            _ = ((2 ^ k - 1 + 1 : ℕ) : ZMod N) := (Nat.cast_add _ _).symm
            _ = ((2 ^ k : ℕ) : ZMod N) := by rw [Nat.sub_add_cancel hk1]
            _ = (2 : ZMod N) ^ k := by push_cast; rfl
        rw [← hcast]
        ring
      rw [h1, Finset.sum_add_distrib, ← Nat.cast_sum, hc_sum]
    have hRHS : ((2 ^ n - 1 : ℕ) : ZMod N) =
        (∑ k ∈ Finset.range n, f k) + (n : ZMod N) := by
      rw [← sum_two_pow_range n, Nat.cast_sum]
      have h1 : ∑ k ∈ Finset.range n, ((2 ^ k : ℕ) : ZMod N) =
          ∑ k ∈ Finset.range n, (f k + (1 : ZMod N)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [f]
        have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        calc ((2 ^ k : ℕ) : ZMod N)
            = ((2 ^ k - 1 + 1 : ℕ) : ZMod N) := by rw [Nat.sub_add_cancel hk1]
          _ = ((2 ^ k - 1 : ℕ) : ZMod N) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hLHS, hRHS, hc_zmod]
  have hS_mod : S % N = (2 ^ n - 1) % N :=
    (ZMod.natCast_eq_natCast_iff' S (2 ^ n - 1) N).mp hS_zmod
  have hc_one : ∀ k < n, c k = 1 := by
    by_cases hn2 : n = 2
    · subst hn2
      have hL : L = 1 := by dsimp only [L]; decide
      have hN : N = 2 := by dsimp only [N]; rw [hL]; decide
      have hcs : c 0 + c 1 = 2 := by
        simpa [Finset.sum_range_succ] using hc_sum
      have hSm : (c 0 + c 1 * 2) % 2 = 1 := by
        simpa [S, hN, Finset.sum_range_succ] using hS_mod
      intro k hk
      interval_cases k <;> omega
    · by_cases hn3 : n = 3
      · subst hn3
        have hL : L = 1 := by dsimp only [L]; decide
        have hN : N = 6 := by dsimp only [N]; rw [hL]; decide
        have hcs : c 0 + c 1 + c 2 = 3 := by
          simpa [Finset.sum_range_succ] using hc_sum
        have hSm : (c 0 + c 1 * 2 + c 2 * 4) % 6 = 1 := by
          simpa [S, hN, Finset.sum_range_succ] using hS_mod
        intro k hk
        interval_cases k <;> omega
      · have hn4 : 4 ≤ n := by omega
        have hn_sub2 : n ≤ 2 ^ (n - 2) := le_two_pow_sub_two n hn4
        have hpow_n2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
          conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
          ring
        have hpow_n1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        have hN_ge3 : 3 * 2 ^ (n - 2) ≤ N := by
          dsimp only [N]
          omega
        have hS_ge : n ≤ S := by
          calc n = ∑ k ∈ Finset.range n, c k := hc_sum.symm
            _ ≤ ∑ k ∈ Finset.range n, c k * 2 ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact Nat.le_mul_of_pos_right (c k) (Nat.two_pow_pos k)
        have hS_le : S ≤ n * 2 ^ (n - 1) := by
          calc S = ∑ k ∈ Finset.range n, c k * 2 ^ k := rfl
            _ ≤ ∑ k ∈ Finset.range n, c k * 2 ^ (n - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_range] at hk
              exact Nat.mul_le_mul_left (c k) (Nat.pow_le_pow_right (by decide) (by omega))
            _ = (∑ k ∈ Finset.range n, c k) * 2 ^ (n - 1) := (Finset.sum_mul _ _ _).symm
            _ = n * 2 ^ (n - 1) := by rw [hc_sum]
        have h2L_pos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        have h2L_le_2n : 2 ^ L ≤ 2 ^ n := by omega
        have h2L_lt_N : 2 ^ L - 1 < N := by omega
        have hmod_rhs : (2 ^ n - 1) % N = 2 ^ L - 1 := by
          have hdecomp : 2 ^ n - 1 = N + (2 ^ L - 1) := by
            dsimp only [N]
            omega
          rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt h2L_lt_N]
        have hS_rem : S % N = 2 ^ L - 1 := by rw [hS_mod, hmod_rhs]
        let t : ℕ := S / N
        have hS_eq : S = t * N + (2 ^ L - 1) := by
          have hdm := Nat.div_add_mod S N
          dsimp only [t]
          rw [mul_comm, hS_rem] at hdm
          exact hdm.symm
        have ht_ge1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with ht0 | htpos
          · rw [ht0, zero_mul, zero_add] at hS_eq
            omega
          · exact htpos
        have h3t : 3 * t ≤ 2 * n := by
          have h1 : 3 * t * 2 ^ (n - 2) ≤ 2 * n * 2 ^ (n - 2) := by
            calc 3 * t * 2 ^ (n - 2)
                = t * (3 * 2 ^ (n - 2)) := by ring
              _ ≤ t * N := Nat.mul_le_mul_left t hN_ge3
              _ ≤ S := by omega
              _ ≤ n * 2 ^ (n - 1) := hS_le
              _ = 2 * n * 2 ^ (n - 2) := by rw [hpow_n1]; ring
          exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos (n - 2))
        let X : ℕ := (t - 1) * 2 ^ L
        have hX_lt : X < 2 ^ n := by
          have h3X_lt : 3 * X < 3 * 2 ^ n := by
            have h1 : 3 * (t - 1) * 2 ^ L < 3 * t * 2 ^ L := by
              have hlt : 3 * (t - 1) < 3 * t := by omega
              exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos L)
            have h2 : 3 * t * 2 ^ L ≤ 2 * n * n := by
              calc 3 * t * 2 ^ L
                  ≤ 2 * n * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) h3t
                _ ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) hlog_le
            have h3 : 2 * n * n ≤ 3 * 2 ^ n := two_mul_sq_le_three_mul_two_pow n hn4
            have h4 : 3 * X = 3 * (t - 1) * 2 ^ L := by dsimp only [X]; ring
            omega
          omega
        have hS_decomp : S = (t - 1) * 2 ^ n + (2 ^ n - 1 - X) := by
          have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have hX_le : X ≤ 2 ^ n - 1 := by omega
          zify [ht_ge1, h2L_le_2n, h2L_pos, h2n_pos, hX_le] at hS_eq ⊢
          dsimp only [N, X] at hS_eq ⊢
          push_cast [ht_ge1, h2L_le_2n, h2L_pos, h2n_pos, hX_le] at hS_eq ⊢
          linarith
        have hrem_lt : 2 ^ n - 1 - X < 2 ^ n := by
          have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        have hpop_S : binPop S = n := by
          rw [hS_decomp, binPop_mul_two_pow_add (t - 1) (2 ^ n - 1 - X) n hrem_lt]
          have hcomp := binPop_complement X n hX_lt
          have hpopX : binPop X = binPop (t - 1) := binPop_mul_two_pow (t - 1) L
          omega
        have hc_le1 : ∀ k < n, c k ≤ 1 :=
          (binPop_sum_pow_le_and_eq n c).2 (by rw [hc_sum]; exact hpop_S)
        intro k hk
        have hsum_eq : ∑ j ∈ Finset.range n, c j = ∑ _j ∈ Finset.range n, 1 := by
          rw [hc_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hle_mem : ∀ j ∈ Finset.range n, c j ≤ 1 := fun j hj =>
          hc_le1 j (Finset.mem_range.mp hj)
        exact (Finset.sum_eq_sum_iff_of_le hle_mem).mp hsum_eq k (Finset.mem_range.mpr hk)
  intro a ha
  rw [Finset.mem_image] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  rw [Finset.mem_range] at hk
  exact hc_one k hk

end OpenProofs.Arxiv.«2607.08366»
