import FormalConjectures.OEIS.«317940»

/-!
# `OeisA317940.f_nonnegative`

Upstream: `OeisA317940.f_nonnegative` (category research solved), `FormalConjectures/OEIS/317940.lean` line 201.
Proof idea: Define `s2 e = 2 * e - a005187 e` (the binary digit sum of `e`) and `b e = (1 / 2) ^ s2 e`,
so `4 ^ e * b e = 2 ^ a005187 e`. Define the logarithmic-derivative coefficients `d m` recursively by
`d (2j + 1) = (1 / 2) ^ (2j + 1)` and `d (2j) = 2 * d j - (1 / 2) ^ (2j)`, prove `d m ≥ (1 / 2) ^ m > 0`
by strong induction, and prove the convolution identity `∑_{k < e} d (k + 1) * b (e - (k + 1)) = e * b e`
by splitting `d` into its alternating power-of-two part and its even-index self-similar part. Then define
positive rationals `a_seq e` by `a_seq 0 = 1` and `2 * e * a_seq e = ∑_{k < e} d (k + 1) * a_seq (e - (k + 1))`,
prove by strong induction that the discrete convolution square of `a_seq` equals `b`, and rescale by `4 ^ e`
to get positive `c e` whose convolution square is `2 ^ a005187 e`. Extending `c` multiplicatively over prime
factorizations produces a strictly positive arithmetic function `root` whose Dirichlet convolution square is
`a046644`, and strong induction on the defining recurrence of `f` shows `f n = root n > 0` for all `n > 0`.
-/

open Nat Finset
open OeisA317940

namespace OpenProofs.OeisA317940

private lemma o317940_a005187_zero : a005187 0 = 0 := by
  change ∑ k ∈ range 1, 0 / 2 ^ k = 0
  simp

private lemma o317940_a005187_rec (e : ℕ) : a005187 e = e + a005187 (e / 2) := by
  rcases e with _ | e
  · simp [o317940_a005187_zero]
  · change ∑ k ∈ range (e + 1 + 1), (e + 1) / 2 ^ k =
      (e + 1) + ∑ k ∈ range ((e + 1) / 2 + 1), ((e + 1) / 2) / 2 ^ k
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, add_comm _ (e + 1)]
    congr 1
    have hdiv : ∀ k : ℕ, (e + 1) / 2 ^ (k + 1) = ((e + 1) / 2) / 2 ^ k := fun k => by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hdiv]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk hknot
    rw [Finset.mem_range] at hk hknot
    have hlt : (e + 1) / 2 < 2 ^ k := lt_trans (by omega) Nat.lt_two_pow_self
    exact Nat.div_eq_of_lt hlt

private lemma o317940_a005187_le (e : ℕ) : a005187 e ≤ 2 * e := by
  refine Nat.strongRecOn e ?_
  intro n ih
  rcases n with _ | n
  · simp [o317940_a005187_zero]
  · rw [o317940_a005187_rec]
    have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by omega)
    have hih := ih _ hlt
    omega

private noncomputable def o317940_s2 (e : ℕ) : ℕ :=
  2 * e - a005187 e

private lemma o317940_a005187_add_s2 (e : ℕ) : a005187 e + o317940_s2 e = 2 * e := by
  have hle := o317940_a005187_le e
  dsimp [o317940_s2]
  omega

private lemma o317940_s2_zero : o317940_s2 0 = 0 := by
  simp [o317940_s2, o317940_a005187_zero]

private lemma o317940_s2_two_mul (j : ℕ) : o317940_s2 (2 * j) = o317940_s2 j := by
  have hrec := o317940_a005187_rec (2 * j)
  have hdiv : (2 * j) / 2 = j := by omega
  rw [hdiv] at hrec
  dsimp [o317940_s2]
  omega

private lemma o317940_s2_two_mul_add_one (j : ℕ) : o317940_s2 (2 * j + 1) = o317940_s2 j + 1 := by
  have hrec := o317940_a005187_rec (2 * j + 1)
  have hdiv : (2 * j + 1) / 2 = j := by omega
  have hle := o317940_a005187_le j
  rw [hdiv] at hrec
  dsimp [o317940_s2]
  omega

private noncomputable def o317940_b (e : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ o317940_s2 e

private lemma o317940_b_zero : o317940_b 0 = 1 := by
  simp [o317940_b, o317940_s2_zero]

private lemma o317940_b_two_mul (j : ℕ) : o317940_b (2 * j) = o317940_b j := by
  simp [o317940_b, o317940_s2_two_mul]

private lemma o317940_b_two_mul_add_one (j : ℕ) :
    o317940_b (2 * j + 1) = (1 / 2 : ℚ) * o317940_b j := by
  simp only [o317940_b, o317940_s2_two_mul_add_one, pow_succ]
  ring

private lemma o317940_four_pow_mul_b (e : ℕ) :
    (4 : ℚ) ^ e * o317940_b e = (2 : ℚ) ^ a005187 e := by
  dsimp [o317940_b]
  have hsum := o317940_a005187_add_s2 e
  have h4 : (4 : ℚ) ^ e = (2 : ℚ) ^ (2 * e) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← hsum, pow_add, one_div, inv_pow]
  have hne : (2 : ℚ) ^ o317940_s2 e ≠ 0 := by positivity
  field_simp [hne]

private noncomputable def o317940_d : ℕ → ℚ :=
  WellFounded.fix (measure id).wf fun m IH =>
    if hm : m = 0 then 0
    else if m % 2 = 1 then (1 / 2 : ℚ) ^ m
    else 2 * IH (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)) - (1 / 2 : ℚ) ^ m

private lemma o317940_d_eq (m : ℕ) :
    o317940_d m =
      if m = 0 then 0
      else if m % 2 = 1 then (1 / 2 : ℚ) ^ m
      else 2 * o317940_d (m / 2) - (1 / 2 : ℚ) ^ m := by
  conv_lhs => rw [o317940_d, WellFounded.fix_eq]
  by_cases h0 : m = 0
  · simp [h0]
  · by_cases h1 : m % 2 = 1
    · simp [h0, h1]
    · simp only [dif_neg h0, if_neg h0, if_neg h1]
      rfl

private lemma o317940_d_ge (m : ℕ) (hm : 0 < m) : (1 / 2 : ℚ) ^ m ≤ o317940_d m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [o317940_d_eq m, if_neg (by omega)]
    by_cases h1 : m % 2 = 1
    · rw [if_pos h1]
    · rw [if_neg h1]
      have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := by omega
      have hih : (1 / 2 : ℚ) ^ (m / 2) ≤ o317940_d (m / 2) := ih (m / 2) hdiv_lt hdiv_pos
      have hpow : (1 / 2 : ℚ) ^ m ≤ (1 / 2 : ℚ) ^ (m / 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith

private lemma o317940_d_pos (m : ℕ) (hm : 0 < m) : 0 < o317940_d m :=
  lt_of_lt_of_le (by positivity) (o317940_d_ge m hm)

private noncomputable def o317940_u (m : ℕ) : ℚ :=
  if m % 2 = 1 then (1 / 2 : ℚ) ^ m else -((1 / 2 : ℚ) ^ m)

private noncomputable def o317940_v (m : ℕ) : ℚ :=
  if m % 2 = 0 then 2 * o317940_d (m / 2) else 0

private lemma o317940_d_eq_u_add_v (k : ℕ) :
    o317940_d (k + 1) = o317940_u (k + 1) + o317940_v (k + 1) := by
  rw [o317940_d_eq (k + 1), if_neg (by omega)]
  dsimp [o317940_u, o317940_v]
  by_cases h : (k + 1) % 2 = 1
  · simp [h]
  · have h0 : (k + 1) % 2 = 0 := by omega
    simp [h0]
    ring

private lemma o317940_u_one : o317940_u 1 = 1 / 2 := by
  simp [o317940_u]

private lemma o317940_u_succ (m : ℕ) : o317940_u (m + 1) = -(1 / 2 : ℚ) * o317940_u m := by
  dsimp [o317940_u]
  by_cases h : m % 2 = 1
  · have h1 : (m + 1) % 2 ≠ 1 := by omega
    rw [if_pos h, if_neg h1, pow_succ]
    ring
  · have h1 : (m + 1) % 2 = 1 := by omega
    rw [if_neg h, if_pos h1, pow_succ]
    ring

private noncomputable def o317940_U (e : ℕ) : ℚ :=
  ∑ k ∈ range e, o317940_u (k + 1) * o317940_b (e - (k + 1))

private noncomputable def o317940_V (e : ℕ) : ℚ :=
  ∑ k ∈ range e, o317940_v (k + 1) * o317940_b (e - (k + 1))

private noncomputable def o317940_E (e : ℕ) : ℚ :=
  ∑ k ∈ range e, o317940_d (k + 1) * o317940_b (e - (k + 1))

private lemma o317940_E_eq_U_add_V (e : ℕ) :
    o317940_E e = o317940_U e + o317940_V e := by
  dsimp [o317940_E, o317940_U, o317940_V]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [o317940_d_eq_u_add_v, add_mul]

private lemma o317940_U_succ (e : ℕ) :
    o317940_U (e + 1) = (1 / 2 : ℚ) * o317940_b e - (1 / 2 : ℚ) * o317940_U e := by
  dsimp [o317940_U]
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.add_sub_cancel, o317940_u_one]
  have hterm :
      (∑ k ∈ range e, o317940_u (k + 1 + 1) * o317940_b (e + 1 - (k + 1 + 1))) =
        -(1 / 2 : ℚ) * ∑ k ∈ range e, o317940_u (k + 1) * o317940_b (e - (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : e + 1 - (k + 1 + 1) = e - (k + 1) := by omega
    rw [hsub, o317940_u_succ]
    ring
  rw [hterm]
  ring

private lemma o317940_U_closed (e : ℕ) :
    o317940_U e = if e % 2 = 1 then (1 / 2 : ℚ) * o317940_b (e / 2) else 0 := by
  induction e with
  | zero => simp [o317940_U]
  | succ e ih =>
    rw [o317940_U_succ, ih]
    by_cases h : e % 2 = 1
    · have hnext : (e + 1) % 2 ≠ 1 := by omega
      have he : e = 2 * (e / 2) + 1 := by omega
      have hb : o317940_b e = (1 / 2 : ℚ) * o317940_b (e / 2) := by
        conv_lhs => rw [he]
        exact o317940_b_two_mul_add_one (e / 2)
      rw [if_pos h, if_neg hnext, hb]
      ring
    · have hnext : (e + 1) % 2 = 1 := by omega
      have he : e = 2 * (e / 2) := by omega
      have hdiv : (e + 1) / 2 = e / 2 := by omega
      have hb : o317940_b e = o317940_b (e / 2) := by
        conv_lhs => rw [he]
        exact o317940_b_two_mul (e / 2)
      rw [if_neg h, if_pos hnext, hdiv, hb]
      ring

private lemma o317940_sum_odd_indices (e : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ range e, (if (k + 1) % 2 = 0 then g k else 0) =
      ∑ j ∈ range (e / 2), g (2 * j + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : (e + 1) % 2 = 0
    · have hdiv : (e + 1) / 2 = e / 2 + 1 := by omega
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [if_pos h, hdiv, Finset.sum_range_succ, heq]
    · have hdiv : (e + 1) / 2 = e / 2 := by omega
      rw [if_neg h, hdiv, add_zero]

private lemma o317940_V_eq (e : ℕ) :
    o317940_V e = if e % 2 = 0 then 2 * o317940_E (e / 2) else o317940_E (e / 2) := by
  have hV :
      o317940_V e =
        ∑ j ∈ range (e / 2), 2 * o317940_d (j + 1) * o317940_b (e - 2 * (j + 1)) := by
    dsimp [o317940_V, o317940_v]
    have hite :
        (∑ k ∈ range e, (if (k + 1) % 2 = 0 then 2 * o317940_d ((k + 1) / 2) else 0) *
            o317940_b (e - (k + 1))) =
          ∑ k ∈ range e,
            if (k + 1) % 2 = 0 then
              2 * o317940_d ((k + 1) / 2) * o317940_b (e - (k + 1))
            else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hite, o317940_sum_odd_indices]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [h1, h2]
  rw [hV]
  dsimp [o317940_E]
  by_cases h : e % 2 = 0
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hsub : e - 2 * (j + 1) = 2 * (e / 2 - (j + 1)) := by omega
    rw [hsub, o317940_b_two_mul]
    ring
  · rw [if_neg h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hsub : e - 2 * (j + 1) = 2 * (e / 2 - (j + 1)) + 1 := by omega
    rw [hsub, o317940_b_two_mul_add_one]
    ring

private lemma o317940_E_eq (e : ℕ) : o317940_E e = (e : ℚ) * o317940_b e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rcases e with _ | e
    · simp [o317940_E]
    · set n := e + 1
      have hlt : n / 2 < n := by omega
      have hih := ih (n / 2) hlt
      rw [o317940_E_eq_U_add_V, o317940_U_closed, o317940_V_eq, hih]
      by_cases h : n % 2 = 0
      · have h1 : n % 2 ≠ 1 := by omega
        have hn : n = 2 * (n / 2) := by omega
        have hcast : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by
          exact_mod_cast hn
        have hb : o317940_b n = o317940_b (n / 2) := by
          conv_lhs => rw [hn]
          exact o317940_b_two_mul (n / 2)
        rw [if_neg h1, if_pos h, hcast, hb]
        ring
      · have h1 : n % 2 = 1 := by omega
        have hn : n = 2 * (n / 2) + 1 := by omega
        have hcast : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) + 1 := by
          exact_mod_cast hn
        have hb : o317940_b n = (1 / 2 : ℚ) * o317940_b (n / 2) := by
          conv_lhs => rw [hn]
          exact o317940_b_two_mul_add_one (n / 2)
        rw [if_pos h1, if_neg h, hcast, hb]
        ring

private noncomputable def o317940_a_seq : ℕ → ℚ :=
  WellFounded.fix (measure id).wf fun e IH =>
    if he : e = 0 then 1
    else
      (1 / (2 * (e : ℚ))) *
        Finset.sum (Finset.range e) fun k =>
          if hk : k < e then
            o317940_d (k + 1) * IH (e - (k + 1)) (show e - (k + 1) < e by omega)
          else 0

private lemma o317940_a_seq_zero : o317940_a_seq 0 = 1 := by
  rw [o317940_a_seq, WellFounded.fix_eq]
  simp

private lemma o317940_two_mul_a_seq (e : ℕ) :
    2 * (e : ℚ) * o317940_a_seq e =
      ∑ k ∈ range e, o317940_d (k + 1) * o317940_a_seq (e - (k + 1)) := by
  rcases e with _ | e
  · simp
  · set n := e + 1
    have hne : (n : ℚ) ≠ 0 := by positivity
    have hdef :
        o317940_a_seq n =
          (1 / (2 * (n : ℚ))) *
            ∑ k ∈ range n, o317940_d (k + 1) * o317940_a_seq (n - (k + 1)) := by
      conv_lhs => rw [o317940_a_seq, WellFounded.fix_eq]
      rw [dif_neg (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [dif_pos (Finset.mem_range.mp hk)]
      rfl
    rw [hdef]
    field_simp [hne]

private lemma o317940_a_seq_pos (e : ℕ) : 0 < o317940_a_seq e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rcases e with _ | e
    · rw [o317940_a_seq_zero]
      norm_num
    · set n := e + 1
      have hmul := o317940_two_mul_a_seq n
      have hsum_pos :
          0 < ∑ k ∈ range n, o317940_d (k + 1) * o317940_a_seq (n - (k + 1)) := by
        refine Finset.sum_pos (fun k hk => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
        rw [Finset.mem_range] at hk
        exact mul_pos (o317940_d_pos (k + 1) (by omega)) (ih (n - (k + 1)) (by omega))
      have h2n : (0 : ℚ) < 2 * (n : ℚ) := by positivity
      nlinarith

private lemma o317940_a_seq_conv (e : ℕ) :
    ∑ i ∈ range (e + 1), o317940_a_seq i * o317940_a_seq (e - i) = o317940_b e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rcases e with _ | e
    · simp [o317940_a_seq_zero, o317940_b_zero]
    · set n := e + 1
      set s : ℕ → ℚ := fun m => ∑ i ∈ range (m + 1), o317940_a_seq i * o317940_a_seq (m - i)
      have hsymm :
          (n : ℚ) * s n =
            ∑ i ∈ range (n + 1), (2 * (i : ℚ) * o317940_a_seq i) * o317940_a_seq (n - i) := by
        set T : ℚ := ∑ i ∈ range (n + 1), (i : ℚ) * o317940_a_seq i * o317940_a_seq (n - i)
        have hTref :
            T = ∑ i ∈ range (n + 1),
              ((n : ℚ) - (i : ℚ)) * o317940_a_seq i * o317940_a_seq (n - i) := by
          dsimp [T]
          rw [← Finset.sum_range_reflect (fun i => (i : ℚ) * o317940_a_seq i * o317940_a_seq (n - i)) (n + 1)]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have h1 : n + 1 - 1 - i = n - i := by omega
          have h2 : n - (n - i) = i := by omega
          have hcast : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := by
            rw [Nat.cast_sub (by omega)]
          rw [h1, h2, hcast]
          ring
        have h2T : 2 * T = (n : ℚ) * s n := by
          have hadd : T + T = (n : ℚ) * s n := by
            conv_lhs => rhs; rw [hTref]
            dsimp [T, s]
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          linarith
        rw [← h2T]
        dsimp [T]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hsubst :
          (∑ i ∈ range (n + 1), (2 * (i : ℚ) * o317940_a_seq i) * o317940_a_seq (n - i)) =
            ∑ i ∈ range (n + 1), ∑ k ∈ range i,
              o317940_d (k + 1) * (o317940_a_seq (i - (k + 1)) * o317940_a_seq (n - i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [o317940_two_mul_a_seq i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hswap :
          (∑ i ∈ range (n + 1), ∑ k ∈ range i,
              o317940_d (k + 1) * (o317940_a_seq (i - (k + 1)) * o317940_a_seq (n - i))) =
            ∑ k ∈ range n, ∑ j ∈ range (n - (k + 1) + 1),
              o317940_d (k + 1) * (o317940_a_seq j * o317940_a_seq (n - (k + 1) - j)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun p => ⟨p.2, p.1 - (p.2 + 1)⟩)
          (fun q => ⟨q.2 + q.1 + 1, q.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
          omega
        · intro p hp
          rcases p with ⟨i, k⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          omega
        · intro q hq
          rcases q with ⟨k, j⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
          omega
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have hsub : n - (p.2 + 1) - (p.1 - (p.2 + 1)) = n - p.1 := by omega
          rw [hsub]
      have hns : (n : ℚ) * s n = (n : ℚ) * o317940_b n := by
        rw [hsymm, hsubst, hswap]
        calc
          (∑ k ∈ range n, ∑ j ∈ range (n - (k + 1) + 1),
              o317940_d (k + 1) * (o317940_a_seq j * o317940_a_seq (n - (k + 1) - j))) =
            ∑ k ∈ range n, o317940_d (k + 1) * s (n - (k + 1)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum]
          _ = ∑ k ∈ range n, o317940_d (k + 1) * o317940_b (n - (k + 1)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_range] at hk
              dsimp [s]
              rw [ih (n - (k + 1)) (by omega)]
          _ = o317940_E n := rfl
          _ = (n : ℚ) * o317940_b n := o317940_E_eq n
      have hne : (n : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne hns

private noncomputable def o317940_c (e : ℕ) : ℚ :=
  (4 : ℚ) ^ e * o317940_a_seq e

private lemma o317940_c_zero : o317940_c 0 = 1 := by
  simp [o317940_c, o317940_a_seq_zero]

private lemma o317940_c_pos (e : ℕ) : 0 < o317940_c e :=
  mul_pos (by positivity) (o317940_a_seq_pos e)

private lemma o317940_c_conv (e : ℕ) :
    ∑ i ∈ range (e + 1), o317940_c i * o317940_c (e - i) = (2 : ℚ) ^ a005187 e := by
  calc
    (∑ i ∈ range (e + 1), o317940_c i * o317940_c (e - i)) =
      ∑ i ∈ range (e + 1), (4 : ℚ) ^ e * (o317940_a_seq i * o317940_a_seq (e - i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        dsimp [o317940_c]
        have hpow : (4 : ℚ) ^ i * (4 : ℚ) ^ (e - i) = (4 : ℚ) ^ e := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc
          (4 : ℚ) ^ i * o317940_a_seq i * ((4 : ℚ) ^ (e - i) * o317940_a_seq (e - i)) =
            ((4 : ℚ) ^ i * (4 : ℚ) ^ (e - i)) * (o317940_a_seq i * o317940_a_seq (e - i)) := by
              ring
          _ = (4 : ℚ) ^ e * (o317940_a_seq i * o317940_a_seq (e - i)) := by rw [hpow]
    _ = (4 : ℚ) ^ e * ∑ i ∈ range (e + 1), o317940_a_seq i * o317940_a_seq (e - i) := by
        rw [← Finset.mul_sum]
    _ = (4 : ℚ) ^ e * o317940_b e := by rw [o317940_a_seq_conv]
    _ = (2 : ℚ) ^ a005187 e := o317940_four_pow_mul_b e

private noncomputable def o317940_root (n : ℕ) : ℚ :=
  if n = 0 then 0 else n.factorization.prod fun _ e => o317940_c e

private lemma o317940_root_zero : o317940_root 0 = 0 := by
  simp [o317940_root]

private lemma o317940_root_one : o317940_root 1 = 1 := by
  simp [o317940_root]

private lemma o317940_root_pos {n : ℕ} (hn : 0 < n) : 0 < o317940_root n := by
  rw [o317940_root, if_neg (by omega), Finsupp.prod]
  exact Finset.prod_pos fun _ _ => o317940_c_pos _

private lemma o317940_root_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    o317940_root (p ^ e) = o317940_c e := by
  rw [o317940_root, if_neg (pow_ne_zero e hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index o317940_c_zero]

private lemma o317940_a046644_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a046644 (p ^ e) = (2 : ℚ) ^ a005187 e := by
  rw [a046644, if_neg (pow_ne_zero e hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (by simp [o317940_a005187_zero])]

private lemma o317940_disjoint_factorization_support {m n : ℕ} (hcop : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  rw [Finset.disjoint_left]
  intro p hpm hpn
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hpm hpn
  exact hpm.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm.2.1 hpn.2.1)

private lemma o317940_root_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    o317940_root (m * n) = o317940_root m * o317940_root n := by
  by_cases hm : m = 0
  · subst hm; simp [o317940_root_zero]
  by_cases hn : n = 0
  · subst hn; simp [o317940_root_zero]
  rw [o317940_root, o317940_root, o317940_root,
    if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn,
    Nat.factorization_mul hm hn,
    Finsupp.prod_add_index_of_disjoint (o317940_disjoint_factorization_support hcop)]

private lemma o317940_a046644_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    a046644 (m * n) = a046644 m * a046644 n := by
  by_cases hm : m = 0
  · subst hm; simp [a046644]
  by_cases hn : n = 0
  · subst hn; simp [a046644]
  rw [a046644, a046644, a046644,
    if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn,
    Nat.factorization_mul hm hn,
    Finsupp.prod_add_index_of_disjoint (o317940_disjoint_factorization_support hcop)]

private lemma o317940_root_dirichlet_sq (n : ℕ) :
    ∑ d ∈ n.divisors, o317940_root d * o317940_root (n / d) = a046644 n := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp [a046644]
  · intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, o317940_a046644_prime_pow hp]
    simp only [Function.Embedding.coeFn_mk]
    calc
      (∑ i ∈ range (k + 1), o317940_root (p ^ i) * o317940_root (p ^ k / p ^ i)) =
        ∑ i ∈ range (k + 1), o317940_c i * o317940_c (k - i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [Nat.pow_div (by omega) hp.pos, o317940_root_prime_pow hp, o317940_root_prime_pow hp]
      _ = (2 : ℚ) ^ a005187 k := o317940_c_conv k
  · intro a b ha hb hcop iha ihb
    rw [o317940_a046644_mul_of_coprime hcop, ← iha, ← ihb]
    have hmap :
        (∑ d ∈ (a * b).divisors, o317940_root d * o317940_root (a * b / d)) =
          ∑ p ∈ (a.divisors ×ˢ b.divisors).attach,
            o317940_root (p.1.1 * p.1.2) * o317940_root (a * b / (p.1.1 * p.1.2)) := by
      rw [hcop.divisors_mul, Finset.sum_map]
      rfl
    rw [hmap]
    have hrew :
        (∑ p ∈ (a.divisors ×ˢ b.divisors).attach,
            o317940_root (p.1.1 * p.1.2) * o317940_root (a * b / (p.1.1 * p.1.2))) =
          ∑ p ∈ (a.divisors ×ˢ b.divisors).attach,
            (o317940_root p.1.1 * o317940_root (a / p.1.1)) *
              (o317940_root p.1.2 * o317940_root (b / p.1.2)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp := Finset.mem_product.mp p.2
      have hd1 : p.1.1 ∣ a := (Nat.mem_divisors.mp hp.1).1
      have hd2 : p.1.2 ∣ b := (Nat.mem_divisors.mp hp.2).1
      have hd1_pos : 0 < p.1.1 := Nat.pos_of_mem_divisors hp.1
      have hd2_pos : 0 < p.1.2 := Nat.pos_of_mem_divisors hp.2
      have hcop12 : p.1.1.Coprime p.1.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
      have hdiv : a * b / (p.1.1 * p.1.2) = (a / p.1.1) * (b / p.1.2) := by
        apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos hd1_pos hd2_pos)
        calc
          a * b = (a / p.1.1 * p.1.1) * (b / p.1.2 * p.1.2) := by
            rw [Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]
          _ = (a / p.1.1) * (b / p.1.2) * (p.1.1 * p.1.2) := by ring
      have hcopq : (a / p.1.1).Coprime (b / p.1.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
      rw [hdiv, o317940_root_mul_of_coprime hcop12, o317940_root_mul_of_coprime hcopq]
      ring
    rw [hrew, Finset.sum_attach (a.divisors ×ˢ b.divisors)
      (fun x => (o317940_root x.1 * o317940_root (a / x.1)) *
        (o317940_root x.2 * o317940_root (b / x.2))),
      Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]

private lemma o317940_f_eq (n : ℕ) :
    f n = if n = 0 then 0 else if n = 1 then 1 else
      (a046644 n -
        ∑ d ∈ n.divisors, if _h : 1 < d ∧ d < n then f d * f (n / d) else 0) / 2 := by
  conv_lhs => rw [f, WellFounded.fix_eq]
  rfl

private lemma o317940_f_eq_root (n : ℕ) : f n = o317940_root n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [o317940_f_eq n]
    by_cases h0 : n = 0
    · subst h0; simp [o317940_root_zero]
    rw [if_neg h0]
    by_cases h1 : n = 1
    · subst h1; simp [o317940_root_one]
    rw [if_neg h1]
    have hgt : 1 < n := by omega
    have hinner :
        (∑ d ∈ n.divisors, if _h : 1 < d ∧ d < n then f d * f (n / d) else 0) =
          ∑ d ∈ n.divisors,
            if _h : 1 < d ∧ d < n then o317940_root d * o317940_root (n / d) else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · have hq : n / d < n := Nat.div_lt_self (by omega) hd.1
        rw [ih d hd.2, ih (n / d) hq]
      · rfl
    have hsplit :
        (∑ d ∈ n.divisors,
            if _h : 1 < d ∧ d < n then o317940_root d * o317940_root (n / d) else 0) +
          2 * o317940_root n = a046644 n := by
      have h1mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, h0⟩
      have hnmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, h0⟩
      have hs1 : (∑ d ∈ n.divisors, if d = 1 then o317940_root n else 0) = o317940_root n := by
        rw [Finset.sum_ite_eq', if_pos h1mem]
      have hsn : (∑ d ∈ n.divisors, if d = n then o317940_root n else 0) = o317940_root n := by
        rw [Finset.sum_ite_eq', if_pos hnmem]
      rw [← o317940_root_dirichlet_sq n]
      have h2r : 2 * o317940_root n =
          (∑ d ∈ n.divisors, if d = 1 then o317940_root n else 0) +
            (∑ d ∈ n.divisors, if d = n then o317940_root n else 0) := by
        rw [hs1, hsn]; ring
      rw [h2r, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
      by_cases hd1 : d = 1
      · subst hd1
        rw [dif_neg (by omega), if_pos rfl, if_neg (by omega)]
        simp [o317940_root_one]
      · by_cases hdn : d = n
        · subst hdn
          rw [dif_neg (by omega), if_neg hd1, if_pos rfl, Nat.div_self (by omega)]
          simp [o317940_root_one]
        · rw [dif_pos (by omega), if_neg hd1, if_neg hdn]
          ring
    rw [hinner]
    linarith

theorem f_nonnegative (n : ℕ) (h : n > 0) : f n ≥ 0 := by
  rw [o317940_f_eq_root n]
  exact le_of_lt (o317940_root_pos h)

end OpenProofs.OeisA317940
