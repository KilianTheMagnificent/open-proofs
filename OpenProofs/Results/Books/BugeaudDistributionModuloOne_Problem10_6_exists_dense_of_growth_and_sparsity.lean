import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_6
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# `Bugeaud06.exists_dense_of_growth_and_sparsity`

Upstream: `Bugeaud06.exists_dense_of_growth_and_sparsity` (category research solved), `FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean` line 136.
Proof idea: Build `m` from sparse runs of consecutive integers: block `k` has length `k + 1` and
starts at `runStart f k`, chosen recursively above both the previous block, the sum of `f` on all
indices up to block `k`, and the tower `2 ^ (2 ^ (2 * k + 10))`. Strict monotonicity and domination
of `f` follow directly from the block transitions. For any `N ≥ runStart f 1`, letting `k` be the
largest block index with `runStart f k ≤ N`, every term `m n ≤ N` lies in blocks `0, ..., k`, giving
at most `(k + 1) * (k + 2) / 2 ≤ (k + 2) ^ 2` terms, while `N ≥ 2 ^ (2 ^ (2 * k + 10))` yields
`log (log N) ≥ k + 2`. For any irrational `ξ` and tolerance `ε > 0`, Dirichlet's approximation
theorem produces `q ≥ 1` and an integer `a` with `0 < |q * ξ - a| < ε`; taking `M = ⌈1 / |q * ξ - a|⌉₊`
and block `k = M * q`, the arithmetic progression `runStart f k + j * q` (`0 ≤ j ≤ M`) inside block `k`
steps by `q * ξ - a` modulo `1` across an interval of length at least `1`, hence comes within `ε` of
every point of `AddCircle 1`.
-/

open Filter
open Bugeaud06

namespace OpenProofs.Bugeaud06

private def tri (k : ℕ) : ℕ :=
  k * (k + 1) / 2

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k + 1 := by
  unfold tri
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

private lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by rw [tri_succ]; omega

private lemma tri_succ_le_sq (k : ℕ) : tri (k + 1) ≤ (k + 2) ^ 2 := by
  unfold tri
  calc
    (k + 1) * (k + 1 + 1) / 2 ≤ (k + 1) * (k + 1 + 1) := Nat.div_le_self _ _
    _ ≤ (k + 2) ^ 2 := by nlinarith

private def runStart (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec
    (max (f 0) (2 ^ (2 ^ 10)))
    (fun k prev =>
      max (prev + k + 2)
        (max ((∑ i ∈ Finset.range (tri (k + 2)), f i) + 1) (2 ^ (2 ^ (2 * k + 12)))))

private lemma runStart_step (f : ℕ → ℕ) (k : ℕ) :
    runStart f k + k + 2 ≤ runStart f (k + 1) :=
  le_max_left _ _

private lemma runStart_strictMono (f : ℕ → ℕ) : StrictMono (runStart f) :=
  strictMono_nat_of_lt_succ fun k => by
    have h := runStart_step f k
    omega

private lemma runStart_ge_f_zero (f : ℕ → ℕ) : f 0 ≤ runStart f 0 :=
  le_max_left _ _

private lemma runStart_ge_sum (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (tri (k + 2)), f i < runStart f (k + 1) :=
  Nat.lt_of_succ_le (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma runStart_ge_pow (f : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 ^ (2 * k + 10)) ≤ runStart f k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have heq : 2 * (k' + 1) + 10 = 2 * k' + 12 := by omega
  rw [heq]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

private def blockState : ℕ → ℕ × ℕ :=
  Nat.rec (0, 0) (fun _ s => if s.2 < s.1 then (s.1, s.2 + 1) else (s.1 + 1, 0))

private lemma blockState_succ (n : ℕ) :
    blockState (n + 1) =
      if (blockState n).2 < (blockState n).1 then
        ((blockState n).1, (blockState n).2 + 1)
      else
        ((blockState n).1 + 1, 0) :=
  rfl

private lemma blockState_snd_le (n : ℕ) : (blockState n).2 ≤ (blockState n).1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [blockState_succ]
    split_ifs with h <;> dsimp only <;> omega

private lemma blockState_eq_tri_add (n : ℕ) :
    n = tri (blockState n).1 + (blockState n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hle := blockState_snd_le n
    rw [blockState_succ]
    split_ifs with h
    · dsimp only
      omega
    · dsimp only
      rw [tri_succ]
      omega

private lemma blockState_tri_add (k r : ℕ) (hr : r ≤ k) :
    blockState (tri k + r) = (k, r) := by
  set n := tri k + r
  set k' := (blockState n).1
  set r' := (blockState n).2
  have hn1 : n = tri k' + r' := blockState_eq_tri_add n
  have hr' : r' ≤ k' := blockState_snd_le n
  have hlt1 : n < tri (k + 1) := by rw [tri_succ]; omega
  have hlt2 : n < tri (k' + 1) := by rw [tri_succ]; omega
  have hk_eq : k' = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : tri (k' + 1) ≤ tri k := tri_strictMono.monotone (by omega)
      omega
    · have hle : tri (k + 1) ≤ tri k' := tri_strictMono.monotone (by omega)
      omega
  have hr_eq : r' = r := by
    rw [hk_eq] at hn1
    omega
  exact Prod.ext hk_eq hr_eq

private def seq (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  runStart f (blockState n).1 + (blockState n).2

private lemma seq_strictMono (f : ℕ → ℕ) : StrictMono (seq f) :=
  strictMono_nat_of_lt_succ fun n => by
    have hle := blockState_snd_le n
    have hstep := runStart_step f (blockState n).1
    simp only [seq, blockState_succ]
    split_ifs with h <;> dsimp only <;> omega

private lemma le_seq (f : ℕ → ℕ) (n : ℕ) : f n ≤ seq f n := by
  have hn := blockState_eq_tri_add n
  have hle := blockState_snd_le n
  cases hk : (blockState n).1 with
  | zero =>
    rw [hk] at hn hle
    have hr0 : (blockState n).2 = 0 := by omega
    have hn0 : n = 0 := by rw [hn, hr0, tri_zero]
    rw [hn0]
    exact le_trans (runStart_ge_f_zero f) (Nat.le_add_right _ _)
  | succ k' =>
    rw [hk] at hle
    have hlt : n < tri (k' + 2) := by
      rw [hn, hk, show k' + 2 = (k' + 1) + 1 by rfl, tri_succ (k' + 1)]
      omega
    have hmem : n ∈ Finset.range (tri (k' + 2)) := Finset.mem_range.2 hlt
    have hsum : f n ≤ ∑ i ∈ Finset.range (tri (k' + 2)), f i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hrun := runStart_ge_sum f k'
    unfold seq
    rw [hk]
    omega

private lemma countingFn_seq_le (f : ℕ → ℕ) :
    ∀ᶠ N : ℕ in atTop, (countingFn (seq f) N : ℝ) ≤ (Real.log (Real.log N)) ^ 2 := by
  refine Filter.eventually_atTop.2 ⟨runStart f 1, fun N hN => ?_⟩
  obtain ⟨k, hk_ge_1, hk_le_N, hN_lt_next⟩ :
      ∃ k : ℕ, 1 ≤ k ∧ runStart f k ≤ N ∧ N < runStart f (k + 1) := by
    let S : Finset ℕ := (Finset.range (N + 1)).filter fun j => runStart f j ≤ N
    have h1_le_run1 : 1 ≤ runStart f 1 := (runStart_strictMono f).id_le 1
    have h1S : 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hN⟩
    refine ⟨S.max' ⟨1, h1S⟩, Finset.le_max' S 1 h1S,
      (Finset.mem_filter.1 (Finset.max'_mem S ⟨1, h1S⟩)).2, ?_⟩
    by_contra hnot
    have hle_N : runStart f (S.max' ⟨1, h1S⟩ + 1) ≤ N := Nat.le_of_not_lt hnot
    have hk1_le : S.max' ⟨1, h1S⟩ + 1 ≤ runStart f (S.max' ⟨1, h1S⟩ + 1) :=
      (runStart_strictMono f).id_le _
    have hk1_mem : S.max' ⟨1, h1S⟩ + 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle_N⟩
    have hle_max : S.max' ⟨1, h1S⟩ + 1 ≤ S.max' ⟨1, h1S⟩ := Finset.le_max' S _ hk1_mem
    omega
  have hsub :
      ((Finset.range (N + 1)).filter fun n => seq f n ≤ N) ⊆ Finset.range (tri (k + 1)) := by
    intro n hn
    have hmn : seq f n ≤ N := (Finset.mem_filter.1 hn).2
    have hrun_lt : runStart f (blockState n).1 < runStart f (k + 1) := by
      unfold seq at hmn
      omega
    have hblk_lt : (blockState n).1 < k + 1 := (runStart_strictMono f).lt_iff_lt.1 hrun_lt
    have hn_eq := blockState_eq_tri_add n
    have hr_le := blockState_snd_le n
    have hn_lt : n < tri ((blockState n).1 + 1) := by
      rw [tri_succ]
      omega
    have htri_le : tri ((blockState n).1 + 1) ≤ tri (k + 1) :=
      tri_strictMono.monotone (by omega)
    exact Finset.mem_range.2 (lt_of_lt_of_le hn_lt htri_le)
  have hcard : countingFn (seq f) N ≤ (k + 2) ^ 2 := by
    change ((Finset.range (N + 1)).filter fun n => seq f n ≤ N).card ≤ (k + 2) ^ 2
    calc
      ((Finset.range (N + 1)).filter fun n => seq f n ≤ N).card
          ≤ (Finset.range (tri (k + 1))).card := Finset.card_le_card hsub
      _ = tri (k + 1) := Finset.card_range _
      _ ≤ (k + 2) ^ 2 := tri_succ_le_sq k
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  have hpow_le_N : (2 ^ (2 ^ (2 * k + 10)) : ℕ) ≤ N :=
    le_trans (runStart_ge_pow f hk_ge_1) hk_le_N
  have hpow_le_N_real : (2 : ℝ) ^ (2 ^ (2 * k + 10)) ≤ (N : ℝ) := by
    exact_mod_cast hpow_le_N
  have hlogN : (2 : ℝ) ^ (2 * k + 9) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (2 ^ (2 * k + 10))) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow_le_N_real
    rw [Real.log_pow] at h1
    have h2 : ((2 ^ (2 * k + 10) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k + 9) * 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show 2 * k + 10 = (2 * k + 9) + 1 by omega, pow_succ]
    have h3 : (2 : ℝ) ^ (2 * k + 9) ≤ ((2 ^ (2 * k + 10) : ℕ) : ℝ) * Real.log 2 := by
      rw [h2, mul_assoc]
      have h2log : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith only [hlog2]
      calc
        (2 : ℝ) ^ (2 * k + 9) = (2 : ℝ) ^ (2 * k + 9) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (2 * k + 9) * (2 * Real.log 2) :=
          mul_le_mul_of_nonneg_left h2log (by positivity)
    exact le_trans h3 h1
  have hloglogN : (k : ℝ) + 2 ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.log ((2 : ℝ) ^ (2 * k + 9)) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by positivity) hlogN
    rw [Real.log_pow] at h1
    have h2 : (k : ℝ) + 2 ≤ ((2 * k + 9 : ℕ) : ℝ) * Real.log 2 := by
      have h3 : ((2 * k + 9 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((2 * k + 9 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      have h4 : (k : ℝ) + 2 ≤ ((2 * k + 9 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        push_cast
        linarith only []
      exact le_trans h4 h3
    exact le_trans h2 h1
  have hcard_real : (countingFn (seq f) N : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
    exact_mod_cast hcard
  have hsq : ((k : ℝ) + 2) ^ 2 ≤ (Real.log (Real.log (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg k) (by norm_num)) hloglogN 2
  exact le_trans hcard_real hsq

private lemma exists_small_irrational_step {ξ ε : ℝ} (hξ : Irrational ξ) (hε : 0 < ε) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ 0 < |(q : ℝ) * ξ - a| ∧ |(q : ℝ) * ξ - a| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨q, hq_pos, _, hq_approx⟩ := Real.exists_nat_abs_mul_sub_round_le ξ (Nat.succ_pos N)
  refine ⟨q, round ((q : ℝ) * ξ), hq_pos, ?_, ?_⟩
  · refine abs_pos.2 ?_
    intro h0
    apply hξ
    refine ⟨(round ((q : ℝ) * ξ) : ℚ) / (q : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (Nat.cast_ne_zero.2 hq_pos.ne')]
    linarith only [h0]
  · have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
    have h2 : (N : ℝ) < (((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      linarith only []
    have h3 : 1 < (((N + 1 : ℕ) : ℝ) + 1) * ε :=
      lt_trans h1 (mul_lt_mul_of_pos_right h2 hε)
    have hinv_lt : 1 / (((N + 1 : ℕ) : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [h3]
    exact lt_of_le_of_lt hq_approx hinv_lt

private lemma exists_arith_prog_close {x₀ y₀ δ : ℝ} {M : ℕ}
    (hδ : 0 < |δ|) (hM : 1 ≤ (M : ℝ) * |δ|) :
    ∃ (j : ℕ) (z : ℤ), j ≤ M ∧ |x₀ + (j : ℝ) * δ - (y₀ + (z : ℝ))| < |δ| := by
  rcases lt_or_gt_of_ne (abs_pos.1 hδ) with hδ_neg | hδ_pos
  · have habs : |δ| = -δ := abs_of_neg hδ_neg
    have hd_pos : 0 < -δ := neg_pos.2 hδ_neg
    rw [habs] at hM ⊢
    let t := Int.fract (x₀ - y₀)
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    have ht1 : t < 1 := Int.fract_lt_one _
    let j : ℕ := ⌊t / (-δ)⌋₊
    refine ⟨j, ⌊x₀ - y₀⌋, ?_, ?_⟩
    · have hdiv : t / (-δ) < (M : ℝ) := by
        rw [div_lt_iff₀ hd_pos]
        linarith
      exact Nat.le_of_lt ((Nat.floor_lt (div_nonneg ht0 hd_pos.le)).2 hdiv)
    · have hj_le : (j : ℝ) * (-δ) ≤ t :=
        (le_div_iff₀ hd_pos).1 (Nat.floor_le (div_nonneg ht0 hd_pos.le))
      have hj_gt : t < ((j : ℝ) + 1) * (-δ) :=
        (div_lt_iff₀ hd_pos).1 (Nat.lt_floor_add_one (t / (-δ)))
      have heq : x₀ + (j : ℝ) * δ - (y₀ + (⌊x₀ - y₀⌋ : ℝ)) = t - (j : ℝ) * (-δ) := by
        dsimp only [t, Int.fract]
        ring
      rw [heq]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have habs : |δ| = δ := abs_of_pos hδ_pos
    rw [habs] at hM ⊢
    let t := Int.fract (y₀ - x₀)
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    have ht1 : t < 1 := Int.fract_lt_one _
    let j : ℕ := ⌊t / δ⌋₊
    refine ⟨j, -⌊y₀ - x₀⌋, ?_, ?_⟩
    · have hdiv : t / δ < (M : ℝ) := by
        rw [div_lt_iff₀ hδ_pos]
        linarith
      exact Nat.le_of_lt ((Nat.floor_lt (div_nonneg ht0 hδ_pos.le)).2 hdiv)
    · have hj_le : (j : ℝ) * δ ≤ t :=
        (le_div_iff₀ hδ_pos).1 (Nat.floor_le (div_nonneg ht0 hδ_pos.le))
      have hj_gt : t < ((j : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ_pos).1 (Nat.lt_floor_add_one (t / δ))
      have heq : x₀ + (j : ℝ) * δ - (y₀ + ((-⌊y₀ - x₀⌋ : ℤ) : ℝ)) = (j : ℝ) * δ - t := by
        dsimp only [t, Int.fract]
        push_cast
        ring
      rw [heq]
      exact abs_lt.2 ⟨by linarith, by linarith⟩

private lemma dense_seq (f : ℕ → ℕ) (ξ : ℝ) (hξ : Irrational ξ) :
    Dense (Set.range fun n => (↑(ξ * seq f n) : AddCircle (1 : ℝ))) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective y
  change (↑y₀ : AddCircle (1 : ℝ)) = y at hy₀
  subst hy₀
  obtain ⟨q, a, _, hδ_pos, hδ_lt⟩ := exists_small_irrational_step hξ hε
  set δ : ℝ := (q : ℝ) * ξ - a
  let M : ℕ := ⌈1 / |δ|⌉₊
  have hM : 1 ≤ (M : ℝ) * |δ| := by
    have hceil : 1 / |δ| ≤ (M : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hδ_pos).1 hceil
  let k : ℕ := M * q
  set x₀ : ℝ := (runStart f k : ℝ) * ξ
  obtain ⟨j, z, hjM, hclose⟩ := exists_arith_prog_close (x₀ := x₀) (y₀ := y₀) hδ_pos hM
  let n : ℕ := tri k + j * q
  have hjk : j * q ≤ k := Nat.mul_le_mul_right q hjM
  have hseq_n : seq f n = runStart f k + j * q := by
    unfold seq
    rw [blockState_tri_add k (j * q) hjk]
  refine ⟨(↑(ξ * seq f n) : AddCircle (1 : ℝ)), ?_, ⟨n, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  have hle := round_le (ξ * (seq f n : ℝ) - y₀) (z + (j : ℤ) * a)
  have heq :
      ξ * (seq f n : ℝ) - y₀ - ((z + (j : ℤ) * a : ℤ) : ℝ) =
        x₀ + (j : ℝ) * δ - (y₀ + (z : ℝ)) := by
    rw [hseq_n]
    push_cast
    dsimp only [x₀, δ]
    ring
  rw [heq] at hle
  exact lt_of_le_of_lt hle (lt_trans hclose hδ_lt)

theorem exists_dense_of_growth_and_sparsity (f : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, f n ≤ m n) ∧
      (∀ᶠ N : ℕ in atTop, (countingFn m N : ℝ) ≤ (Real.log (Real.log N)) ^ 2) ∧
      ∀ ξ : ℝ, Irrational ξ →
        Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) :=
  ⟨seq f, seq_strictMono f, le_seq f, countingFn_seq_le f, dense_seq f⟩

end OpenProofs.Bugeaud06
