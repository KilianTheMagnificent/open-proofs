import FormalConjectures.Wikipedia.CollatzConjecture
import OpenProofs.Lib.CollatzReach

/-!
# Real-exponent lower bounds on how many numbers reach `1` under the Collatz map

Let `π(x) = {n : ℕ | n ≤ x ∧ ∃ m, CollatzConjecture.collatzStep^[m] n = 1}.ncard`.

1. `crp_crandall`: real-exponent form `C * x ^ (log 2 / log 22) ≤ π(x)` for all `x ≥ 1`,
   derived directly from `OpenProofs.Lib.CollatzReach.cr_many` by monotonicity.
2. `crp_krasikov_lagarias_nat`: a discrete Mellin / Abel-summation proof of the
   Krasikov-Lagarias difference-inequality bound modulo `M = 3 * M3` (odd `M3 ≥ 3`):
   given rational lower bounds `A2 / D ≤ 2 ^ (-s)` and `A32 / D ≤ (3 / 2) ^ s` and a
   nonnegative integer dual certificate `w : ℕ → ℕ` satisfying
     `D * w r ≤ A2 * w ((2 * r) % M) + A32 * crpD M3 w r`  for all `r < M`,
   with strict inequality at `r = 1`, we obtain `C * x ^ s ≤ π(x)` for all `x ≥ 1`.
3. `crp_three_sevenths`: Krasikov (1989) exponent `c = 3 / 7` at modulus `M = 9`.
-/

namespace OpenProofs.Lib.CollatzReachPow

open CollatzConjecture
open OpenProofs.Lib.CollatzReach

/- Part 1: Real-exponent Crandall bound from `CollatzReach.cr_many` -/

theorem crp_crandall :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ (Real.log 2 / Real.log 22) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
  refine ⟨1 / 2, by norm_num, fun x hx => ?_⟩
  set c : ℝ := Real.log 2 / Real.log 22
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog22_pos : 0 < Real.log 22 := Real.log_pos (by norm_num)
  have hc_nonneg : 0 ≤ c := div_nonneg hlog2_pos.le hlog22_pos.le
  set d : ℕ := Nat.log 22 x
  have hlow : 22 ^ d ≤ x := Nat.pow_log_le_self 22 (by omega)
  have hhigh : x < 22 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hsub : {n : ℕ | n ≤ 22 ^ d ∧ ∃ m, collatzStep^[m] n = 1} ⊆
      {n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1} :=
    fun n hn => ⟨le_trans hn.1 hlow, hn.2⟩
  have hfin : {n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.Finite :=
    (Set.finite_Iic x).subset (fun _ h => h.1)
  have hcard_nat : 2 ^ d ≤ {n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard :=
    le_trans (cr_many d) (Set.ncard_le_ncard hsub hfin)
  have hcard_real : (2 : ℝ) ^ d ≤
      ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
    exact_mod_cast hcard_nat
  have h22c : (22 : ℝ) ^ c = 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 22)]
    have hmul : Real.log 22 * c = Real.log 2 := by
      dsimp [c]
      exact mul_div_cancel₀ (Real.log 2) hlog22_pos.ne'
    rw [hmul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hx_le : (x : ℝ) ≤ (22 : ℝ) ^ (d + 1) := by
    exact_mod_cast hhigh.le
  have hpow_le : (x : ℝ) ^ c ≤ (2 : ℝ) ^ (d + 1) := by
    calc (x : ℝ) ^ c ≤ ((22 : ℝ) ^ (d + 1)) ^ c :=
          Real.rpow_le_rpow (Nat.cast_nonneg x) hx_le hc_nonneg
      _ = ((22 : ℝ) ^ c) ^ (d + 1) := by
          rw [← Real.rpow_natCast (22 : ℝ) (d + 1), ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (2 : ℝ) ^ (d + 1) := by rw [h22c]
  calc (1 / 2 : ℝ) * (x : ℝ) ^ c
      ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (d + 1) := by nlinarith
    _ = (2 : ℝ) ^ d := by rw [pow_succ]; ring
    _ ≤ ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := hcard_real

/- Part 2: General discrete-Mellin Krasikov-Lagarias engine -/

def crpReaches (n : ℕ) : Prop := ∃ m, collatzStep^[m] n = 1

lemma crp_iter_zero (m : ℕ) : collatzStep^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, collatzStep, if_pos (by decide : Even 0)]

lemma crp_not_zero : ¬ crpReaches 0 := by
  rintro ⟨m, hm⟩
  rw [crp_iter_zero] at hm
  omega

lemma crp_one : crpReaches 1 := ⟨0, rfl⟩

lemma crp_double_iff (n : ℕ) : crpReaches (2 * n) ↔ crpReaches n := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hm
      omega
    | succ m =>
      rw [Function.iterate_succ_apply] at hm
      have hstep : collatzStep (2 * n) = n := by
        rw [collatzStep, if_pos (even_two_mul n)]
        omega
      rw [hstep] at hm
      exact ⟨m, hm⟩
  · exact cr_reach_double n

lemma crp_odd_pred (b : ℕ) (hb : b % 3 = 2) (hr : crpReaches b) :
    crpReaches ((2 * b - 1) / 3) := by
  obtain ⟨m, hm⟩ := hr
  set n := (2 * b - 1) / 3
  have h3n : 3 * n + 1 = 2 * b := by omega
  have hn_odd : n % 2 = 1 := by omega
  refine ⟨m + 2, ?_⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  have h1 : collatzStep n = 2 * b := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega), h3n]
  have h2 : collatzStep (2 * b) = b := by
    rw [collatzStep, if_pos (even_two_mul b)]
    omega
  rw [h1, h2]
  exact hm

/-- Multiplicative inverse of `2` modulo an odd modulus `M`. -/
def crpHalfMod (M r : ℕ) : ℕ :=
  if r % 2 = 0 then r / 2 else (r + M) / 2

lemma crpHalfMod_lt (M r : ℕ) (hodd : M % 2 = 1) (hr : r < M) : crpHalfMod M r < M := by
  unfold crpHalfMod
  split_ifs <;> omega

lemma crp_two_mul_halfMod (M r : ℕ) (hodd : M % 2 = 1) (hr : r < M) :
    (2 * crpHalfMod M r) % M = r := by
  unfold crpHalfMod
  split_ifs with h
  · have : 2 * (r / 2) = r := by omega
    rw [this, Nat.mod_eq_of_lt hr]
  · have : 2 * ((r + M) / 2) = r + M := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

lemma crp_halfMod_two_mul (M r : ℕ) (hodd : M % 2 = 1) (hr : r < M) :
    crpHalfMod M ((2 * r) % M) = r := by
  unfold crpHalfMod
  by_cases hlt : 2 * r < M
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · have hmod : (2 * r) % M = 2 * r - M := by
      have hsub : 2 * r = (2 * r - M) + M := by omega
      have hlt2 : 2 * r - M < M := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    split_ifs <;> omega

lemma crp_two_mul_mod_of_halfMod (M b r : ℕ) (hodd : M % 2 = 1) (hr : r < M)
    (hb : b % M = crpHalfMod M r) : (2 * b) % M = r := by
  have hlt := crpHalfMod_lt M r hodd hr
  rw [Nat.mul_mod, hb, ← Nat.mod_eq_of_lt hlt, ← Nat.mul_mod, crp_two_mul_halfMod M r hodd hr]

section Counting

open Classical in
noncomputable def crpSet (M r N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n % M = r ∧ crpReaches n)

noncomputable def crpCount (M r N : ℕ) : ℕ := (crpSet M r N).card

open Classical in
noncomputable def crpOddSet (M r N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ crpReaches n)

noncomputable def crpOddCount (M r N : ℕ) : ℕ := (crpOddSet M r N).card

lemma crpCount_zero (M r : ℕ) : crpCount M r 0 = 0 := by
  simp [crpCount, crpSet]

lemma crpCount_mono (M r : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    crpCount M r N₁ ≤ crpCount M r N₂ := by
  apply Finset.card_le_card
  intro n hn
  simp only [crpSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

lemma crpCount_one_pos (M : ℕ) (hM : 1 < M) : 1 ≤ crpCount M 1 1 := by
  have hmem : 1 ∈ crpSet M 1 1 := by
    simp [crpSet, Nat.mod_eq_of_lt hM, crp_one]
  exact Finset.card_pos.mpr ⟨1, hmem⟩

lemma crpCount_sum_eq_ncard (M N : ℕ) (hM : 0 < M) :
    ∑ r ∈ Finset.range M, crpCount M r N =
      {n : ℕ | n ≤ N ∧ crpReaches n}.ncard := by
  classical
  have htot :
      ∑ r ∈ Finset.range M, crpCount M r N =
        ((Finset.Icc 1 N).filter crpReaches).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n => n % M) (t := Finset.range M)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold crpCount
      congr 1
      ext n
      simp only [crpSet, Finset.mem_filter, Finset.mem_Icc]
      tauto
    · intro n _
      exact Finset.mem_range.mpr (Nat.mod_lt n hM)
  rw [htot]
  have hset : (↑((Finset.Icc 1 N).filter crpReaches) : Set ℕ) =
      {n : ℕ | n ≤ N ∧ crpReaches n} := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hle⟩, hr⟩
      exact ⟨hle, hr⟩
    · rintro ⟨hle, hr⟩
      have hpos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact crp_not_zero hr
      exact ⟨⟨hpos, hle⟩, hr⟩
  rw [← hset, Set.ncard_coe_finset]

/-- Exact split of `crpSet M r N` into even numbers (bijecting with `crpSet M (r/2) (N/2)`)
and odd numbers (`crpOddSet M r N`). -/
lemma crp_even_odd_decomp (M r N : ℕ) (hodd : M % 2 = 1) (hr : r < M) :
    crpCount M r N = crpCount M (crpHalfMod M r) (N / 2) + crpOddCount M r N := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := crpSet M r N) (p := fun n => n % 2 = 0)
  unfold crpCount crpOddCount
  rw [← hsplit]
  have hodd_eq : (crpSet M r N).filter (fun n => ¬ n % 2 = 0) = crpOddSet M r N := by
    ext n
    simp only [crpSet, crpOddSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h3, h4⟩, by omega⟩
  have heven_eq :
      ((crpSet M r N).filter (fun n => n % 2 = 0)).card =
        (crpSet M (crpHalfMod M r) (N / 2)).card := by
    symm
    refine Finset.card_bij (fun a _ => 2 * a) ?_ ?_ ?_
    · intro a ha
      simp only [crpSet, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      refine ⟨⟨⟨by omega, by omega⟩, crp_two_mul_mod_of_halfMod M a r hodd hr ha.2.1,
        (crp_double_iff a).mpr ha.2.2⟩, by omega⟩
    · intro a₁ _ a₂ _ h
      omega
    · intro n hn
      simp only [crpSet, Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n / 2, ?_, by omega⟩
      simp only [crpSet, Finset.mem_filter, Finset.mem_Icc]
      have ha1 : 1 ≤ n / 2 := by omega
      have h2a : 2 * (n / 2) = n := by omega
      have hmod : (n / 2) % M = crpHalfMod M r := by
        have hMpos : 0 < M := by omega
        have hlt : (n / 2) % M < M := Nat.mod_lt _ hMpos
        have h2mod : (2 * ((n / 2) % M)) % M = r := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h2a, hn.1.2.1]
        have := congrArg (crpHalfMod M) h2mod
        rwa [crp_halfMod_two_mul M ((n / 2) % M) hodd hlt] at this
      have hreach : crpReaches (n / 2) := by
        rw [← crp_double_iff (n / 2), h2a]
        exact hn.1.2.2
      exact ⟨⟨ha1, by omega⟩, hmod, hreach⟩
  rw [hodd_eq, heven_eq]

/-- Grouping odd counts modulo `M = 3 * M3` into a residue class modulo `M3`. -/
lemma crpOddCount_split3 (M3 q N : ℕ) (hq : q < M3) :
    crpOddCount (3 * M3) q N + crpOddCount (3 * M3) (q + M3) N +
      crpOddCount (3 * M3) (q + 2 * M3) N = crpOddCount M3 q N := by
  classical
  have hd1 : Disjoint (crpOddSet (3 * M3) q N) (crpOddSet (3 * M3) (q + M3) N) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [crpOddSet, Finset.mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (crpOddSet (3 * M3) q N ∪ crpOddSet (3 * M3) (q + M3) N)
      (crpOddSet (3 * M3) (q + 2 * M3) N) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [crpOddSet, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  unfold crpOddCount
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
  congr 1
  ext n
  simp only [crpOddSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ((⟨h1, h2, hmod, h3⟩ | ⟨h1, h2, hmod, h3⟩) | ⟨h1, h2, hmod, h3⟩)
    · refine ⟨h1, h2, ?_, h3⟩
      have : (n % (3 * M3)) % M3 = n % M3 := Nat.mod_mod_of_dvd n (dvd_mul_left M3 3)
      rw [← this, hmod, Nat.mod_eq_of_lt hq]
    · refine ⟨h1, h2, ?_, h3⟩
      have : (n % (3 * M3)) % M3 = n % M3 := Nat.mod_mod_of_dvd n (dvd_mul_left M3 3)
      rw [← this, hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    · refine ⟨h1, h2, ?_, h3⟩
      have : (n % (3 * M3)) % M3 = n % M3 := Nat.mod_mod_of_dvd n (dvd_mul_left M3 3)
      rw [← this, hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  · rintro ⟨h1, h2, hmod, h3⟩
    have hlt : n % (3 * M3) < 3 * M3 := Nat.mod_lt n (by omega)
    have hsub : (n % (3 * M3)) % M3 = q := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M3 3), hmod]
    have hdiv : n % (3 * M3) / M3 < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < M3)]
      omega
    have hdecomp : n % (3 * M3) = q + M3 * (n % (3 * M3) / M3) := by
      have := Nat.mod_add_div (n % (3 * M3)) M3
      rw [hsub] at this
      exact this.symm
    generalize hteq : n % (3 * M3) / M3 = t at hdiv hdecomp
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; left; exact ⟨h1, h2, by omega, h3⟩
    · left; right; exact ⟨h1, h2, by omega, h3⟩
    · right; exact ⟨h1, h2, by omega, h3⟩

/-- Collatz odd-predecessor inequality (B_q): every `b ∈ crpSet (3*M3) (halfMod (3*M3) (3*q+1)) (k/2)`
produces a distinct odd predecessor `n = (2*b - 1)/3 ∈ crpOddSet M3 q (k/3)`. -/
lemma crp_collatz_ineq (M3 q kv : ℕ) (hodd : M3 % 2 = 1) (hq : q < M3) :
    crpCount (3 * M3) (crpHalfMod (3 * M3) (3 * q + 1)) (kv / 2) ≤
      crpOddCount M3 q (kv / 3) := by
  classical
  have hModd : (3 * M3) % 2 = 1 := by omega
  have h3q1 : 3 * q + 1 < 3 * M3 := by omega
  refine Finset.card_le_card_of_injOn (fun b => (2 * b - 1) / 3) ?_ ?_
  · intro b hb
    simp only [crpSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb
    simp only [crpOddSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have h2b_mod : (2 * b) % (3 * M3) = 3 * q + 1 :=
      crp_two_mul_mod_of_halfMod (3 * M3) b (3 * q + 1) hModd h3q1 hb.2.1
    have h2b_mod3 : (2 * b) % 3 = 1 := by
      have : ((2 * b) % (3 * M3)) % 3 = (2 * b) % 3 :=
        Nat.mod_mod_of_dvd (2 * b) (dvd_mul_right 3 M3)
      omega
    have hb3 : b % 3 = 2 := by omega
    set n := (2 * b - 1) / 3
    have h3n : 3 * n + 1 = 2 * b := by omega
    have hn_pos : 1 ≤ n := by omega
    have hn_le : n ≤ kv / 3 := by
      have hb_le : b ≤ kv / 2 := hb.1.2
      omega
    have hn_odd : n % 2 = 1 := by omega
    have hn_mod : n % M3 = q := by
      have h3n_mod : (3 * n) % (3 * M3) = 3 * q := by
        have h1 : (3 * n + 1) % (3 * M3) = 3 * q + 1 := by rw [h3n]; exact h2b_mod
        have h2 : (3 * n) % (3 * M3) < 3 * M3 := Nat.mod_lt _ (by omega)
        have h3 : (3 * n + 1) % (3 * M3) = ((3 * n) % (3 * M3) + 1) % (3 * M3) := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 3 * M3)]
        have hlt_or : (3 * n) % (3 * M3) + 1 < 3 * M3 ∨ (3 * n) % (3 * M3) + 1 = 3 * M3 := by omega
        rcases hlt_or with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at h3; omega
        · rw [heq, Nat.mod_self] at h3; omega
      rw [Nat.mul_mod_mul_left] at h3n_mod
      omega
    exact ⟨⟨hn_pos, hn_le⟩, hn_odd, hn_mod, crp_odd_pred b hb3 hb.2.2⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    dsimp only at heq
    simp only [crpSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
    have h2b₁ : (2 * b₁) % (3 * M3) = 3 * q + 1 :=
      crp_two_mul_mod_of_halfMod (3 * M3) b₁ (3 * q + 1) hModd h3q1 hb₁.2.1
    have h2b₂ : (2 * b₂) % (3 * M3) = 3 * q + 1 :=
      crp_two_mul_mod_of_halfMod (3 * M3) b₂ (3 * q + 1) hModd h3q1 hb₂.2.1
    have hm1 : (2 * b₁) % 3 = 1 := by
      have := Nat.mod_mod_of_dvd (2 * b₁) (dvd_mul_right 3 M3); omega
    have hm2 : (2 * b₂) % 3 = 1 := by
      have := Nat.mod_mod_of_dvd (2 * b₂) (dvd_mul_right 3 M3); omega
    omega

end Counting

/- Part 3: Pointwise combined inequality and discrete Mellin telescoping -/

def crpLam (M3 : ℕ) (w : ℕ → ℕ) (q : ℕ) : ℕ :=
  min (w q) (min (w (q + M3)) (w (q + 2 * M3)))

def crpD (M3 : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r % 3 = 2 then crpLam M3 w (((2 * r - 1) % (3 * M3)) / 3) else 0

lemma crp_sOf_mod3 (M3 q : ℕ) (hodd : M3 % 2 = 1) (hq : q < M3) :
    crpHalfMod (3 * M3) (3 * q + 1) % 3 = 2 := by
  have hModd : (3 * M3) % 2 = 1 := by omega
  have h2 := crp_two_mul_halfMod (3 * M3) (3 * q + 1) hModd (by omega)
  have h3 := Nat.mod_mod_of_dvd (2 * crpHalfMod (3 * M3) (3 * q + 1)) (dvd_mul_right 3 M3)
  omega

lemma crp_sOf_left_inv (M3 q : ℕ) (hodd : M3 % 2 = 1) (hq : q < M3) :
    ((2 * crpHalfMod (3 * M3) (3 * q + 1) - 1) % (3 * M3)) / 3 = q := by
  unfold crpHalfMod
  split_ifs with h
  · have h1 : 2 * ((3 * q + 1) / 2) - 1 = 3 * q := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : 3 * q < 3 * M3)]
    omega
  · have h1 : 2 * ((3 * q + 1 + 3 * M3) / 2) - 1 = 3 * q + 3 * M3 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 3 * q < 3 * M3)]
    omega

lemma crp_sOf_right_inv (M3 r : ℕ) (hodd : M3 % 2 = 1) (hr : r < 3 * M3) (hr3 : r % 3 = 2) :
    crpHalfMod (3 * M3) (3 * (((2 * r - 1) % (3 * M3)) / 3) + 1) = r := by
  have hModd : (3 * M3) % 2 = 1 := by omega
  have h2r1_mod3 : ((2 * r - 1) % (3 * M3)) % 3 = 0 := by
    have := Nat.mod_mod_of_dvd (2 * r - 1) (dvd_mul_right 3 M3)
    omega
  have h3q : 3 * (((2 * r - 1) % (3 * M3)) / 3) = (2 * r - 1) % (3 * M3) := by omega
  have hEq : 3 * (((2 * r - 1) % (3 * M3)) / 3) + 1 = (2 * r) % (3 * M3) := by
    rw [h3q]
    have hlt : (2 * r - 1) % (3 * M3) < 3 * M3 := Nat.mod_lt _ (by omega)
    have hlt1 : (2 * r - 1) % (3 * M3) + 1 < 3 * M3 := by omega
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    have hmod_add : (2 * r) % (3 * M3) = ((2 * r - 1) % (3 * M3) + 1 % (3 * M3)) % (3 * M3) := by
      conv_lhs => rw [h2r]
      exact Nat.add_mod (2 * r - 1) 1 (3 * M3)
    rw [hmod_add, Nat.mod_eq_of_lt (by omega : 1 < 3 * M3), Nat.mod_eq_of_lt hlt1]
  rw [hEq, crp_halfMod_two_mul (3 * M3) r hModd hr]

/-- Reindexing the Collatz sum over `q < M3` into a sum over `r < 3 * M3` with `crpD`. -/
lemma crp_sum_dOf (M3 : ℕ) (hodd : M3 % 2 = 1) (w : ℕ → ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ Finset.range M3, (crpLam M3 w q : ℝ) * f (crpHalfMod (3 * M3) (3 * q + 1)) =
      ∑ r ∈ Finset.range (3 * M3), (crpD M3 w r : ℝ) * f r := by
  have hModd : (3 * M3) % 2 = 1 := by omega
  have hfilter :
      ∑ r ∈ Finset.range (3 * M3), (crpD M3 w r : ℝ) * f r =
        ∑ r ∈ (Finset.range (3 * M3)).filter (fun r => r % 3 = 2),
          (crpLam M3 w (((2 * r - 1) % (3 * M3)) / 3) : ℝ) * f r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold crpD
    split_ifs <;> simp
  rw [hfilter]
  refine Finset.sum_nbij (fun q => crpHalfMod (3 * M3) (3 * q + 1)) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨crpHalfMod_lt (3 * M3) (3 * q + 1) hModd (by omega), crp_sOf_mod3 M3 q hodd hq⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
    have h1 := crp_sOf_left_inv M3 q₁ hodd hq₁
    have h2 := crp_sOf_left_inv M3 q₂ hodd hq₂
    rw [heq] at h1
    omega
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨((2 * r - 1) % (3 * M3)) / 3, ?_, crp_sOf_right_inv M3 r hodd hr.1 hr.2⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have := Nat.mod_lt (2 * r - 1) (by omega : 0 < 3 * M3)
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [crp_sOf_left_inv M3 q hodd hq]

/-- Reindexing the `crpHalfMod` sum over `r < M` via the bijection `r ↦ (2 * r) % M`. -/
lemma crp_sum_halfMod (M : ℕ) (hodd : M % 2 = 1) (w : ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range M, w r * f (crpHalfMod M r) =
      ∑ r ∈ Finset.range M, w ((2 * r) % M) * f r := by
  symm
  refine Finset.sum_nbij (fun r => (2 * r) % M) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr ⊢
    exact Nat.mod_lt _ (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have h1 := crp_halfMod_two_mul M r₁ hodd hr₁
    have h2 := crp_halfMod_two_mul M r₂ hodd hr₂
    rw [heq] at h1
    omega
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_range] at hr
    exact ⟨crpHalfMod M r, Finset.mem_coe.mpr (Finset.mem_range.mpr (crpHalfMod_lt M r hodd hr)),
      crp_two_mul_halfMod M r hodd hr⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [crp_halfMod_two_mul M r hodd hr]

/-- Splitting a sum over `Finset.range (3 * M3)` into `q, q + M3, q + 2 * M3` for `q < M3`. -/
lemma crp_sum_range_three_mul (M3 : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (3 * M3), f r =
      ∑ q ∈ Finset.range M3, (f q + f (q + M3) + f (q + 2 * M3)) := by
  have h1 : 3 * M3 = M3 + M3 + M3 := by ring
  rw [h1, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : M3 + q = q + M3 := by omega
  have e2 : M3 + M3 + q = q + 2 * M3 := by omega
  rw [e1, e2]

/-- Pointwise nonnegativity of the combined Krasikov-Lagarias linear combination at `z = kv / 3`. -/
lemma crp_pointwise_ineq (M3 kv : ℕ) (hodd : M3 % 2 = 1) (w : ℕ → ℕ) :
    0 ≤ ∑ r ∈ Finset.range (3 * M3),
      ((w r : ℝ) * (crpCount (3 * M3) r (kv / 3) : ℝ) -
        (w ((2 * r) % (3 * M3)) : ℝ) * (crpCount (3 * M3) r (kv / 6) : ℝ) -
        (crpD M3 w r : ℝ) * (crpCount (3 * M3) r (kv / 2) : ℝ)) := by
  set M := 3 * M3
  have hModd : M % 2 = 1 := by omega
  have hdiv6 : (kv / 3) / 2 = kv / 6 := Nat.div_div_eq_div_mul kv 3 2
  have hstep1 :
      ∑ q ∈ Finset.range M3,
        (crpLam M3 w q : ℝ) * (crpCount M (crpHalfMod M (3 * q + 1)) (kv / 2) : ℝ) ≤
      ∑ q ∈ Finset.range M3,
        (crpLam M3 w q : ℝ) * (crpOddCount M3 q (kv / 3) : ℝ) := by
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact_mod_cast crp_collatz_ineq M3 q kv hodd hq
  have hstep2 :
      ∑ q ∈ Finset.range M3,
        (crpLam M3 w q : ℝ) * (crpOddCount M3 q (kv / 3) : ℝ) ≤
      ∑ r ∈ Finset.range M, (w r : ℝ) * (crpOddCount M r (kv / 3) : ℝ) := by
    rw [crp_sum_range_three_mul M3 (fun r => (w r : ℝ) * (crpOddCount M r (kv / 3) : ℝ))]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    have hsp : (crpOddCount M3 q (kv / 3) : ℝ) =
        (crpOddCount M q (kv / 3) : ℝ) + (crpOddCount M (q + M3) (kv / 3) : ℝ) +
          (crpOddCount M (q + 2 * M3) (kv / 3) : ℝ) := by
      exact_mod_cast (crpOddCount_split3 M3 q (kv / 3) hq).symm
    rw [hsp]
    have h0 : (crpLam M3 w q : ℝ) ≤ (w q : ℝ) := by
      exact_mod_cast (min_le_left _ _ : crpLam M3 w q ≤ w q)
    have h1 : (crpLam M3 w q : ℝ) ≤ (w (q + M3) : ℝ) := by
      exact_mod_cast (le_trans (min_le_right _ _) (min_le_left _ _) : crpLam M3 w q ≤ w (q + M3))
    have h2 : (crpLam M3 w q : ℝ) ≤ (w (q + 2 * M3) : ℝ) := by
      exact_mod_cast (le_trans (min_le_right _ _) (min_le_right _ _) : crpLam M3 w q ≤ w (q + 2 * M3))
    have hc0 : (0 : ℝ) ≤ crpOddCount M q (kv / 3) := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ crpOddCount M (q + M3) (kv / 3) := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ crpOddCount M (q + 2 * M3) (kv / 3) := Nat.cast_nonneg _
    nlinarith
  have hodd_sub :
      ∑ r ∈ Finset.range M, (w r : ℝ) * (crpOddCount M r (kv / 3) : ℝ) =
      ∑ r ∈ Finset.range M, (w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
      ∑ r ∈ Finset.range M, (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) := by
    rw [← crp_sum_halfMod M hModd (fun r => (w r : ℝ)) (fun r => (crpCount M r (kv / 6) : ℝ)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hdec := crp_even_odd_decomp M r (kv / 3) hModd hr
    rw [hdiv6] at hdec
    have hdecR : (crpCount M r (kv / 3) : ℝ) =
        (crpCount M (crpHalfMod M r) (kv / 6) : ℝ) + (crpOddCount M r (kv / 3) : ℝ) := by
      exact_mod_cast hdec
    rw [hdecR]
    ring
  have hd_eq := crp_sum_dOf M3 hodd w (fun r => (crpCount M r (kv / 2) : ℝ))
  have hcomb :
      ∑ r ∈ Finset.range M, (crpD M3 w r : ℝ) * (crpCount M r (kv / 2) : ℝ) ≤
      ∑ r ∈ Finset.range M, (w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
      ∑ r ∈ Finset.range M, (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) := by
    rw [← hd_eq, ← hodd_sub]
    exact le_trans hstep1 hstep2
  have hrewrite :
      ∑ r ∈ Finset.range M,
        ((w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
          (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) -
          (crpD M3 w r : ℝ) * (crpCount M r (kv / 2) : ℝ)) =
      ∑ r ∈ Finset.range M, (w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
      ∑ r ∈ Finset.range M, (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) -
      ∑ r ∈ Finset.range M, (crpD M3 w r : ℝ) * (crpCount M r (kv / 2) : ℝ) := by
    simp only [Finset.sum_sub_distrib]
  linarith

/- Part 4: Universal telescoping lemma and discrete Mellin sum -/

lemma crp_cast_pos {n : ℕ} (h : 1 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast (by omega : 0 < n)

lemma crp_sum_sub_telescope (g : ℕ → ℝ) (a d : ℕ) :
    ∑ j ∈ Finset.range d, (g (a + j) - g (a + j + 1)) = g a - g (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have e : a + (d + 1) = a + d + 1 := by omega
    rw [e]
    ring

/-- Universal telescoping lemma for `k ↦ f (k / d) * (g k - g (k + 1))`. -/
lemma crp_sum_div_telescope (d U : ℕ) (hd : 1 ≤ d) (f g : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.Ico 1 (d * U), f (k / d) * (g k - g (k + 1)) =
      ∑ m ∈ Finset.Ico 1 U, f m * (g (d * m) - g (d * (m + 1))) := by
  induction U with
  | zero => simp
  | succ U ih =>
    cases U with
    | zero =>
      simp only [Finset.Ico_self, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hdiv : k / d = 0 := Nat.div_eq_of_lt (by omega : k < d)
      rw [hdiv, hf0, zero_mul]
    | succ U' =>
      set U := U' + 1
      have hUpos : 1 ≤ U := by omega
      have h1 : 1 ≤ d * U := Nat.mul_pos hd hUpos
      have hmul_eq : d * (U + 1) = d * U + d := by ring
      have h2 : d * U ≤ d * (U + 1) := by omega
      rw [← Finset.sum_Ico_consecutive _ h1 h2, ih]
      have hrhs : ∑ m ∈ Finset.Ico 1 (U + 1), f m * (g (d * m) - g (d * (m + 1))) =
          (∑ m ∈ Finset.Ico 1 U, f m * (g (d * m) - g (d * (m + 1)))) +
            f U * (g (d * U) - g (d * (U + 1))) := by
        rw [Finset.sum_Ico_succ_top hUpos]
      rw [hrhs]
      congr 1
      have hshift :
          ∑ k ∈ Finset.Ico (d * U) (d * (U + 1)), f (k / d) * (g k - g (k + 1)) =
            ∑ j ∈ Finset.range d, f ((d * U + j) / d) * (g (d * U + j) - g (d * U + j + 1)) := by
        refine Finset.sum_nbij (fun k => k - d * U) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Ico] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨d * U + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp only
          omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hk' : d * U + (k - d * U) = k := by omega
          rw [hk']
      rw [hshift]
      have hconst :
          ∑ j ∈ Finset.range d, f ((d * U + j) / d) * (g (d * U + j) - g (d * U + j + 1)) =
            ∑ j ∈ Finset.range d, f U * (g (d * U + j) - g (d * U + j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hdiv : (d * U + j) / d = U := by
          rw [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hj, add_zero]
        rw [hdiv]
      rw [hconst, ← Finset.mul_sum, crp_sum_sub_telescope, ← hmul_eq]

noncomputable def crpPhi (s : ℝ) (f : ℕ → ℝ) (U : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 U, f n * ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s))

lemma crp_rpow_step_nonneg {s : ℝ} (hs : 0 < s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ a ^ (-s) - b ^ (-s) := by
  have hle : b ^ (-s) ≤ a ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
  linarith

lemma crpPhi_nonneg {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (U : ℕ) :
    0 ≤ crpPhi s f U := by
  refine Finset.sum_nonneg fun n hn => ?_
  rw [Finset.mem_Ico] at hn
  refine mul_nonneg (hf n) (crp_rpow_step_nonneg hs (crp_cast_pos hn.1) ?_)
  exact_mod_cast Nat.le_succ n

lemma crpPhi_mono {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {U₁ U₂ : ℕ}
    (h1 : 1 ≤ U₁) (h12 : U₁ ≤ U₂) :
    crpPhi s f U₁ ≤ crpPhi s f U₂ := by
  unfold crpPhi
  rw [← Finset.sum_Ico_consecutive _ h1 h12]
  have htail : 0 ≤ ∑ n ∈ Finset.Ico U₁ U₂, f n * ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
    refine Finset.sum_nonneg fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    refine mul_nonneg (hf n) (crp_rpow_step_nonneg hs (crp_cast_pos (le_trans h1 hn.1)) ?_)
    exact_mod_cast Nat.le_succ n
  linarith

/-- Main real-valued discrete-Mellin theorem from an arbitrary valid certificate `w`. -/
theorem crp_krasikov_lagarias
    (M3 : ℕ) (hM3 : 3 ≤ M3) (hodd : M3 % 2 = 1)
    (s : ℝ) (hs : 0 < s)
    (w : ℕ → ℕ) (Wmax : ℕ) (hWmax : 0 < Wmax) (hw_le : ∀ r < 3 * M3, w r ≤ Wmax)
    (δ : ℝ) (hδ : 0 < δ)
    (hcert : ∀ r < 3 * M3,
      (w r : ℝ) ≤ (2 : ℝ) ^ (-s) * (w ((2 * r) % (3 * M3)) : ℝ) +
        (3 / 2 : ℝ) ^ s * (crpD M3 w r : ℝ))
    (hcert1 : (w 1 : ℝ) + δ ≤ (2 : ℝ) ^ (-s) * (w 2 : ℝ) +
      (3 / 2 : ℝ) ^ s * (crpD M3 w 1 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ s ≤ ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
  set M := 3 * M3
  have hMgt2 : 2 < M := by omega
  have h2pow_lt : (2 : ℝ) ^ (-s) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-s) := by linarith
  have heven : ∀ K : ℕ, 1 ≤ K →
      (δ / (Wmax : ℝ)) * ((2 * K : ℕ) : ℝ) ^ s ≤
        ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) := by
    intro K hK
    set g : ℕ → ℝ := fun k => ((k : ℝ) / 3) ^ (-s)
    have hsum_nonneg :
        0 ≤ ∑ kv ∈ Finset.Ico 1 (6 * K),
          (g kv - g (kv + 1)) *
            ∑ r ∈ Finset.range M,
              ((w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
                (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) -
                (crpD M3 w r : ℝ) * (crpCount M r (kv / 2) : ℝ)) := by
      refine Finset.sum_nonneg fun kv hkv => ?_
      rw [Finset.mem_Ico] at hkv
      refine mul_nonneg ?_ (crp_pointwise_ineq M3 kv hodd w)
      have hkv_pos : (0 : ℝ) < (kv : ℝ) / 3 := by
        have := crp_cast_pos hkv.1
        linarith
      refine crp_rpow_step_nonneg hs hkv_pos ?_
      have : (kv : ℝ) ≤ ((kv + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ kv
      linarith
    have hswap :
        ∑ kv ∈ Finset.Ico 1 (6 * K),
          (g kv - g (kv + 1)) *
            ∑ r ∈ Finset.range M,
              ((w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
                (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) -
                (crpD M3 w r : ℝ) * (crpCount M r (kv / 2) : ℝ)) =
        ∑ r ∈ Finset.range M,
          ((w r : ℝ) * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) -
            (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
              crpPhi s (fun n => (crpCount M r n : ℝ)) K -
            (crpD M3 w r : ℝ) * (3 / 2 : ℝ) ^ s *
              crpPhi s (fun n => (crpCount M r n : ℝ)) (3 * K)) := by
      have h1 : ∀ kv,
          (g kv - g (kv + 1)) *
            ∑ r ∈ Finset.range M,
              ((w r : ℝ) * (crpCount M r (kv / 3) : ℝ) -
                (w ((2 * r) % M) : ℝ) * (crpCount M r (kv / 6) : ℝ) -
                (crpD M3 w r : ℝ) * (crpCount M r (kv / 2) : ℝ)) =
          ∑ r ∈ Finset.range M,
            ((w r : ℝ) * ((crpCount M r (kv / 3) : ℝ) * (g kv - g (kv + 1))) -
              (w ((2 * r) % M) : ℝ) * ((crpCount M r (kv / 6) : ℝ) * (g kv - g (kv + 1))) -
              (crpD M3 w r : ℝ) * ((crpCount M r (kv / 2) : ℝ) * (g kv - g (kv + 1)))) := by
        intro kv
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      set fr : ℕ → ℝ := fun n => (crpCount M r n : ℝ)
      have hf0 : fr 0 = 0 := by simp [fr, crpCount_zero]
      have ht3 :
          ∑ kv ∈ Finset.Ico 1 (6 * K), fr (kv / 3) * (g kv - g (kv + 1)) =
            crpPhi s fr (2 * K) := by
        have h6 : 6 * K = 3 * (2 * K) := by ring
        rw [h6, crp_sum_div_telescope 3 (2 * K) (by omega) fr g hf0]
        refine Finset.sum_congr rfl fun m _ => ?_
        have eg1 : g (3 * m) = (m : ℝ) ^ (-s) := by
          dsimp [g]; push_cast; ring_nf
        have eg2 : g (3 * (m + 1)) = ((m + 1 : ℕ) : ℝ) ^ (-s) := by
          dsimp [g]; push_cast; ring_nf
        rw [eg1, eg2]
      have ht6 :
          ∑ kv ∈ Finset.Ico 1 (6 * K), fr (kv / 6) * (g kv - g (kv + 1)) =
            (2 : ℝ) ^ (-s) * crpPhi s fr K := by
        rw [crp_sum_div_telescope 6 K (by omega) fr g hf0, crpPhi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have eg1 : g (6 * m) = (2 : ℝ) ^ (-s) * (m : ℝ) ^ (-s) := by
          dsimp [g]
          have harg : ((6 * m : ℕ) : ℝ) / 3 = 2 * (m : ℝ) := by push_cast; ring
          rw [harg, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
        have eg2 : g (6 * (m + 1)) = (2 : ℝ) ^ (-s) * ((m + 1 : ℕ) : ℝ) ^ (-s) := by
          dsimp [g]
          have harg : ((6 * (m + 1) : ℕ) : ℝ) / 3 = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [harg, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        rw [eg1, eg2]; ring
      have ht2 :
          ∑ kv ∈ Finset.Ico 1 (6 * K), fr (kv / 2) * (g kv - g (kv + 1)) =
            (3 / 2 : ℝ) ^ s * crpPhi s fr (3 * K) := by
        have h6 : 6 * K = 2 * (3 * K) := by ring
        rw [h6, crp_sum_div_telescope 2 (3 * K) (by omega) fr g hf0, crpPhi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have h23 : (2 / 3 : ℝ) ^ (-s) = (3 / 2 : ℝ) ^ s := by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
          norm_num
        have eg1 : g (2 * m) = (3 / 2 : ℝ) ^ s * (m : ℝ) ^ (-s) := by
          dsimp [g]
          have harg : ((2 * m : ℕ) : ℝ) / 3 = (2 / 3 : ℝ) * (m : ℝ) := by push_cast; ring
          rw [harg, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m), h23]
        have eg2 : g (2 * (m + 1)) = (3 / 2 : ℝ) ^ s * ((m + 1 : ℕ) : ℝ) ^ (-s) := by
          dsimp [g]
          have harg : ((2 * (m + 1) : ℕ) : ℝ) / 3 = (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [harg, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), h23]
        rw [eg1, eg2]; ring
      change (w r : ℝ) * (∑ kv ∈ Finset.Ico 1 (6 * K), fr (kv / 3) * (g kv - g (kv + 1))) -
        (w ((2 * r) % M) : ℝ) * (∑ kv ∈ Finset.Ico 1 (6 * K), fr (kv / 6) * (g kv - g (kv + 1))) -
        (crpD M3 w r : ℝ) * (∑ kv ∈ Finset.Ico 1 (6 * K), fr (kv / 2) * (g kv - g (kv + 1))) = _
      rw [ht3, ht6, ht2]; ring
    rw [hswap] at hsum_nonneg
    set Δ : ℕ → ℝ := fun r =>
      (2 : ℝ) ^ (-s) * (w ((2 * r) % M) : ℝ) + (3 / 2 : ℝ) ^ s * (crpD M3 w r : ℝ) - (w r : ℝ)
    have hmain :
        ∑ r ∈ Finset.range M, Δ r * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) ≤
          ∑ r ∈ Finset.range M,
            (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
              ∑ m ∈ Finset.Ico K (2 * K),
                (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
      have hterm : ∀ r ∈ Finset.range M,
          (w r : ℝ) * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) -
            (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
              crpPhi s (fun n => (crpCount M r n : ℝ)) K -
            (crpD M3 w r : ℝ) * (3 / 2 : ℝ) ^ s *
              crpPhi s (fun n => (crpCount M r n : ℝ)) (3 * K) ≤
          - (Δ r * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K)) +
            (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
              ∑ m ∈ Finset.Ico K (2 * K),
                (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
        intro r _
        have hsplitK :
            crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) =
              crpPhi s (fun n => (crpCount M r n : ℝ)) K +
                ∑ m ∈ Finset.Ico K (2 * K),
                  (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
          unfold crpPhi
          exact (Finset.sum_Ico_consecutive _ hK (by omega : K ≤ 2 * K)).symm
        have hmono3 :
            crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) ≤
              crpPhi s (fun n => (crpCount M r n : ℝ)) (3 * K) :=
          crpPhi_mono hs _ (fun n => Nat.cast_nonneg _) (by omega) (by omega)
        have hcoeff_nonneg : 0 ≤ (crpD M3 w r : ℝ) * (3 / 2 : ℝ) ^ s := by positivity
        have hmul3 :
            (crpD M3 w r : ℝ) * (3 / 2 : ℝ) ^ s *
              crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) ≤
            (crpD M3 w r : ℝ) * (3 / 2 : ℝ) ^ s *
              crpPhi s (fun n => (crpCount M r n : ℝ)) (3 * K) :=
          mul_le_mul_of_nonneg_left hmono3 hcoeff_nonneg
        have hid :
            (w r : ℝ) * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) -
              (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
                crpPhi s (fun n => (crpCount M r n : ℝ)) K -
              (crpD M3 w r : ℝ) * (3 / 2 : ℝ) ^ s *
                crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) =
            - (Δ r * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K)) +
              (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
                ∑ m ∈ Finset.Ico K (2 * K),
                  (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
          dsimp [Δ]
          rw [hsplitK]
          ring
        linarith
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_le
      linarith
    have hrhs_le :
        ∑ r ∈ Finset.range M,
          (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
            ∑ m ∈ Finset.Ico K (2 * K),
              (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) ≤
        (Wmax : ℝ) * (1 - (2 : ℝ) ^ (-s)) *
          ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) * ((2 * K : ℕ) : ℝ) ^ (-s) := by
      have htel :
          ∑ m ∈ Finset.Ico K (2 * K), ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) =
            (K : ℝ) ^ (-s) - ((2 * K : ℕ) : ℝ) ^ (-s) := by
        have hshift :
            ∑ m ∈ Finset.Ico K (2 * K), ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) =
              ∑ j ∈ Finset.range K, (((K + j : ℕ) : ℝ) ^ (-s) - (((K + j) + 1 : ℕ) : ℝ) ^ (-s)) := by
          refine Finset.sum_nbij (fun m => m - K) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
          · intro m₁ hm₁ m₂ hm₂ heq; dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂; omega
          · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
            refine ⟨K + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
            dsimp only; omega
          · intro m hm; rw [Finset.mem_Ico] at hm
            have hmk : K + (m - K) = m := by omega
            conv_rhs => rw [hmk]
        rw [hshift, crp_sum_sub_telescope (fun n : ℕ => (n : ℝ) ^ (-s)) K K]
        have h2K : K + K = 2 * K := by omega
        rw [h2K]
      have hscale :
          (2 : ℝ) ^ (-s) * ((K : ℝ) ^ (-s) - ((2 * K : ℕ) : ℝ) ^ (-s)) =
            (1 - (2 : ℝ) ^ (-s)) * ((2 * K : ℕ) : ℝ) ^ (-s) := by
        have h2Km : ((2 * K : ℕ) : ℝ) ^ (-s) = (2 : ℝ) ^ (-s) * (K : ℝ) ^ (-s) := by
          push_cast
          exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg K)
        rw [h2Km]
        ring
      have hper_r : ∀ r ∈ Finset.range M,
          (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
            ∑ m ∈ Finset.Ico K (2 * K),
              (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) ≤
          (Wmax : ℝ) * (1 - (2 : ℝ) ^ (-s)) * (crpCount M r (2 * K) : ℝ) *
            ((2 * K : ℕ) : ℝ) ^ (-s) := by
        intro r _
        have hw_r : (w ((2 * r) % M) : ℝ) ≤ (Wmax : ℝ) := by
          exact_mod_cast hw_le ((2 * r) % M) (Nat.mod_lt _ (by omega))
        have hinner :
            ∑ m ∈ Finset.Ico K (2 * K),
              (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) ≤
            (crpCount M r (2 * K) : ℝ) *
              ∑ m ∈ Finset.Ico K (2 * K), ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          refine mul_le_mul_of_nonneg_right ?_ ?_
          · exact_mod_cast crpCount_mono M r (le_of_lt hm.2)
          · refine crp_rpow_step_nonneg hs (crp_cast_pos (le_trans hK hm.1)) ?_
            exact_mod_cast Nat.le_succ m
        have hinner_nonneg :
            0 ≤ ∑ m ∈ Finset.Ico K (2 * K),
              (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
          refine Finset.sum_nonneg fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          refine mul_nonneg (Nat.cast_nonneg _)
            (crp_rpow_step_nonneg hs (crp_cast_pos (le_trans hK hm.1)) ?_)
          exact_mod_cast Nat.le_succ m
        rw [htel] at hinner
        have h1 : (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) *
            ∑ m ∈ Finset.Ico K (2 * K),
              (crpCount M r m : ℝ) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) ≤
            (Wmax : ℝ) * (2 : ℝ) ^ (-s) *
              ((crpCount M r (2 * K) : ℝ) * ((K : ℝ) ^ (-s) - ((2 * K : ℕ) : ℝ) ^ (-s))) := by
          have ha : 0 ≤ (2 : ℝ) ^ (-s) := by positivity
          have hb : 0 ≤ (Wmax : ℝ) := Nat.cast_nonneg _
          have hstep_w :
              (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) ≤ (Wmax : ℝ) * (2 : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right hw_r ha
          calc (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) * _
              ≤ (Wmax : ℝ) * (2 : ℝ) ^ (-s) * _ :=
                mul_le_mul_of_nonneg_right hstep_w hinner_nonneg
            _ ≤ (Wmax : ℝ) * (2 : ℝ) ^ (-s) * _ :=
                mul_le_mul_of_nonneg_left hinner (mul_nonneg hb ha)
        calc (w ((2 * r) % M) : ℝ) * (2 : ℝ) ^ (-s) * _
            ≤ (Wmax : ℝ) * (2 : ℝ) ^ (-s) *
                ((crpCount M r (2 * K) : ℝ) * ((K : ℝ) ^ (-s) - ((2 * K : ℕ) : ℝ) ^ (-s))) := h1
          _ = (Wmax : ℝ) * (crpCount M r (2 * K) : ℝ) *
                ((2 : ℝ) ^ (-s) * ((K : ℝ) ^ (-s) - ((2 * K : ℕ) : ℝ) ^ (-s))) := by ring
          _ = (Wmax : ℝ) * (1 - (2 : ℝ) ^ (-s)) * (crpCount M r (2 * K) : ℝ) *
                ((2 * K : ℕ) : ℝ) ^ (-s) := by rw [hscale]; ring
      calc ∑ r ∈ Finset.range M, _
          ≤ ∑ r ∈ Finset.range M,
              (Wmax : ℝ) * (1 - (2 : ℝ) ^ (-s)) * (crpCount M r (2 * K) : ℝ) *
                ((2 * K : ℕ) : ℝ) ^ (-s) := Finset.sum_le_sum hper_r
        _ = (Wmax : ℝ) * (1 - (2 : ℝ) ^ (-s)) *
              (∑ r ∈ Finset.range M, (crpCount M r (2 * K) : ℝ)) *
                ((2 * K : ℕ) : ℝ) ^ (-s) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (Wmax : ℝ) * (1 - (2 : ℝ) ^ (-s)) *
              ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) *
                ((2 * K : ℕ) : ℝ) ^ (-s) := by
              have hsum_ncard :
                  ∑ r ∈ Finset.range M, (crpCount M r (2 * K) : ℝ) =
                    ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) := by
                exact_mod_cast crpCount_sum_eq_ncard M (2 * K) (by omega)
              rw [hsum_ncard]
    have hlhs_ge :
        δ * (1 - (2 : ℝ) ^ (-s)) ≤
          ∑ r ∈ Finset.range M, Δ r * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) := by
      have hterm_nonneg : ∀ r ∈ Finset.range M,
          0 ≤ Δ r * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) := by
        intro r hr
        rw [Finset.mem_range] at hr
        refine mul_nonneg ?_ (crpPhi_nonneg hs _ (fun n => Nat.cast_nonneg _) _)
        have hc := hcert r hr
        dsimp [Δ]; linarith
      have h1mem : (1 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hsingle :
          Δ 1 * crpPhi s (fun n => (crpCount M 1 n : ℝ)) (2 * K) ≤
            ∑ r ∈ Finset.range M, Δ r * crpPhi s (fun n => (crpCount M r n : ℝ)) (2 * K) :=
        Finset.single_le_sum hterm_nonneg h1mem
      have hΔ1 : δ ≤ Δ 1 := by
        dsimp [Δ]
        have h21 : (2 * 1) % M = 2 := Nat.mod_eq_of_lt hMgt2
        rw [h21]
        linarith
      have hΦ1 : 1 - (2 : ℝ) ^ (-s) ≤ crpPhi s (fun n => (crpCount M 1 n : ℝ)) (2 * K) := by
        have h2le : 2 ≤ 2 * K := by omega
        have hmono : crpPhi s (fun n => (crpCount M 1 n : ℝ)) 2 ≤
            crpPhi s (fun n => (crpCount M 1 n : ℝ)) (2 * K) :=
          crpPhi_mono hs _ (fun n => Nat.cast_nonneg _) (by omega) h2le
        have hΦ2 : crpPhi s (fun n => (crpCount M 1 n : ℝ)) 2 =
            (crpCount M 1 1 : ℝ) * (1 - (2 : ℝ) ^ (-s)) := by
          unfold crpPhi
          have hIco : Finset.Ico 1 2 = {1} := by decide
          rw [hIco, Finset.sum_singleton]
          norm_num
        have hc1 : (1 : ℝ) ≤ (crpCount M 1 1 : ℝ) := by
          exact_mod_cast crpCount_one_pos M (by omega)
        nlinarith
      have hΦ1_nonneg : 0 ≤ crpPhi s (fun n => (crpCount M 1 n : ℝ)) (2 * K) :=
        crpPhi_nonneg hs _ (fun n => Nat.cast_nonneg _) _
      calc δ * (1 - (2 : ℝ) ^ (-s))
          ≤ δ * crpPhi s (fun n => (crpCount M 1 n : ℝ)) (2 * K) :=
            mul_le_mul_of_nonneg_left hΦ1 hδ.le
        _ ≤ Δ 1 * crpPhi s (fun n => (crpCount M 1 n : ℝ)) (2 * K) :=
            mul_le_mul_of_nonneg_right hΔ1 hΦ1_nonneg
        _ ≤ _ := hsingle
    have hcomb := le_trans hlhs_ge (le_trans hmain hrhs_le)
    have hcancel :
        δ ≤ (Wmax : ℝ) * ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) *
          ((2 * K : ℕ) : ℝ) ^ (-s) := by
      have hmul : δ * (1 - (2 : ℝ) ^ (-s)) ≤
          ((Wmax : ℝ) * ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) *
            ((2 * K : ℕ) : ℝ) ^ (-s)) * (1 - (2 : ℝ) ^ (-s)) := by
        linarith
      exact le_of_mul_le_mul_right hmul h1sub_pos
    have hWpos : (0 : ℝ) < (Wmax : ℝ) := Nat.cast_pos.mpr hWmax
    have h2Kpos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by positivity
    have hrpow_mul : ((2 * K : ℕ) : ℝ) ^ (-s) * ((2 * K : ℕ) : ℝ) ^ s = 1 := by
      rw [← Real.rpow_add h2Kpos, neg_add_cancel, Real.rpow_zero]
    have hmul_s : δ * ((2 * K : ℕ) : ℝ) ^ s ≤
        (Wmax : ℝ) * ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcancel (Real.rpow_nonneg h2Kpos.le s)
      calc δ * ((2 * K : ℕ) : ℝ) ^ s
          ≤ (Wmax : ℝ) * ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) *
              (((2 * K : ℕ) : ℝ) ^ (-s) * ((2 * K : ℕ) : ℝ) ^ s) := by linarith
        _ = (Wmax : ℝ) * ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) := by
              rw [hrpow_mul, mul_one]
    rw [div_mul_eq_mul_div, div_le_iff₀ hWpos]
    linarith
  refine ⟨min 1 ((δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s)), ?_, fun x hx => ?_⟩
  · exact lt_min (by norm_num) (by positivity)
  · by_cases hx1 : x = 1
    · subst hx1
      have h1 : (1 : ℝ) ≤ ({n : ℕ | n ≤ 1 ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
        have hfin : {n : ℕ | n ≤ 1 ∧ ∃ m, collatzStep^[m] n = 1}.Finite :=
          (Set.finite_Iic 1).subset (fun _ h => h.1)
        have hpos : 0 < {n : ℕ | n ≤ 1 ∧ ∃ m, collatzStep^[m] n = 1}.ncard :=
          (Set.ncard_pos hfin).mpr ⟨1, le_rfl, crp_one⟩
        exact_mod_cast hpos
      have hc_le : min 1 ((δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s)) ≤ 1 := min_le_left _ _
      simpa using le_trans hc_le h1
    · set K := x / 2
      have hK : 1 ≤ K := by omega
      have h2K_le : 2 * K ≤ x := by omega
      have hx_le : x ≤ 2 * (2 * K) := by omega
      have hsub : {n : ℕ | n ≤ 2 * K ∧ crpReaches n} ⊆
          {n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1} :=
        fun n hn => ⟨le_trans hn.1 h2K_le, hn.2⟩
      have hfin : {n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.Finite :=
        (Set.finite_Iic x).subset (fun _ h => h.1)
      have hcard_le : ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) ≤
          ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
      have hx_pow : (x : ℝ) ^ s ≤ (2 : ℝ) ^ s * ((2 * K : ℕ) : ℝ) ^ s := by
        have h1 : (x : ℝ) ≤ 2 * ((2 * K : ℕ) : ℝ) := by exact_mod_cast hx_le
        calc (x : ℝ) ^ s ≤ (2 * ((2 * K : ℕ) : ℝ)) ^ s :=
              Real.rpow_le_rpow (Nat.cast_nonneg x) h1 hs.le
          _ = (2 : ℝ) ^ s * ((2 * K : ℕ) : ℝ) ^ s :=
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      have h2mul : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      have hC_le : min 1 ((δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s)) ≤
          (δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s) := min_le_right _ _
      calc min 1 ((δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s)) * (x : ℝ) ^ s
          ≤ ((δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s)) * (x : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (Nat.cast_nonneg x) s)
        _ ≤ ((δ / (Wmax : ℝ)) * (2 : ℝ) ^ (-s)) * ((2 : ℝ) ^ s * ((2 * K : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hx_pow (by positivity)
        _ = (δ / (Wmax : ℝ)) * ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ s) * ((2 * K : ℕ) : ℝ) ^ s := by
            ring
        _ = (δ / (Wmax : ℝ)) * ((2 * K : ℕ) : ℝ) ^ s := by rw [h2mul, mul_one]
        _ ≤ ({n : ℕ | n ≤ 2 * K ∧ crpReaches n}.ncard : ℝ) := heven K hK
        _ ≤ ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := hcard_le

/- Part 5: Decidable `Nat` certificate bridge (zero `_unsafe_rec`) -/

def crpCheckBelow (P : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun r ih => ih && P r)

lemma crpCheckBelow_spec (P : ℕ → Bool) (n : ℕ) (h : crpCheckBelow P n = true) :
    ∀ r < n, P r = true := by
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
    simp only [crpCheckBelow, Bool.and_eq_true] at h
    intro r hr
    by_cases heq : r = n
    · subst heq; exact h.2
    · exact ih h.1 r (by omega)

lemma crp_rat_pow_two_neg {A D p q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hnat : A ^ q * 2 ^ p ≤ D ^ q) :
    (A : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow : ((A : ℝ) / (D : ℝ)) ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have hexp : -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -(p : ℝ) := by
      field_simp [hqpos.ne']
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow,
      div_le_iff₀ (pow_pos hDpos q)]
    have hnatR : (A : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q := by exact_mod_cast hnat
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    rw [← mul_le_mul_iff_left₀ h2pos]
    calc (A : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q := hnatR
      _ = ((2 : ℝ) ^ p)⁻¹ * (D : ℝ) ^ q * (2 : ℝ) ^ p := by
          field_simp [h2pos.ne']
  exact le_of_pow_le_pow_left₀ hq.ne' (by positivity) hpow

lemma crp_rat_pow_three_halves {A D p q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hnat : A ^ q * 2 ^ p ≤ 3 ^ p * D ^ q) :
    (A : ℝ) / (D : ℝ) ≤ (3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow : ((A : ℝ) / (D : ℝ)) ^ q ≤ ((3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have hexp : (p : ℝ) / (q : ℝ) * (q : ℝ) = (p : ℝ) := div_mul_cancel₀ _ hqpos.ne'
    rw [hexp, Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (pow_pos hDpos q) (by positivity)]
    exact_mod_cast hnat
  exact le_of_pow_le_pow_left₀ hq.ne' (by positivity) hpow

/-- Pure-`Nat` wrapper around `crp_krasikov_lagarias`: once `A2, A32, D` and the `Nat` check
pass (e.g. via `decide +kernel`), the real-exponent bound follows immediately. -/
theorem crp_krasikov_lagarias_nat
    (M3 : ℕ) (hM3 : 3 ≤ M3) (hodd : M3 % 2 = 1)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (A2 A32 D Wmax : ℕ) (hD : 0 < D) (hWmax : 0 < Wmax)
    (hA2 : A2 ^ q * 2 ^ p ≤ D ^ q)
    (hA32 : A32 ^ q * 2 ^ p ≤ 3 ^ p * D ^ q)
    (w : ℕ → ℕ)
    (hcheck : crpCheckBelow (fun r =>
      decide (w r ≤ Wmax ∧ D * w r ≤ A2 * w ((2 * r) % (3 * M3)) + A32 * crpD M3 w r))
      (3 * M3) = true)
    (hstrict1 : D * w 1 < A2 * w 2 + A32 * crpD M3 w 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
  have hall := crpCheckBelow_spec _ _ hcheck
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hr2 := crp_rat_pow_two_neg hD hq hA2
  have hr32 := crp_rat_pow_three_halves hD hq hA32
  refine crp_krasikov_lagarias M3 hM3 hodd ((p : ℝ) / (q : ℝ)) (by positivity)
    w Wmax hWmax ?_ (1 / (D : ℝ)) (by positivity) ?_ ?_
  · intro r hr
    exact (of_decide_eq_true (hall r hr)).1
  · intro r hr
    have hnat : (D : ℝ) * (w r : ℝ) ≤
        (A2 : ℝ) * (w ((2 * r) % (3 * M3)) : ℝ) + (A32 : ℝ) * (crpD M3 w r : ℝ) := by
      exact_mod_cast (of_decide_eq_true (hall r hr)).2
    have hdiv : (w r : ℝ) ≤
        ((A2 : ℝ) / (D : ℝ)) * (w ((2 * r) % (3 * M3)) : ℝ) +
          ((A32 : ℝ) / (D : ℝ)) * (crpD M3 w r : ℝ) := by
      rw [← mul_le_mul_iff_right₀ hDpos]
      have hl : (w r : ℝ) * (D : ℝ) = (D : ℝ) * (w r : ℝ) := by ring
      have hr' : (((A2 : ℝ) / (D : ℝ)) * (w ((2 * r) % (3 * M3)) : ℝ) +
          ((A32 : ℝ) / (D : ℝ)) * (crpD M3 w r : ℝ)) * (D : ℝ) =
          (A2 : ℝ) * (w ((2 * r) % (3 * M3)) : ℝ) + (A32 : ℝ) * (crpD M3 w r : ℝ) := by
        field_simp [hDpos.ne']
      linarith
    have hm1 : ((A2 : ℝ) / (D : ℝ)) * (w ((2 * r) % (3 * M3)) : ℝ) ≤
        (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) * (w ((2 * r) % (3 * M3)) : ℝ) :=
      mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg _)
    have hm2 : ((A32 : ℝ) / (D : ℝ)) * (crpD M3 w r : ℝ) ≤
        (3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (crpD M3 w r : ℝ) :=
      mul_le_mul_of_nonneg_right hr32 (Nat.cast_nonneg _)
    linarith
  · have hnat1 : (D : ℝ) * (w 1 : ℝ) + 1 ≤
        (A2 : ℝ) * (w 2 : ℝ) + (A32 : ℝ) * (crpD M3 w 1 : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hstrict1)
    have hdiv1 : (w 1 : ℝ) + 1 / (D : ℝ) ≤
        ((A2 : ℝ) / (D : ℝ)) * (w 2 : ℝ) + ((A32 : ℝ) / (D : ℝ)) * (crpD M3 w 1 : ℝ) := by
      rw [← mul_le_mul_iff_right₀ hDpos]
      have hl : ((w 1 : ℝ) + 1 / (D : ℝ)) * (D : ℝ) = (D : ℝ) * (w 1 : ℝ) + 1 := by
        field_simp [hDpos.ne']
      have hr' : (((A2 : ℝ) / (D : ℝ)) * (w 2 : ℝ) +
          ((A32 : ℝ) / (D : ℝ)) * (crpD M3 w 1 : ℝ)) * (D : ℝ) =
          (A2 : ℝ) * (w 2 : ℝ) + (A32 : ℝ) * (crpD M3 w 1 : ℝ) := by
        field_simp [hDpos.ne']
      linarith
    have hm1 : ((A2 : ℝ) / (D : ℝ)) * (w 2 : ℝ) ≤
        (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) * (w 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg _)
    have hm2 : ((A32 : ℝ) / (D : ℝ)) * (crpD M3 w 1 : ℝ) ≤
        (3 / 2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) * (crpD M3 w 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hr32 (Nat.cast_nonneg _)
    linarith

/- Part 6: Krasikov (1989) `c = 3 / 7` at modulus `M = 9` -/

def crpCert9 (r : ℕ) : ℕ :=
  match r with
  | 1 => 740
  | 2 => 1000
  | 4 => 702
  | 5 => 548
  | 7 => 405
  | 8 => 949
  | _ => 0

/-- Krasikov (1989): at least `C * x ^ (3 / 7)` numbers up to `x` reach `1`. -/
theorem crp_three_sevenths :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      C * (x : ℝ) ^ ((3 : ℝ) / 7) ≤
        ({n : ℕ | n ≤ x ∧ ∃ m, collatzStep^[m] n = 1}.ncard : ℝ) := by
  have h := crp_krasikov_lagarias_nat 3 (by decide) (by decide) 3 7 (by decide) (by decide)
    7429 11897 10000 1000 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    crpCert9 (by decide +kernel) (by decide +kernel)
  simpa using h

end OpenProofs.Lib.CollatzReachPow
