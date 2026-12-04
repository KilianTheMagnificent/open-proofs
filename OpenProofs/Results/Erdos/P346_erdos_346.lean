import FormalConjectures.ErdosProblems.«346»

/-!
# `Erdos346.erdos_346`

Upstream: `Erdos346.erdos_346` (category research solved), `FormalConjectures/ErdosProblems/346.lean` line 45.
Proof idea: We construct a counterexample sequence `A : ℕ → ℕ` using a state machine that follows
Graham's recurrence `A (m + 1) = ∑ i < m, A i + [m even]` (producing `A (m + 2) = A (m + 1) + A m - (-1)^m`
on long stretches), except at a sparse infinite sequence of odd jump indices `n_k` where we set
`A (n_k + 1) = ∑ i < n_k, A i + A n_k / 4`. At every index `m ≥ 8`, an elementary invariant
`4 * A m ≤ 3 * A (m + 1)`, `A (m + 1) ≤ 2 * A m`, and `A m + 1 ≤ ∑ i < m, A i ≤ 2 * A m` gives
strict monotonicity, lacunarity (`5/4 * A m < A (m + 1)`), the prefix-sum bound
`∑ i < m, A i ≤ A (m + 1)` (yielding incompleteness after removing any infinite subset), and
`17/10 < A (n_k + 1) / A n_k` at every jump `n_k ≥ 11`, ruling out convergence to `(1 + √5) / 2`.
Between consecutive jumps `n_k` and `n_{k+1}`, the stretch length is chosen explicitly from
`(A (n_k + 1), A (n_k + 2))` so that Graham's finite-horizon gap descent reaches gap `0` well before
`n_{k+1}`, filling an interval `[X, S - X]` whose overlap persists past every later normal and jump
step, establishing strong completeness.
-/

open Filter Topology Set
open Erdos346

namespace OpenProofs.Erdos346

/- Pure Graham-Fibonacci continuation and explicit stretch length -/

private def fibPair (u v₀ : ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (u, v₀) (fun j p => (p.2, if Even j then p.2 + p.1 - 1 else p.2 + p.1 + 1)) n

private def fibSeq (u v₀ j : ℕ) : ℕ :=
  (fibPair u v₀ j).1

private lemma fibSeq_zero (u v₀ : ℕ) : fibSeq u v₀ 0 = u := rfl

private lemma fibSeq_one (u v₀ : ℕ) : fibSeq u v₀ 1 = v₀ := rfl

private lemma fibSeq_add_two (u v₀ j : ℕ) :
    fibSeq u v₀ (j + 2) =
      if Even j then fibSeq u v₀ (j + 1) + fibSeq u v₀ j - 1
      else fibSeq u v₀ (j + 1) + fibSeq u v₀ j + 1 := rfl

private def stepOffset (u v₀ w x : ℕ) : ℕ :=
  let c := v₀ - 1
  let r := x + c + w + 10
  let r' := r + c
  let sInit := ∑ j ∈ Finset.range r', fibSeq u v₀ j
  let tOdd := r' + 2 * sInit + 2 * r'
  let t1 := max (tOdd + 1) (max (2 * r) (c + 1))
  max (max t1 6) (w + 14)

private def descentRec (u v₀ : ℕ) (w : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun x => (0, x))
    (fun w ih x =>
      let hOff := stepOffset u v₀ w x
      let x' := fibSeq u v₀ hOff
      let res := ih x'
      (max hOff res.1, res.2))
    w

private def stretchLen (u v₀ : ℕ) : ℕ :=
  let vInit := fibSeq u v₀ 0 + fibSeq u v₀ 1 + fibSeq u v₀ 2
  let res := descentRec u v₀ vInit 0
  let c := v₀ - 1
  let m := max res.1 (2 * res.2 + c + 10)
  2 * m + 1

private lemma stretchLen_odd (u v₀ : ℕ) : ¬ Even (stretchLen u v₀) := by
  unfold stretchLen
  simp

private lemma stretchLen_ge (u v₀ : ℕ) : 21 ≤ stretchLen u v₀ := by
  unfold stretchLen
  dsimp only
  omega

/- State machine defining the counterexample sequence `cseq` -/

private structure CounterState where
  curr : ℕ
  next : ℕ
  psum : ℕ
  rem  : ℕ

private def stepState (m : ℕ) (s : CounterState) : CounterState :=
  let curr' := s.next
  let psum' := s.psum + s.curr
  match s.rem with
  | 0 =>
    let next' := psum' + 1
    ⟨curr', next', psum', stretchLen curr' next'⟩
  | 1 =>
    ⟨curr', psum' + curr' / 4, psum', 0⟩
  | r + 2 =>
    ⟨curr', psum' + (if Even (m + 1) then 1 else 0), psum', r + 1⟩

private def st (n : ℕ) : CounterState :=
  Nat.rec (⟨0, 2, 0, 11⟩ : CounterState) (fun m s => stepState m s) n

private lemma st_zero : st 0 = ⟨0, 2, 0, 11⟩ := rfl

private lemma st_succ (m : ℕ) : st (m + 1) = stepState m (st m) := rfl

private def cseq (m : ℕ) : ℕ := (st m).curr

private def psum (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, cseq i

private lemma st_next_eq (m : ℕ) : (st m).next = cseq (m + 1) := by
  unfold cseq
  rw [st_succ, stepState]
  rcases (st m).rem with _ | _ | _ <;> rfl

private lemma st_psum_eq (m : ℕ) : (st m).psum = psum m := by
  induction m with
  | zero => simp [st_zero, psum]
  | succ m ih =>
    rw [psum, Finset.sum_range_succ, ← psum, ← ih]
    rw [st_succ, stepState]
    rcases (st m).rem with _ | _ | _ <;> rfl

private lemma st_parity (m : ℕ) : ¬ Even (m + (st m).rem) := by
  induction m with
  | zero =>
    show ¬ Even (0 + 11)
    decide
  | succ m ih =>
    rw [st_succ, stepState]
    cases hrem : (st m).rem with
    | zero =>
      dsimp only
      have hm : ¬ Even m := by simpa [hrem] using ih
      have hlen : ¬ Even (stretchLen (st m).next ((st m).psum + (st m).curr + 1)) :=
        stretchLen_odd _ _
      rw [Nat.even_add]
      have hm1 : Even (m + 1) := by simp [Nat.even_add_one, hm]
      simp [hm1, hlen]
    | succ r =>
      cases r with
      | zero =>
        dsimp only
        have : m + 1 + 0 = m + 1 := by omega
        simpa [hrem, this] using ih
      | succ r =>
        dsimp only
        have : m + 1 + (r + 1) = m + (r + 2) := by omega
        simpa [hrem, this] using ih

private lemma rem_zero_odd {m : ℕ} (h : (st m).rem = 0) : ¬ Even m := by
  have hp := st_parity m
  simpa [h] using hp

private lemma rem_zero_prev_one {m : ℕ} (hm : 1 ≤ m) (h : (st m).rem = 0) :
    (st (m - 1)).rem = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k - 1 = k by omega]
  rw [show 1 + k = k + 1 by omega, st_succ, stepState] at h
  cases hrem : (st k).rem with
  | zero =>
    rw [hrem] at h
    dsimp only at h
    have hge := stretchLen_ge (st k).next ((st k).psum + (st k).curr + 1)
    omega
  | succ r =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [hrem] at h
      dsimp only at h
      omega

private lemma cseq_succ_of_rem_zero {m : ℕ} (hm : 1 ≤ m) (h : (st m).rem = 0) :
    cseq (m + 1) = psum m + cseq m / 4 := by
  have hprev := rem_zero_prev_one hm h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k - 1 = k by omega] at hprev
  rw [show 1 + k + 1 = (k + 1) + 1 by omega, show 1 + k = k + 1 by omega]
  rw [← st_next_eq (k + 1), ← st_psum_eq (k + 1)]
  rw [st_succ, stepState, hprev]
  simp [cseq, st_succ, stepState, hprev]

private lemma cseq_succ_of_rem_ne_zero {m : ℕ} (hm : 1 ≤ m) (h : (st m).rem ≠ 0) :
    cseq (m + 1) = psum m + (if Even m then 1 else 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k = k + 1 by omega] at h ⊢
  rw [← st_next_eq (k + 1), ← st_psum_eq (k + 1)]
  cases hrem : (st k).rem with
  | zero =>
    have hk_odd : ¬ Even k := rem_zero_odd hrem
    have hk1_even : Even (k + 1) := by simp [Nat.even_add_one, hk_odd]
    rw [if_pos hk1_even]
    simp [st_succ, stepState, hrem]
  | succ r =>
    cases r with
    | zero =>
      exfalso
      apply h
      simp [st_succ, stepState, hrem]
    | succ r =>
      simp [st_succ, stepState, hrem]

private lemma psum_le_cseq_succ {m : ℕ} (hm : 1 ≤ m) : psum m ≤ cseq (m + 1) := by
  by_cases h : (st m).rem = 0
  · rw [cseq_succ_of_rem_zero hm h]; omega
  · rw [cseq_succ_of_rem_ne_zero hm h]; split_ifs <;> omega

private lemma rem_add (m d : ℕ) (hd : d ≤ (st m).rem) :
    (st (m + d)).rem = (st m).rem - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    rw [show m + (d + 1) = (m + d) + 1 by omega, st_succ, stepState]
    cases hcur : (st (m + d)).rem with
    | zero => omega
    | succ r =>
      cases r with
      | zero => dsimp only; omega
      | succ r => dsimp only; omega

private lemma rem_next_jump (m : ℕ) : (st (m + (st m).rem)).rem = 0 := by
  rw [rem_add m (st m).rem le_rfl, Nat.sub_self]

private lemma rem_succ_of_rem_zero {m : ℕ} (h : (st m).rem = 0) :
    (st (m + 1)).rem = stretchLen (cseq (m + 1)) (cseq (m + 2)) := by
  have h1 : (st (m + 1)).rem = stretchLen (st m).next ((st m).psum + (st m).curr + 1) := by
    simp [st_succ, stepState, h]
  have hc1 : (st m).next = cseq (m + 1) := st_next_eq m
  have hc2 : (st m).psum + (st m).curr + 1 = cseq (m + 2) := by
    rw [← st_next_eq (m + 1)]
    simp [st_succ, stepState, h]
  rw [h1, hc1, hc2]

/- Initial values of `st` up to `m = 11` (never evaluates `stretchLen`) -/

private lemma st_1 : st 1 = ⟨2, 0, 0, 10⟩ := by
  change stepState 0 (st 0) = _; rw [st_zero]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_2 : st 2 = ⟨0, 3, 2, 9⟩ := by
  change stepState 1 (st 1) = _; rw [st_1]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_3 : st 3 = ⟨3, 2, 2, 8⟩ := by
  change stepState 2 (st 2) = _; rw [st_2]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_4 : st 4 = ⟨2, 6, 5, 7⟩ := by
  change stepState 3 (st 3) = _; rw [st_3]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_5 : st 5 = ⟨6, 7, 7, 6⟩ := by
  change stepState 4 (st 4) = _; rw [st_4]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_6 : st 6 = ⟨7, 14, 13, 5⟩ := by
  change stepState 5 (st 5) = _; rw [st_5]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_7 : st 7 = ⟨14, 20, 20, 4⟩ := by
  change stepState 6 (st 6) = _; rw [st_6]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_8 : st 8 = ⟨20, 35, 34, 3⟩ := by
  change stepState 7 (st 7) = _; rw [st_7]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_9 : st 9 = ⟨35, 54, 54, 2⟩ := by
  change stepState 8 (st 8) = _; rw [st_8]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_10 : st 10 = ⟨54, 90, 89, 1⟩ := by
  change stepState 9 (st 9) = _; rw [st_9]; simp only [stepState, Nat.even_iff]; norm_num
private lemma st_11 : st 11 = ⟨90, 165, 143, 0⟩ := by
  change stepState 10 (st 10) = _; rw [st_10]; simp only [stepState]

/- Universal growth invariant for `m ≥ 8` -/

private lemma cseq_inv (m : ℕ) (hm : 8 ≤ m) :
    20 ≤ cseq m ∧
    4 * cseq m ≤ 3 * cseq (m + 1) ∧
    cseq (m + 1) ≤ 2 * cseq m ∧
    cseq m + 1 ≤ psum m ∧
    psum m ≤ 2 * cseq m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero =>
    simp only [add_zero]
    have h8c : cseq 8 = 20 := by simp [cseq, st_8]
    have h9c : cseq (8 + 1) = 35 := by simp [cseq, st_9]
    have h8p : psum 8 = 34 := by rw [← st_psum_eq 8, st_8]
    omega
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    set n := 8 + k
    have hSn1 : psum (n + 1) = psum n + cseq n := by
      simp [psum, Finset.sum_range_succ]
    have hAn1_ge : psum n ≤ cseq (n + 1) := psum_le_cseq_succ (by omega)
    have h1' : 20 ≤ cseq (n + 1) := by omega
    have h4' : cseq (n + 1) + 1 ≤ psum (n + 1) := by
      by_cases hr : (st n).rem = 0
      · have heq := cseq_succ_of_rem_zero (by omega) hr
        omega
      · have heq := cseq_succ_of_rem_ne_zero (by omega) hr
        split_ifs at heq <;> omega
    have h5' : psum (n + 1) ≤ 2 * cseq (n + 1) := by omega
    have h23' : 4 * cseq (n + 1) ≤ 3 * cseq (n + 2) ∧ cseq (n + 2) ≤ 2 * cseq (n + 1) := by
      by_cases hr1 : (st (n + 1)).rem = 0
      · have hr0 : (st n).rem = 1 := by
          have := rem_zero_prev_one (m := n + 1) (by omega) hr1
          simpa using this
        have hAn1 : cseq (n + 1) = psum n + (if Even n then 1 else 0) :=
          cseq_succ_of_rem_ne_zero (by omega) (by omega)
        have hAn2 : cseq (n + 2) = psum (n + 1) + cseq (n + 1) / 4 :=
          cseq_succ_of_rem_zero (by omega) hr1
        split_ifs at hAn1 <;> omega
      · have hAn2 : cseq (n + 2) = psum (n + 1) + (if Even (n + 1) then 1 else 0) :=
          cseq_succ_of_rem_ne_zero (by omega) hr1
        by_cases hr0 : (st n).rem = 0
        · have hAn1 : cseq (n + 1) = psum n + cseq n / 4 :=
            cseq_succ_of_rem_zero (by omega) hr0
          split_ifs at hAn2 <;> omega
        · have hAn1 : cseq (n + 1) = psum n + (if Even n then 1 else 0) :=
            cseq_succ_of_rem_ne_zero (by omega) hr0
          split_ifs at hAn1 hAn2 <;> omega
    rw [show 8 + (k + 1) = n + 1 by omega]
    exact ⟨h1', h23'.1, h23'.2, h4', h5'⟩

private lemma cseq_strictMono : StrictMono fun k => cseq (8 + k) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h := cseq_inv (8 + k) (by omega)
  rw [show 8 + (k + 1) = (8 + k) + 1 by omega]
  omega

private lemma cseq_lt_iff {i j : ℕ} (hi : 8 ≤ i) (hj : 8 ≤ j) :
    cseq i < cseq j ↔ i < j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [cseq_strictMono.lt_iff_lt]
  omega

private lemma cseq_le_iff {i j : ℕ} (hi : 8 ≤ i) (hj : 8 ≤ j) :
    cseq i ≤ cseq j ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, cseq_lt_iff hj hi]

private lemma cseq_inj {i j : ℕ} (hi : 8 ≤ i) (hj : 8 ≤ j) (h : cseq i = cseq j) : i = j := by
  have h1 : i ≤ j := (cseq_le_iff hi hj).1 h.le
  have h2 : j ≤ i := (cseq_le_iff hj hi).1 h.ge
  omega

private lemma cseq_linear_lb {a j : ℕ} (ha : 8 ≤ a) : j + 20 ≤ cseq (a + j) := by
  induction j with
  | zero =>
    simp only [zero_add, add_zero]
    exact (cseq_inv a ha).1
  | succ j ih =>
    have hlt : cseq (a + j) < cseq (a + (j + 1)) :=
      (cseq_lt_iff (by omega) (by omega)).2 (by omega)
    omega

/- Three of the four counterexample properties -/

private lemma cseq_isLacunary : IsLacunary cseq := by
  refine ⟨5 / 4, by norm_num, Filter.eventually_atTop.mpr ⟨8, fun k hk => ?_⟩⟩
  have h := cseq_inv k hk
  have h1 : (20 : ℝ) ≤ (cseq k : ℝ) := by exact_mod_cast h.1
  have h2 : (4 : ℝ) * (cseq k : ℝ) ≤ 3 * (cseq (k + 1) : ℝ) := by exact_mod_cast h.2.1
  linarith

private lemma cseq_not_isAddComplete {B : Set ℕ} (h : B ⊆ range cseq) (hB : B.Infinite) :
    ¬ IsAddComplete (range cseq \ B) :=
  not_isAddComplete_range_diff_of_sum_range_le (n₀ := 8) cseq_strictMono
    (fun m hm => psum_le_cseq_succ (by omega)) h hB

private lemma cseq_jump_ratio {m : ℕ} (hm : 11 ≤ m) (hrem : (st m).rem = 0) :
    (17 / 10 : ℝ) < (cseq (m + 1) : ℝ) / (cseq m : ℝ) := by
  have hprev : (st (m - 1)).rem = 1 := rem_zero_prev_one (by omega) hrem
  have hinv_prev := cseq_inv (m - 1) (by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hm_eq] at hinv_prev
  have hAm_ge : 90 ≤ cseq m := by
    have h11 : cseq 11 = 90 := by simp [cseq, st_11]
    have hle : cseq 11 ≤ cseq m := (cseq_le_iff (by omega) (by omega)).2 hm
    omega
  have hAm : cseq m = psum (m - 1) + (if Even (m - 1) then 1 else 0) := by
    have := cseq_succ_of_rem_ne_zero (m := m - 1) (by omega) (by omega)
    simpa [hm_eq] using this
  have hSm : psum m = psum (m - 1) + cseq (m - 1) := by
    conv_lhs => rw [← hm_eq]
    simp [psum, Finset.sum_range_succ]
  have hAm1 : cseq (m + 1) = psum m + cseq m / 4 := cseq_succ_of_rem_zero (by omega) hrem
  have hnat : 17 * cseq m < 10 * cseq (m + 1) := by
    split_ifs at hAm <;> omega
  have hpos : (0 : ℝ) < (cseq m : ℝ) := by
    exact_mod_cast (by omega : 0 < cseq m)
  have hreal : (17 : ℝ) * (cseq m : ℝ) < 10 * (cseq (m + 1) : ℝ) := by exact_mod_cast hnat
  rw [lt_div_iff₀ hpos]
  linarith

private lemma cseq_not_tendsto :
    ¬ Tendsto (fun n => (cseq (n + 1) : ℝ) / (cseq n : ℝ)) atTop (𝓝 ((1 + √5) / 2)) := by
  intro htend
  have hphi : (1 + √5) / 2 < (17 / 10 : ℝ) := by
    have hs5 : √(5 : ℝ) < 12 / 5 := by
      have hsq : √((12 / 5 : ℝ) ^ 2) = 12 / 5 := Real.sqrt_sq (by norm_num)
      linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < (12 / 5) ^ 2)]
    linarith
  have hev : ∀ᶠ n in atTop, (cseq (n + 1) : ℝ) / (cseq n : ℝ) < 17 / 10 :=
    htend.eventually (Iio_mem_nhds hphi)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let m := max N 11 + (st (max N 11)).rem
  have hm_rem : (st m).rem = 0 := rem_next_jump (max N 11)
  have hlt := hN m (by omega)
  have hgt := cseq_jump_ratio (m := m) (by omega) hm_rem
  linarith

/- Finite-stretch Graham recurrence and gap descent -/

private def cP (a m : ℕ) : Set ℕ :=
  {k | ∃ I : Finset ℕ, I ⊆ Finset.Ico a m ∧ k = ∑ i ∈ I, cseq i}

private def cS (a m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a m, cseq i

private def cTail (a : ℕ) : Set ℕ :=
  Set.range (fun m => cseq (a + m))

private lemma cP_mono {a m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : cP a m₁ ⊆ cP a m₂ := by
  rintro k ⟨I, hI, rfl⟩
  exact ⟨I, hI.trans (Finset.Ico_subset_Ico_right h), rfl⟩

private lemma cP_subset_subsetSums {a m : ℕ} (ha : 8 ≤ a) :
    cP a m ⊆ subsetSums (cTail a) := by
  rintro k ⟨I, hI, rfl⟩
  refine ⟨I.image cseq, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
    have hia : a ≤ i := (Finset.mem_Ico.1 (hI hi)).1
    exact ⟨i - a, by dsimp only; rw [Nat.add_sub_cancel' hia]⟩
  · rw [Finset.sum_image]
    intro x hx y hy hxy
    exact cseq_inj (by have := (Finset.mem_Ico.1 (hI hx)).1; omega)
      (by have := (Finset.mem_Ico.1 (hI hy)).1; omega) hxy

private lemma cP_mem_of_lt {a m₁ m₂ k : ℕ} (ha : 8 ≤ a) (ha1 : a ≤ m₁)
    (hk : k ∈ cP a m₂) (hkl : k < cseq m₁) : k ∈ cP a m₁ := by
  rcases hk with ⟨I, hI, rfl⟩
  refine ⟨I, fun i hi => ?_, rfl⟩
  have hia : a ≤ i := (Finset.mem_Ico.1 (hI hi)).1
  have hle : cseq i ≤ ∑ j ∈ I, cseq j :=
    Finset.single_le_sum (f := cseq) (fun _ _ => Nat.zero_le _) hi
  have him : i < m₁ := (cseq_lt_iff (by omega) (by omega)).1 (by omega)
  exact Finset.mem_Ico.2 ⟨hia, him⟩

private lemma cP_add_disjoint {a m₁ m₂ k₁ k₂ : ℕ} (ha1 : a ≤ m₁) (h12 : m₁ ≤ m₂)
    (hk₁ : k₁ ∈ cP a m₁) {J : Finset ℕ} (hJ : J ⊆ Finset.Ico m₁ m₂)
    (hk₂ : k₂ = ∑ i ∈ J, cseq i) : k₁ + k₂ ∈ cP a m₂ := by
  rcases hk₁ with ⟨I, hI, rfl⟩
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    have h1 := (Finset.mem_Ico.1 (hI hxI)).2
    have h2 := (Finset.mem_Ico.1 (hJ hxJ)).1
    omega
  have hsub : I ∪ J ⊆ Finset.Ico a m₂ := Finset.union_subset
    (hI.trans (Finset.Ico_subset_Ico_right h12))
    (hJ.trans (Finset.Ico_subset_Ico_left ha1))
  exact ⟨I ∪ J, hsub, by rw [Finset.sum_union hdisj, hk₂]⟩

private lemma cP_compl {a m k : ℕ} (hk : k ∈ cP a m) :
    cS a m - k ∈ cP a m := by
  rcases hk with ⟨I, hI, rfl⟩
  refine ⟨Finset.Ico a m \ I, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff hI (f := cseq)
  change ∑ i ∈ Finset.Ico a m, cseq i - ∑ i ∈ I, cseq i = ∑ i ∈ Finset.Ico a m \ I, cseq i
  omega

private lemma cS_succ {a m : ℕ} (ham : a ≤ m) :
    cS a (m + 1) = cS a m + cseq m := by
  simp only [cS, Nat.Ico_succ_right_eq_insert_Ico ham,
    Finset.sum_insert (by simp : m ∉ Finset.Ico a m)]
  omega

private lemma cS_ge_two_mul {a m : ℕ} (ha : 8 ≤ a) (ham : a ≤ m) :
    2 * (m - a) ≤ cS a m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  induction d with
  | zero => simp [cS]
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, cS_succ (by omega)]
    have h2 : 20 ≤ cseq (a + d) := (cseq_inv (a + d) (by omega)).1
    omega

private lemma cS_eq_sum_range (a r : ℕ) :
    cS a (a + r) = ∑ j ∈ Finset.range r, cseq (a + j) := by
  induction r with
  | zero => simp [cS]
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by omega, cS_succ (by omega),
      Finset.sum_range_succ, ih]

private structure Stretch (a b : ℕ) : Prop where
  ha : 8 ≤ a
  ha_even : Even a
  hb_odd : ¬ Even b
  hlen : a + 21 ≤ b
  hnojump : ∀ m, a ≤ m → m < b → (st m).rem ≠ 0

private lemma Stretch.psum_add_cS {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m < b) :
    psum a + cS a m + (if Even m then 1 else 0) = cseq (m + 1) := by
  have hsplit : psum a + cS a m = psum m := Finset.sum_range_add_sum_Ico cseq hm1
  have hsucc := cseq_succ_of_rem_ne_zero (m := m) (by have := hs.ha; omega) (hs.hnojump m hm1 hm2)
  omega

private lemma Stretch.add_two {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m + 1 < b) :
    cseq (m + 2) + (if Even m then 1 else 0) =
      cseq (m + 1) + cseq m + (if Even m then 0 else 1) := by
  have h1 := cseq_succ_of_rem_ne_zero (m := m) (by have := hs.ha; omega) (hs.hnojump m hm1 (by omega))
  have h2 := cseq_succ_of_rem_ne_zero (m := m + 1) (by have := hs.ha; omega) (hs.hnojump (m + 1) (by omega) hm2)
  rw [show m + 1 + 1 = m + 2 by omega] at h2
  have hS : psum (m + 1) = psum m + cseq m := by simp [psum, Finset.sum_range_succ]
  by_cases he : Even m
  · have ho : ¬ Even (m + 1) := by simp [Nat.even_add_one, he]
    simp only [if_pos he] at h1 ⊢
    simp only [if_neg ho] at h2
    omega
  · have he1 : Even (m + 1) := by simp [Nat.even_add_one, he]
    simp only [if_neg he] at h1 ⊢
    simp only [if_pos he1] at h2
    omega

private lemma Stretch.add_two_even {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m + 1 < b)
    (he : Even m) : cseq (m + 2) + 1 = cseq (m + 1) + cseq m := by
  have h := hs.add_two hm1 hm2
  simp only [if_pos he] at h
  omega

private lemma Stretch.add_two_odd {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m + 1 < b)
    (ho : ¬ Even m) : cseq (m + 2) = cseq (m + 1) + cseq m + 1 := by
  have h := hs.add_two hm1 hm2
  simp only [if_neg ho] at h
  omega

private lemma Stretch.psum_add_cS_even {a b m : ℕ} (hs : Stretch a b) (hm1 : a + 1 ≤ m)
    (hm2 : m < b) (he : Even m) : psum a + cS a m = cseq m + cseq (m - 1) := by
  have h1 := hs.psum_add_cS (by omega) hm2
  simp only [if_pos he] at h1
  have ho : ¬ Even (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [hm_eq, Nat.even_add_one] at he
    exact not_not.1 (by simpa using he)
  have h2 := hs.add_two_odd (m := m - 1) (by omega) (by omega) ho
  rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h2
  omega

private lemma Stretch.cS_succ_bounds {a b h : ℕ} (hs : Stretch a b) (hh1 : a ≤ h) (hh2 : h < b) :
    cseq (h + 1) + cseq h ≤ psum a + cS a (h + 1) + 1 ∧
      psum a + cS a (h + 1) ≤ cseq (h + 1) + cseq h := by
  have h1 := hs.psum_add_cS hh1 hh2
  have h2 := cS_succ hh1
  split_ifs at h1 <;> omega

private lemma Stretch.eq_fibSeq {a b : ℕ} (hs : Stretch a b) :
    ∀ j, a + j ≤ b → cseq (a + j) = fibSeq (cseq a) (cseq (a + 1)) j := by
  suffices hpair : ∀ j, a + j ≤ b →
      cseq (a + j) = fibSeq (cseq a) (cseq (a + 1)) j ∧
      (a + j + 1 ≤ b → cseq (a + j + 1) = fibSeq (cseq a) (cseq (a + 1)) (j + 1)) from
    fun j hj => (hpair j hj).1
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨rfl, fun _ => rfl⟩
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    refine ⟨ihj.2 (by omega), fun hj1 => ?_⟩
    have hrec := hs.add_two (m := a + j) (by omega) (by omega)
    have hpar : Even (a + j) ↔ Even j := by
      rw [Nat.even_add]
      simp [hs.ha_even]
    rw [show a + (j + 1) + 1 = a + j + 2 by omega, show j + 1 + 1 = j + 2 by omega,
      fibSeq_add_two, ← ihj.1, ← ihj.2 (by omega)]
    rw [show a + j + 1 = a + (j + 1) by omega] at hrec ⊢
    have hge : 20 ≤ cseq (a + j) := (cseq_inv (a + j) (by have := hs.ha; omega)).1
    by_cases he : Even j
    · have hea : Even (a + j) := hpar.2 he
      simp only [if_pos he, if_pos hea] at hrec ⊢
      omega
    · have hoa : ¬ Even (a + j) := fun h => he (hpar.1 h)
      simp only [if_neg he, if_neg hoa] at hrec ⊢
      omega

/- Finite-range gap predicate and Lemma 1 -/

private def HasGapUpTo (a b w x : ℕ) : Prop :=
  ∀ n, x ≤ n → n < cseq b → ∃ p ∈ cP a b, n ≤ p ∧ p ≤ n + w

private lemma Stretch.lemma1_aux {a b : ℕ} (hs : Stretch a b) (k : ℕ) (hk : a + 3 + k ≤ b) :
    cseq (a + 3 + k) ≤ cS a (a + 3 + k) ∧
      ∀ n ≤ cS a (a + 3 + k), ∃ p ∈ cP a (a + 3 + k),
        n ≤ p ∧ p ≤ n + cS a (a + 3) := by
  induction k with
  | zero =>
    simp only [add_zero]
    have hS : cS a (a + 3) = cseq a + cseq (a + 1) + cseq (a + 2) := by
      rw [show a + 3 = (a + 2) + 1 by omega, cS_succ (by omega),
          show a + 2 = (a + 1) + 1 by omega, cS_succ (by omega),
          cS_succ (by omega)]
      simp [cS]
    have hf3 : cseq (a + 3) ≤ cseq (a + 2) + cseq (a + 1) + 1 := by
      have h := hs.add_two (m := a + 1) (by omega) (by have := hs.hlen; omega)
      rw [show a + 1 + 2 = a + 3 by omega, show a + 1 + 1 = a + 2 by omega] at h
      split_ifs at h <;> omega
    have hfa : 20 ≤ cseq a := (cseq_inv a hs.ha).1
    refine ⟨by omega, fun n hn => ?_⟩
    exact ⟨cS a (a + 3), ⟨Finset.Ico a (a + 3), Finset.Subset.rfl, rfl⟩, hn, by omega⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hfle, hcov⟩
    set m := a + 3 + k
    have hSm1 : cS a (m + 1) = cS a m + cseq m := cS_succ (by omega)
    have hfm1 : cseq (m + 1) ≤ 2 * cseq m := (cseq_inv m (by have := hs.ha; omega)).2.2.1
    rw [show a + 3 + (k + 1) = m + 1 by omega]
    refine ⟨by omega, fun n hn => ?_⟩
    by_cases hle : n ≤ cS a m
    · rcases hcov n hle with ⟨p, hp, hnp, hpu⟩
      exact ⟨p, cP_mono (Nat.le_succ m) hp, hnp, hpu⟩
    · have hfn : cseq m ≤ n := by omega
      have hsub : n - cseq m ≤ cS a m := by omega
      rcases hcov (n - cseq m) hsub with ⟨p, hp, hnp, hpu⟩
      have hp' : p + cseq m ∈ cP a (m + 1) :=
        cP_add_disjoint (by omega) (Nat.le_succ m) hp (J := {m}) (by simp) (by simp)
      exact ⟨p + cseq m, hp', by omega, by omega⟩

private lemma Stretch.lemma1 {a b : ℕ} (hs : Stretch a b) :
    HasGapUpTo a b (cS a (a + 3)) 0 := by
  have hk : a + 3 + (b - (a + 3)) = b := by have := hs.hlen; omega
  have haux := hs.lemma1_aux (b - (a + 3)) (by omega)
  rw [hk] at haux
  intro n _ hnb
  exact haux.2 n (by omega)

/- Part (a) of Lemma 2 on a stretch: representing `cseq m ± y` -/

private def cTele (a₀ k : ℕ) : Finset ℕ :=
  insert a₀ ((Finset.range k).image (fun j => a₀ + 2 * j + 1))

private lemma cTele_zero (a₀ : ℕ) : cTele a₀ 0 = {a₀} := by simp [cTele]

private lemma cTele_succ (a₀ k : ℕ) :
    cTele a₀ (k + 1) = insert (a₀ + 2 * k + 1) (cTele a₀ k) := by
  simp [cTele, Finset.range_add_one, Finset.insert_comm]

private lemma cTele_subset (a₀ k : ℕ) :
    cTele a₀ k ⊆ Finset.Ico a₀ (a₀ + 2 * k + 1) := by
  intro x hx
  simp only [cTele, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · simp only [Finset.mem_Ico]; omega
  · simp only [Finset.mem_Ico]; omega

private lemma cTele_not_mem (a₀ k : ℕ) : a₀ + 2 * k + 1 ∉ cTele a₀ k := by
  intro h
  have := Finset.mem_Ico.1 (cTele_subset a₀ k h)
  omega

private lemma Stretch.tele_sum_even {a b a₀ : ℕ} (hs : Stretch a b) (ha₀ : a ≤ a₀)
    (he : Even a₀) (k : ℕ) (hk : a₀ + 2 * k ≤ b) :
    ∑ i ∈ cTele a₀ k, cseq i = cseq (a₀ + 2 * k) + k := by
  induction k with
  | zero => simp [cTele_zero]
  | succ k ih =>
    rw [cTele_succ, Finset.sum_insert (cTele_not_mem a₀ k), ih (by omega)]
    have hek : Even (a₀ + 2 * k) := by
      rcases he with ⟨t, rfl⟩
      exact ⟨t + k, by omega⟩
    have hstep := hs.add_two_even (m := a₀ + 2 * k) (by omega) (by omega) hek
    rw [show a₀ + 2 * k + 2 = a₀ + 2 * (k + 1) by omega] at hstep
    omega

private lemma Stretch.tele_sum_odd {a b a₀ : ℕ} (hs : Stretch a b) (ha₀ : a ≤ a₀)
    (ho : ¬ Even a₀) (k : ℕ) (hk : a₀ + 2 * k ≤ b) :
    (∑ i ∈ cTele a₀ k, cseq i) + k = cseq (a₀ + 2 * k) := by
  induction k with
  | zero => simp [cTele_zero]
  | succ k ih =>
    rw [cTele_succ, Finset.sum_insert (cTele_not_mem a₀ k)]
    have hih := ih (by omega)
    have hok : ¬ Even (a₀ + 2 * k) := by
      intro h
      apply ho
      rcases h with ⟨t, ht⟩
      exact ⟨t - k, by omega⟩
    have hstep := hs.add_two_odd (m := a₀ + 2 * k) (by omega) (by omega) hok
    rw [show a₀ + 2 * k + 2 = a₀ + 2 * (k + 1) by omega] at hstep
    omega

private lemma Stretch.even_add_mem {a b m y : ℕ} (hs : Stretch a b) (he : Even m)
    (hm1 : a + 2 * y ≤ m) (hm2 : m ≤ b) : cseq m + y ∈ cP a (m + 1) := by
  set a₀ := m - 2 * y
  have hae : Even a₀ := by
    rcases he with ⟨t, ht⟩
    exact ⟨t - y, by omega⟩
  have hsum := hs.tele_sum_even (a₀ := a₀) (by omega) hae y (by omega)
  rw [show a₀ + 2 * y = m by omega] at hsum
  refine ⟨cTele a₀ y, ?_, hsum.symm⟩
  exact (cTele_subset a₀ y).trans (Finset.Ico_subset_Ico (by omega) (by omega))

private lemma Stretch.odd_sub_mem {a b m y : ℕ} (hs : Stretch a b) (ho : ¬ Even m)
    (hm1 : a + 2 * y ≤ m) (hm2 : m ≤ b) : cseq m - y ∈ cP a (m + 1) := by
  set a₀ := m - 2 * y
  have hao : ¬ Even a₀ := by
    intro h
    apply ho
    rcases h with ⟨t, ht⟩
    exact ⟨t + y, by omega⟩
  have hsum := hs.tele_sum_odd (a₀ := a₀) (by omega) hao y (by omega)
  rw [show a₀ + 2 * y = m by omega] at hsum
  refine ⟨cTele a₀ y, ?_, by omega⟩
  exact (cTele_subset a₀ y).trans (Finset.Ico_subset_Ico (by omega) (by omega))

private lemma Stretch.odd_add_mem {a b r m y : ℕ} (hs : Stretch a b) (ho : ¬ Even m)
    (hy : y ≤ r) (hm1 : a + r + 2 * cS a (a + r) ≤ m) (hm2 : m ≤ b) :
    cseq m + y ∈ cP a (m + 1) := by
  set s := a + r
  set As := cS a s
  have hAr : r ≤ As := by
    have := cS_ge_two_mul hs.ha (m := s) (by omega)
    omega
  set k := As - y
  set a₀ := m - 2 * k
  have hao : ¬ Even a₀ := by
    intro h
    apply ho
    rcases h with ⟨t, ht⟩
    exact ⟨t + k, by omega⟩
  have hsum := hs.tele_sum_odd (a₀ := a₀) (by omega) hao k (by omega)
  rw [show a₀ + 2 * k = m by omega] at hsum
  have hA_mem : As ∈ cP a s := ⟨Finset.Ico a s, Finset.Subset.rfl, rfl⟩
  have hadd := cP_add_disjoint (a := a) (m₁ := s) (m₂ := m + 1) (by omega) (by omega)
    hA_mem (J := cTele a₀ k)
    ((cTele_subset a₀ k).trans (Finset.Ico_subset_Ico (by omega) (by omega))) rfl
  have heq : As + ∑ i ∈ cTele a₀ k, cseq i = cseq m + y := by omega
  rwa [heq] at hadd

private lemma Stretch.odd_near_mem {a b : ℕ} (hs : Stretch a b) (r : ℕ)
    {m : ℕ} (hm1 : a + r + 2 * cS a (a + r) + 2 * r ≤ m) (hm2 : m ≤ b) (ho : ¬ Even m)
    {z : ℕ} (hzl : cseq m ≤ z + r) (hzr : z ≤ cseq m + r) : z ∈ cP a (m + 1) := by
  by_cases hle : z ≤ cseq m
  · have := hs.odd_sub_mem (m := m) (y := cseq m - z) ho (by omega) hm2
    rwa [show cseq m - (cseq m - z) = z by omega] at this
  · have := hs.odd_add_mem (r := r) (m := m) (y := z - cseq m) ho (by omega) (by omega) hm2
    rwa [show cseq m + (z - cseq m) = z by omega] at this

private lemma Stretch.near_mem {a b : ℕ} (hs : Stretch a b) (r : ℕ)
    {m : ℕ}
    (hm1 : a + max ((r + psum a) + 2 * cS a (a + (r + psum a)) + 2 * (r + psum a) + 1)
      (max (2 * r) (psum a + 1)) ≤ m)
    (hm2 : m ≤ b) {z : ℕ} (hzl : cseq m ≤ z + r) (hzr : z ≤ cseq m + r) :
    z ∈ cP a (m + 1) := by
  set c := psum a
  set r' := r + c
  by_cases he : Even m
  · by_cases hle : cseq m ≤ z
    · have := hs.even_add_mem (m := m) (y := z - cseq m) he (by omega) hm2
      rwa [show cseq m + (z - cseq m) = z by omega] at this
    · have hmb : m < b := by
        rcases eq_or_lt_of_le hm2 with rfl | hlt
        · exact absurd he hs.hb_odd
        · exact hlt
      have hrel := hs.psum_add_cS_even (m := m) (by omega) hmb he
      have hfm1 : c ≤ cseq (m - 1) := by
        have := cseq_linear_lb (a := a) (j := m - 1 - a) hs.ha
        rw [show a + (m - 1 - a) = m - 1 by omega] at this
        omega
      have hzS : z ≤ cS a m := by omega
      have hho : ¬ Even (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq, Nat.even_add_one] at he
        exact not_not.1 (by simpa using he)
      set u := cS a m - z
      have hu_mem : u ∈ cP a ((m - 1) + 1) :=
        hs.odd_near_mem r' (m := m - 1) (by omega) (by omega) hho (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at hu_mem
      have hcomp := cP_compl hu_mem
      rw [show cS a m - u = z by omega] at hcomp
      exact cP_mono (Nat.le_succ m) hcomp
  · exact hs.odd_near_mem r' (m := m) (by omega) hm2 he (by omega) (by omega)

/- Part (b) of Lemma 2 on a stretch: reducing gap `w + 1` to `w` -/

private lemma Stretch.gap_shrink_step {a b w x h z : ℕ} (hs : Stretch a b)
    (hh1 : a + 3 ≤ h) (hh2 : h < b)
    (hgap : HasGapUpTo a b (w + 1) x)
    (hz1 : cseq h + x + 2 ≤ z) (hz2 : z + w + 2 < cseq h + cseq (h - 2)) :
    ∃ q ∈ cP a (h + 1), z ≤ q ∧ q ≤ z + w := by
  have hpair : ∃ d : ℕ, cseq h ≤ d + 1 ∧ d ≤ cseq h ∧
      (∃ J₀ ⊆ Finset.Ico (h - 2) (h + 1), d = ∑ i ∈ J₀, cseq i) ∧
      (∃ J₁ ⊆ Finset.Ico (h - 2) (h + 1), d + 1 = ∑ i ∈ J₁, cseq i) := by
    have hJ_single : ({h} : Finset ℕ) ⊆ Finset.Ico (h - 2) (h + 1) := by
      intro i hi; simp only [Finset.mem_singleton] at hi; subst hi
      simp only [Finset.mem_Ico]; omega
    have hJ_pair : ({h - 2, h - 1} : Finset ℕ) ⊆ Finset.Ico (h - 2) (h + 1) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Ico]; omega
    have hsum_pair : ∑ i ∈ ({h - 2, h - 1} : Finset ℕ), cseq i = cseq (h - 2) + cseq (h - 1) := by
      rw [Finset.sum_pair (by omega)]
    by_cases he : Even (h - 2)
    · have hrec := hs.add_two_even (m := h - 2) (by omega) (by omega) he
      rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hrec
      refine ⟨cseq h, by omega, le_rfl, ⟨{h}, hJ_single, by simp⟩,
        ⟨{h - 2, h - 1}, hJ_pair, by rw [hsum_pair]; omega⟩⟩
    · have hrec := hs.add_two_odd (m := h - 2) (by omega) (by omega) he
      rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hrec
      refine ⟨cseq (h - 2) + cseq (h - 1), by omega, by omega,
        ⟨{h - 2, h - 1}, hJ_pair, hsum_pair.symm⟩,
        ⟨{h}, hJ_single, by simp; omega⟩⟩
  rcases hpair with ⟨d, hd1, hd2, ⟨J₀, hJ₀, hdJ₀⟩, ⟨J₁, hJ₁, hdJ₁⟩⟩
  set m := z - (d + 1)
  have hlt_b : cseq (h - 2) < cseq b :=
    (cseq_lt_iff (by have := hs.ha; omega) (by have := hs.ha; omega)).2 (by omega)
  rcases hgap m (by omega) (by omega) with ⟨p, hp, hmp, hpu⟩
  have hplt : p < cseq (h - 2) := by omega
  have hpP : p ∈ cP a (h - 2) := cP_mem_of_lt hs.ha (by omega) hp hplt
  by_cases hpm : p = m
  · refine ⟨p + (d + 1), cP_add_disjoint (by omega) (by omega) hpP hJ₁ hdJ₁,
      by omega, by omega⟩
  · refine ⟨p + d, cP_add_disjoint (by omega) (by omega) hpP hJ₀ hdJ₀,
      by omega, by omega⟩

private lemma Stretch.lemma2 {a b w x : ℕ} (hs : Stretch a b)
    (hgap : HasGapUpTo a b (w + 1) x) :
    let c := psum a
    let r := x + c + w + 10
    let r' := r + c
    let tOdd := r' + 2 * cS a (a + r') + 2 * r'
    let t1 := max (tOdd + 1) (max (2 * r) (c + 1))
    let hOff := max (max t1 6) (w + 14)
    HasGapUpTo a b w (cseq (a + hOff)) := by
  dsimp only
  set c := psum a
  set r := x + c + w + 10
  set r' := r + c
  set tOdd := r' + 2 * cS a (a + r') + 2 * r'
  set t1 := max (tOdd + 1) (max (2 * r) (c + 1))
  set hOff := max (max t1 6) (w + 14)
  set H := a + hOff
  intro n hn hnb
  have hHb : H < b :=
    (cseq_lt_iff (by have := hs.ha; omega) (by have := hs.ha; have := hs.hlen; omega)).1 (by omega)
  have hex : ∃ k : ℕ, n < cseq (H + k) := ⟨b - H, by rwa [show H + (b - H) = b by omega]⟩
  classical
  let k := Nat.find hex
  have hk_spec : n < cseq (H + k) := Nat.find_spec hex
  have hk_le : k ≤ b - H := Nat.find_min' hex (by rwa [show H + (b - H) = b by omega])
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, add_zero] at hk_spec
    omega
  set h := H + (k - 1)
  have hH_le : H ≤ h := by omega
  have hhb : h < b := by omega
  have hfh_le : cseq h ≤ n := by
    change cseq (H + (k - 1)) ≤ n
    exact not_lt.1 (Nat.find_min hex (m := k - 1) (by omega))
  have hlt_fh1 : n < cseq (h + 1) := by
    rwa [show h + 1 = H + k by omega]
  have hcS_eq : cS a (a + (r + psum a)) = cS a (a + r') := rfl
  by_cases hc1 : n ≤ cseq h + r
  · have hmem : n ∈ cP a (h + 1) :=
      hs.near_mem r (m := h) (by omega) (by omega) (by omega) hc1
    exact ⟨n, cP_mono (by omega) hmem, le_rfl, by omega⟩
  · by_cases hc2 : cseq (h + 1) ≤ n + r
    · have hmem : n ∈ cP a (h + 2) :=
        hs.near_mem r (m := h + 1) (by omega) (by omega) hc2 (by omega)
      exact ⟨n, cP_mem_of_lt hs.ha (by have := hs.hlen; omega) hmem hnb, le_rfl, by omega⟩
    · by_cases hc3 : n + w + 2 < cseq h + cseq (h - 2)
      · rcases hs.gap_shrink_step (by omega) hhb hgap (by omega) hc3 with ⟨q, hq, hnq, hqu⟩
        exact ⟨q, cP_mono (by omega) hq, hnq, hqu⟩
      · have hSb := hs.cS_succ_bounds (h := h) (by omega) hhb
        have hrec1 := hs.add_two (m := h - 1) (by omega) (by omega)
        rw [show h - 1 + 2 = h + 1 by omega, show h - 1 + 1 = h by omega] at hrec1
        have hrec2 := hs.add_two (m := h - 3) (by omega) (by omega)
        rw [show h - 3 + 2 = h - 1 by omega, show h - 3 + 1 = h - 2 by omega] at hrec2
        have hrec3 := hs.add_two (m := h - 4) (by omega) (by omega)
        rw [show h - 4 + 2 = h - 2 by omega, show h - 4 + 1 = h - 3 by omega] at hrec3
        have hfh4 : w + 8 ≤ cseq (h - 4) := by
          have := cseq_linear_lb (a := a) (j := h - 4 - a) hs.ha
          rw [show a + (h - 4 - a) = h - 4 by omega] at this
          omega
        have hdiff : cseq (h + 1) + w + 5 ≤ cseq h + 2 * cseq (h - 2) := by
          split_ifs at hrec1 hrec2 hrec3 <;> omega
        set Sh := cS a (h + 1)
        set z := Sh - (n + w)
        have hz1 : cseq h + x + 2 ≤ z := by omega
        have hz2 : z + w + 2 < cseq h + cseq (h - 2) := by omega
        rcases hs.gap_shrink_step (by omega) hhb hgap hz1 hz2 with ⟨q, hq, hzq, hqu⟩
        have hqS : q ≤ Sh := by omega
        have hp_mem : Sh - q ∈ cP a (h + 1) := cP_compl hq
        exact ⟨Sh - q, cP_mono (by omega) hp_mem, by omega, by omega⟩

private lemma Stretch.descent_correct {a b : ℕ} (hs : Stretch a b)
    (w x : ℕ)
    (hbound : (descentRec (cseq a) (cseq (a + 1)) w x).1 < b - a)
    (hgap : HasGapUpTo a b w x) :
    HasGapUpTo a b 0 (descentRec (cseq a) (cseq (a + 1)) w x).2 := by
  induction w generalizing x with
  | zero => exact hgap
  | succ w ih =>
    have hc_eq : psum a = cseq (a + 1) - 1 := by
      have h1 := cseq_succ_of_rem_ne_zero (m := a) (by have := hs.ha; omega)
        (hs.hnojump a le_rfl (by have := hs.hlen; omega))
      rw [if_pos hs.ha_even] at h1
      omega
    set u := cseq a
    set v₀ := cseq (a + 1)
    set hOff := stepOffset u v₀ w x
    set x' := fibSeq u v₀ hOff
    set res := descentRec u v₀ w x'
    have hrec_eq : descentRec u v₀ (w + 1) x = (max hOff res.1, res.2) := rfl
    rw [hrec_eq] at hbound ⊢
    dsimp only at hbound ⊢
    have hhOff_lt : hOff < b - a := by omega
    have hres_lt : res.1 < b - a := by omega
    have hr'_lt : (x + (v₀ - 1) + w + 10) + (v₀ - 1) < b - a := by
      have : (x + (v₀ - 1) + w + 10) + (v₀ - 1) < hOff := by
        unfold hOff stepOffset
        dsimp only
        omega
      omega
    have hsInit_eq :
        ∑ j ∈ Finset.range ((x + (v₀ - 1) + w + 10) + (v₀ - 1)), fibSeq u v₀ j =
          cS a (a + ((x + (v₀ - 1) + w + 10) + (v₀ - 1))) := by
      rw [cS_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < (x + (v₀ - 1) + w + 10) + (v₀ - 1) := Finset.mem_range.1 hj
      exact (hs.eq_fibSeq j (by omega)).symm
    have hstep_eq :
        hOff =
          max (max (max (((x + psum a + w + 10) + psum a) +
            2 * cS a (a + ((x + psum a + w + 10) + psum a)) +
            2 * ((x + psum a + w + 10) + psum a) + 1)
            (max (2 * (x + psum a + w + 10)) (psum a + 1))) 6) (w + 14) := by
      unfold hOff stepOffset
      dsimp only
      rw [hsInit_eq, ← hc_eq]
    have hx'_eq : x' = cseq (a + hOff) := (hs.eq_fibSeq hOff (by omega)).symm
    have hgap' : HasGapUpTo a b w x' := by
      rw [hx'_eq, hstep_eq]
      exact hs.lemma2 hgap
    exact ih x' hres_lt hgap'

/- Extending gap `0` from `[a, b]` to all `m ≥ b` past all future jumps -/

private lemma cseq_tail_complete (N : ℕ) : IsAddComplete (cTail N) := by
  let n₀ := max N 11 + (st (max N 11)).rem
  have hn₀_rem : (st n₀).rem = 0 := rem_next_jump (max N 11)
  have hn₀_ge : 11 ≤ n₀ := by omega
  have hn₀_N : N ≤ n₀ := by omega
  let a := n₀ + 1
  let u := cseq a
  let v₀ := cseq (a + 1)
  let L := stretchLen u v₀
  let b := a + L
  have ha_rem : (st a).rem = L := rem_succ_of_rem_zero hn₀_rem
  have hs : Stretch a b := {
    ha := by omega
    ha_even := by
      have ho : ¬ Even n₀ := rem_zero_odd hn₀_rem
      simp [a, Nat.even_add_one, ho]
    hb_odd := by
      have ho : ¬ Even n₀ := rem_zero_odd hn₀_rem
      have hae : Even a := by simp [a, Nat.even_add_one, ho]
      have hLo : ¬ Even L := stretchLen_odd u v₀
      simp [b, Nat.even_add, hae, hLo]
    hlen := by have := stretchLen_ge u v₀; omega
    hnojump := fun m hm1 hm2 => by
      have hrm := rem_add a (m - a) (by omega)
      rw [show a + (m - a) = m by omega, ha_rem] at hrm
      omega
  }
  let vInit := fibSeq u v₀ 0 + fibSeq u v₀ 1 + fibSeq u v₀ 2
  let res := descentRec u v₀ vInit 0
  let X := res.2
  have hvInit_eq : cS a (a + 3) = vInit := by
    rw [show a + 3 = (a + 2) + 1 by omega, cS_succ (by omega),
        show a + 2 = (a + 1) + 1 by omega, cS_succ (by omega),
        cS_succ (by omega)]
    simp only [cS, Finset.Ico_self, Finset.sum_empty, zero_add, vInit]
    have h0 := hs.eq_fibSeq 0 (by have := hs.hlen; omega)
    have h1 := hs.eq_fibSeq 1 (by have := hs.hlen; omega)
    have h2 := hs.eq_fibSeq 2 (by have := hs.hlen; omega)
    simp only [add_zero] at h0
    rw [show a + 1 + 1 = a + 2 by omega]
    dsimp only [u, v₀]
    omega
  have hbound : res.1 < b - a := by
    have hL : L = 2 * max res.1 (2 * res.2 + (v₀ - 1) + 10) + 1 := rfl
    omega
  have hgap0 : HasGapUpTo a b 0 X := by
    have h1 : HasGapUpTo a b vInit 0 := by
      rw [← hvInit_eq]
      exact hs.lemma1
    exact hs.descent_correct vInit 0 hbound h1
  -- Upgrade from `[X, cseq b)` to `[X, cS a b - X]` by complementation in `cP a b`
  have hbase : ∀ n, X ≤ n → n ≤ cS a b - X → n ∈ cP a b := by
    intro n hXn hnS
    by_cases hlt : n < cseq b
    · rcases hgap0 n hXn hlt with ⟨p, hp, hnp, hpn⟩
      have hpeq : p = n := by omega
      rwa [← hpeq]
    · have hSb := hs.cS_succ_bounds (h := b - 1) (by have := hs.hlen; omega) (by omega)
      rw [show b - 1 + 1 = b by omega] at hSb
      have hbm1_lt : cseq (b - 1) < cseq b :=
        (cseq_lt_iff (by have := hs.ha; have := hs.hlen; omega) (by have := hs.ha; omega)).2 (by omega)
      set n' := cS a b - n
      have hn'_lt : n' < cseq b := by omega
      rcases hgap0 n' (by omega) hn'_lt with ⟨p, hp, hnp, hpn⟩
      have hpeq : p = n' := by omega
      rw [hpeq] at hp
      have hcomp := cP_compl hp
      rwa [show cS a b - n' = n by omega] at hcomp
  -- Check `2 * X + psum a ≤ cseq (b - 1)`
  have hhc : psum a = v₀ - 1 := by
    have h1 := cseq_succ_of_rem_ne_zero (m := a) (by omega) (hs.hnojump a le_rfl (by have := hs.hlen; omega))
    rw [if_pos hs.ha_even] at h1
    omega
  have hXb : 2 * X + psum a ≤ cseq (b - 1) := by
    have hL : L = 2 * max res.1 (2 * X + (v₀ - 1) + 10) + 1 := rfl
    have hlin := cseq_linear_lb (a := a) (j := L - 1) hs.ha
    rw [show a + (L - 1) = b - 1 by omega] at hlin
    omega
  -- Extend `[X, cS a (b + k) - X]` inductively for all `k`
  have hext : ∀ k n, X ≤ n → n ≤ cS a (b + k) - X → n ∈ cP a (b + k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      intro n hXn hnS
      rw [show b + (k + 1) = (b + k) + 1 by omega] at hnS ⊢
      have hS_succ : cS a (b + k + 1) = cS a (b + k) + cseq (b + k) := cS_succ (by omega)
      by_cases hle : n ≤ cS a (b + k) - X
      · exact cP_mono (Nat.le_succ _) (ih n hXn hle)
      · have hsplit : psum a + cS a (b + k) = psum (b + k) :=
          Finset.sum_range_add_sum_Ico cseq (by omega)
        have hov : cseq (b + k) + cseq (b - 1) ≤ psum (b + k) + 1 := by
          by_cases hk0 : k = 0
          · subst hk0
            simp only [add_zero]
            have hrem_bm1 : (st (b - 1)).rem ≠ 0 :=
              hs.hnojump (b - 1) (by have := hs.hlen; omega) (by omega)
            have hAb : cseq b = psum (b - 1) + (if Even (b - 1) then 1 else 0) := by
              have := cseq_succ_of_rem_ne_zero (m := b - 1) (by omega) hrem_bm1
              rwa [show b - 1 + 1 = b by omega] at this
            have hSb : psum b = psum (b - 1) + cseq (b - 1) := by
              conv_lhs => rw [show b = (b - 1) + 1 by omega]
              simp [psum, Finset.sum_range_succ]
            split_ifs at hAb <;> omega
          · have hm_gt : b + 1 ≤ b + k := by omega
            have hinv_prev := cseq_inv (b + k - 2) (by have := hs.ha; have := hs.hlen; omega)
            have hle_b2 : cseq (b - 1) ≤ cseq (b + k - 2) :=
              (cseq_le_iff (by have := hs.ha; have := hs.hlen; omega)
                (by have := hs.ha; have := hs.hlen; omega)).2 (by omega)
            have hle_b1 : cseq (b - 1) ≤ cseq (b + k - 1) :=
              (cseq_le_iff (by have := hs.ha; have := hs.hlen; omega)
                (by have := hs.ha; have := hs.hlen; omega)).2 (by omega)
            have hSbk : psum (b + k) = psum (b + k - 1) + cseq (b + k - 1) := by
              conv_lhs => rw [show b + k = (b + k - 1) + 1 by omega]
              simp [psum, Finset.sum_range_succ]
            by_cases hr : (st (b + k - 1)).rem = 0
            · have hAbk : cseq (b + k) = psum (b + k - 1) + cseq (b + k - 1) / 4 := by
                have := cseq_succ_of_rem_zero (m := b + k - 1) (by omega) hr
                rwa [show b + k - 1 + 1 = b + k by omega] at this
              rw [show b + k - 2 + 1 = b + k - 1 by omega] at hinv_prev
              omega
            · have hAbk : cseq (b + k) = psum (b + k - 1) + (if Even (b + k - 1) then 1 else 0) := by
                have := cseq_succ_of_rem_ne_zero (m := b + k - 1) (by omega) hr
                rwa [show b + k - 1 + 1 = b + k by omega] at this
              split_ifs at hAbk <;> omega
        have hsub_ge : X ≤ n - cseq (b + k) := by omega
        have hsub_le : n - cseq (b + k) ≤ cS a (b + k) - X := by omega
        have hmem := ih (n - cseq (b + k)) hsub_ge hsub_le
        have hadd := cP_add_disjoint (a := a) (m₁ := b + k) (m₂ := b + k + 1) (k₂ := cseq (b + k))
          (by omega) (Nat.le_succ _) hmem (J := {b + k}) (by simp) (by simp)
        rwa [show n - cseq (b + k) + cseq (b + k) = n by omega] at hadd
  -- Conclude `IsAddComplete (cTail a)` and pass to `cTail N`
  have hcomp_a : IsAddComplete (cTail a) := by
    rw [IsAddComplete, Filter.eventually_atTop]
    refine ⟨X, fun n hn => ?_⟩
    have hS : n + X ≤ cS a (b + (n + X)) := by
      have := cS_ge_two_mul hs.ha (m := b + (n + X)) (by omega)
      omega
    exact cP_subset_subsetSums hs.ha (hext (n + X) n hn (by omega))
  have hsub : cTail a ⊆ cTail N := by
    rintro _ ⟨m, rfl⟩
    refine ⟨a - N + m, ?_⟩
    dsimp only
    congr 1
    omega
  exact hcomp_a.mono hsub

private lemma cseq_isAddStronglyCompleteNatSeq : IsAddStronglyCompleteNatSeq cseq :=
  fun N => cseq_tail_complete N

theorem erdos_346 : ¬ ∀ {A : ℕ → ℕ}, IsLacunary A → IsAddStronglyCompleteNatSeq A →
    (∀ B : Set ℕ, B ⊆ range A → B.Infinite → ¬ IsAddComplete (range A \ B)) →
    Tendsto (fun n => A (n + 1) / (A n : ℝ)) atTop (𝓝 ((1 + √5) / 2)) := by
  intro h
  exact cseq_not_tendsto (h cseq_isLacunary cseq_isAddStronglyCompleteNatSeq
    (fun _ hB hB' => cseq_not_isAddComplete hB hB'))

end OpenProofs.Erdos346
