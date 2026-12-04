import FormalConjectures.ErdosProblems.«346»

/-!
# `Erdos346.erdos_346.variants.example`

Upstream: `Erdos346.erdos_346.variants.example` (category research solved), `FormalConjectures/ErdosProblems/346.lean` line 194.
Proof idea: We build a strictly increasing sequence `A : ℕ → ℕ` via a `Nat.rec` state machine that
alternates through cycles `k = 1, 2, ...` consisting of (1) a Graham-Fibonacci stretch `[a_k, b_k]`
following `A (m + 1) = ∑ i < m, A i + [m even]` whose length is chosen explicitly from
`(A a_k, A (a_k + 1))` so that Graham's finite-horizon gap descent reaches gap `0` before `b_k`,
(2) a consecutive block `B_k` of `2k + 4` integers `M_k, M_k + 1, ..., M_k + 2k + 3` starting at
`M_k = ∑ i < b_k, A i`, and (3) a large jump `A (c_k + 1) = T_k - M_k + 2` (where
`T_k = ∑ i ≤ c_k, A i`), followed by `A (c_k + 2) = T_k + 1`, which restores the Graham recurrence
at the even index `a_{k+1} = c_k + 1`. At block starts `A (b_k + 2) / A (b_k + 1) = 1 + 1 / M_k → 1`
gives `liminf = 1`, while at block ends `A (c_k + 1) / A c_k ≥ k + 2 → ∞` gives `limsup = ⊤`.
Removing any infinite subset `B` leaves arbitrarily large unrepresentable integers: `A (m + 1) - 1`
when a removed index `m` lies in a Graham stretch or at a jump, and `A (c_k + 1) - 1` when `m` lies
in a consecutive block `B_k`. Finally, the universal bound `2 * A m + A (m - 1) ≤ 2 * ∑ i < m, A i + 2`
for `m ≥ 3` ensures that the filled interval `[X, S - X]` from Graham's finite-horizon gap descent
propagates past every later block and jump, establishing strong completeness.
-/

open Filter Topology Set
open Erdos346

namespace OpenProofs.Erdos346

/- Pure Graham-Fibonacci continuation and explicit stretch length -/

private def fibPair (u v₀ : ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (u, v₀) (fun j p => (p.2, if Even j then p.2 + p.1 - 1 else p.2 + p.1 + 1)) n

private def fibSeq (u v₀ j : ℕ) : ℕ :=
  (fibPair u v₀ j).1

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

/- State machine defining the sequence `eseq` -/

private inductive Mode
  | graham
  | block

private structure SeqState where
  curr : ℕ
  next : ℕ
  psum : ℕ
  mode : Mode
  cyc  : ℕ
  rem  : ℕ
  base : ℕ

private def stepState (m : ℕ) (s : SeqState) : SeqState :=
  let curr' := s.next
  let psum' := s.psum + s.curr
  match s.mode, s.rem with
  | .graham, 0 =>
    ⟨curr', curr' + 1, psum', .block, s.cyc, 2 * s.cyc + 3, s.base⟩
  | .graham, 1 =>
    ⟨curr', psum', psum', .graham, s.cyc, 0, psum'⟩
  | .graham, r + 2 =>
    let next' := if m = 0 then 3 else psum' + (if Even (m + 1) then 1 else 0)
    ⟨curr', next', psum', .graham, s.cyc, r + 1, 0⟩
  | .block, 0 =>
    let next' := psum' + 1
    ⟨curr', next', psum', .graham, s.cyc + 1, stretchLen curr' next', 0⟩
  | .block, 1 =>
    ⟨curr', psum' + curr' - s.base + 2, psum', .block, s.cyc, 0, s.base⟩
  | .block, r + 2 =>
    ⟨curr', curr' + 1, psum', .block, s.cyc, r + 1, s.base⟩

private def st (n : ℕ) : SeqState :=
  Nat.rec (⟨1, 2, 0, .graham, 1, 11, 0⟩ : SeqState) (fun m s => stepState m s) n

private lemma st_zero : st 0 = ⟨1, 2, 0, .graham, 1, 11, 0⟩ := rfl

private lemma st_succ (m : ℕ) : st (m + 1) = stepState m (st m) := rfl

private lemma st_one : st 1 = ⟨2, 3, 1, .graham, 1, 10, 0⟩ := by
  change stepState 0 (st 0) = _
  rw [st_zero]
  simp only [stepState]
  norm_num

private def eseq (m : ℕ) : ℕ := (st m).curr

private def psum (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, eseq i

private lemma st_next_eq (m : ℕ) : (st m).next = eseq (m + 1) := by
  unfold eseq
  rw [st_succ, stepState]
  cases (st m).mode <;> rcases (st m).rem with _ | _ | _ <;> rfl

private lemma st_psum_eq (m : ℕ) : (st m).psum = psum m := by
  induction m with
  | zero => simp [st_zero, psum]
  | succ m ih =>
    rw [psum, Finset.sum_range_succ, ← psum, ← ih]
    rw [st_succ, stepState]
    cases (st m).mode <;> rcases (st m).rem with _ | _ | _ <;> rfl

/- Core inductive invariant of `st` -/

private structure StInv (m : ℕ) : Prop where
  hcyc : 1 ≤ (st m).cyc
  hpar : ¬ Even (m + (st m).rem)
  hcyc_le : 10 * (st m).cyc ≤ m + (st m).rem
  hlt : (st m).curr < (st m).next
  hlin : m + 1 ≤ (st m).curr
  hg_next : (st m).mode = .graham → 2 ≤ m →
    (st m).next = (st m).psum + (if Even m then 1 else 0)
  hg_psum : (st m).mode = .graham → 3 ≤ m → (st m).curr + 2 ≤ (st m).psum
  hg_base : (st m).mode = .graham → (st m).rem = 0 → (st m).base = (st m).psum
  hb_m : (st m).mode = .block → 10 * (st m).cyc ≤ m
  hb_base : (st m).mode = .block → 10 * (st m).cyc ≤ (st m).base
  hb_rem : (st m).mode = .block → (st m).rem ≤ 2 * (st m).cyc + 3
  hb_curr : (st m).mode = .block →
    (st m).curr + (st m).rem = (st m).base + 2 * (st m).cyc + 3
  hb_psum : (st m).mode = .block →
    (2 * (st m).cyc + 4 - (st m).rem) * (st m).base + 10 * (st m).cyc ≤ (st m).psum
  hb_next_pos : (st m).mode = .block → (st m).rem ≠ 0 → (st m).next = (st m).curr + 1
  hb_next_zero : (st m).mode = .block → (st m).rem = 0 →
    (st m).next = (st m).psum + (st m).curr - (st m).base + 2

private lemma st_inv (m : ℕ) : StInv m := by
  induction m with
  | zero =>
    refine ⟨by simp [st_zero], ?_, by simp [st_zero], by simp [st_zero], by simp [st_zero],
      fun _ h => by omega, fun _ h => by omega, fun _ h => by simp [st_zero] at h,
      fun h => by simp [st_zero] at h, fun h => by simp [st_zero] at h,
      fun h => by simp [st_zero] at h, fun h => by simp [st_zero] at h,
      fun h => by simp [st_zero] at h, fun h => by simp [st_zero] at h,
      fun h => by simp [st_zero] at h⟩
    show ¬ Even (0 + 11)
    decide
  | succ m ih =>
    have hcyc := ih.hcyc
    have hpar := ih.hpar
    have hcyc_le := ih.hcyc_le
    have hlt := ih.hlt
    have hlin := ih.hlin
    cases hmode : (st m).mode with
    | graham =>
      have hg_next := ih.hg_next hmode
      have hg_psum := ih.hg_psum hmode
      have hg_base := ih.hg_base hmode
      cases hrem : (st m).rem with
      | zero =>
        have hst : st (m + 1) =
            ⟨(st m).next, (st m).next + 1, (st m).psum + (st m).curr,
              .block, (st m).cyc, 2 * (st m).cyc + 3, (st m).base⟩ := by
          rw [st_succ, stepState, hmode, hrem]
        have hm_ge : 10 * (st m).cyc ≤ m := by omega
        have hm_odd : ¬ Even m := by simpa [hrem] using hpar
        have hm1_even : Even (m + 1) := by simp [Nat.even_add_one, hm_odd]
        have hbase_eq : (st m).base = (st m).psum := hg_base hrem
        have hnext_eq : (st m).next = (st m).psum := by
          have := hg_next (by omega)
          simp only [if_neg hm_odd, add_zero] at this
          exact this
        have hpsum_ge : (st m).curr + 2 ≤ (st m).psum := hg_psum (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_,
          fun h => by simp [hst] at h, fun h => by simp [hst] at h, fun h => by simp [hst] at h,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hst] using hcyc
        · rw [hst]; dsimp only
          rw [Nat.even_add]
          have hodd : ¬ Even (2 * (st m).cyc + 3) := by
            intro ⟨t, ht⟩; omega
          simp [hm1_even, hodd]
        · rw [hst]; dsimp only; omega
        · rw [hst]; dsimp only; omega
        · rw [hst]; dsimp only; omega
        · intro _; rw [hst]; dsimp only; omega
        · intro _; rw [hst]; dsimp only; omega
        · intro _; rw [hst]
        · intro _; rw [hst]; dsimp only; omega
        · intro _; rw [hst]; dsimp only
          rw [show 2 * (st m).cyc + 4 - (2 * (st m).cyc + 3) = 1 by omega, one_mul]
          omega
        · intro _ _; rw [hst]
        · intro _ h0; rw [hst] at h0; dsimp only at h0; omega
      | succ r =>
        cases r with
        | zero =>
          have hst : st (m + 1) =
              ⟨(st m).next, (st m).psum + (st m).curr, (st m).psum + (st m).curr,
                .graham, (st m).cyc, 0, (st m).psum + (st m).curr⟩ := by
            rw [st_succ, stepState, hmode, hrem]
          have hm_ge : 9 ≤ m := by omega
          have hm1_odd : ¬ Even (m + 1) := by simpa [hrem] using hpar
          have hnext_le : (st m).next ≤ (st m).psum + 1 := by
            have := hg_next (by omega)
            split_ifs at this <;> omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            fun h => by simp [hst] at h⟩
          · simpa [hst] using hcyc
          · rw [hst]; dsimp only; simpa [hrem] using hpar
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only; omega
          · intro _ _; rw [hst]; dsimp only; simp [if_neg hm1_odd]
          · intro _ _; rw [hst]; dsimp only; omega
          · intro _ _; rw [hst]
        | succ r =>
          have hst : st (m + 1) =
              ⟨(st m).next,
                if m = 0 then 3 else (st m).psum + (st m).curr + (if Even (m + 1) then 1 else 0),
                (st m).psum + (st m).curr, .graham, (st m).cyc, r + 1, 0⟩ := by
            rw [st_succ, stepState, hmode, hrem]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            fun h => by simp [hst] at h⟩
          · simpa [hst] using hcyc
          · rw [hst]; dsimp only
            have : m + 1 + (r + 1) = m + (r + 2) := by omega
            simpa [hrem, this] using hpar
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only
            by_cases hm0 : m = 0
            · subst hm0; simp [st_zero]
            · by_cases hm1 : m = 1
              · subst hm1
                simp only [if_neg (by omega : (1 : ℕ) ≠ 0), st_one]
                have he2 : Even (1 + 1) := ⟨1, rfl⟩
                simp [he2]
              · have hnext_le : (st m).next ≤ (st m).psum + 1 := by
                  have := hg_next (by omega)
                  split_ifs at this <;> omega
                simp only [if_neg hm0]
                split_ifs <;> omega
          · rw [hst]; dsimp only; omega
          · intro _ hm2; rw [hst]; dsimp only
            simp only [if_neg (by omega : m ≠ 0)]
          · intro _ hm3; rw [hst]; dsimp only
            have hnext_le : (st m).next ≤ (st m).psum + 1 := by
              have := hg_next (by omega)
              split_ifs at this <;> omega
            omega
          · intro _ h0; rw [hst] at h0; dsimp only at h0; omega
    | block =>
      have hb_m := ih.hb_m hmode
      have hb_base := ih.hb_base hmode
      have hb_rem := ih.hb_rem hmode
      have hb_curr := ih.hb_curr hmode
      have hb_psum := ih.hb_psum hmode
      have hb_next_pos := ih.hb_next_pos hmode
      have hb_next_zero := ih.hb_next_zero hmode
      cases hrem : (st m).rem with
      | zero =>
        have hst : st (m + 1) =
            ⟨(st m).next, (st m).psum + (st m).curr + 1, (st m).psum + (st m).curr,
              .graham, (st m).cyc + 1,
              stretchLen (st m).next ((st m).psum + (st m).curr + 1), 0⟩ := by
          rw [st_succ, stepState, hmode, hrem]
        have hm_odd : ¬ Even m := by simpa [hrem] using hpar
        have hm1_even : Even (m + 1) := by simp [Nat.even_add_one, hm_odd]
        have hlen_odd : ¬ Even (stretchLen (st m).next ((st m).psum + (st m).curr + 1)) :=
          stretchLen_odd _ _
        have hlen_ge : 21 ≤ stretchLen (st m).next ((st m).psum + (st m).curr + 1) :=
          stretchLen_ge _ _
        have hnext_eq : (st m).next = (st m).psum + (st m).curr - (st m).base + 2 :=
          hb_next_zero hrem
        have hbase_le_psum : (st m).base ≤ (st m).psum := by
          rw [hrem, Nat.sub_zero] at hb_psum
          have h1 : 1 * (st m).base ≤ (2 * (st m).cyc + 4) * (st m).base :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun h => by simp [hst] at h, fun h => by simp [hst] at h,
          fun h => by simp [hst] at h, fun h => by simp [hst] at h,
          fun h => by simp [hst] at h, fun h => by simp [hst] at h,
          fun h => by simp [hst] at h⟩
        · rw [hst]; dsimp only; omega
        · rw [hst]; dsimp only
          rw [Nat.even_add]
          simp [hm1_even, hlen_odd]
        · rw [hst]; dsimp only; omega
        · rw [hst]; dsimp only; omega
        · rw [hst]; dsimp only; omega
        · intro _ _; rw [hst]; dsimp only; simp [hm1_even]
        · intro _ _; rw [hst]; dsimp only; omega
        · intro _ h0; rw [hst] at h0; dsimp only at h0; omega
      | succ r =>
        have hbase_le_curr : (st m).base ≤ (st m).curr := by omega
        have hnext_eq : (st m).next = (st m).curr + 1 := hb_next_pos (by omega)
        cases r with
        | zero =>
          have hrem1 : (st m).rem = 1 := hrem
          have hst : st (m + 1) =
              ⟨(st m).next, (st m).psum + (st m).curr + (st m).next - (st m).base + 2,
                (st m).psum + (st m).curr, .block, (st m).cyc, 0, (st m).base⟩ := by
            rw [st_succ, stepState, hmode, hrem]
          have hmul : (2 * (st m).cyc + 4) * (st m).base =
              (2 * (st m).cyc + 4 - 1) * (st m).base + (st m).base := by
            conv_lhs => rw [show 2 * (st m).cyc + 4 = (2 * (st m).cyc + 4 - 1) + 1 by omega]
            rw [add_mul, one_mul]
          have hbase_le_psum : (st m).base ≤ (st m).psum := by
            rw [hrem1] at hb_psum
            have h1 : 1 * (st m).base ≤ (2 * (st m).cyc + 4 - 1) * (st m).base :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hst] using hcyc
          · rw [hst]; dsimp only; simpa [hrem] using hpar
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only
            rw [hrem1] at hb_psum
            rw [Nat.sub_zero, hmul]
            omega
          · intro _ h0; rw [hst] at h0; dsimp only at h0; exact absurd rfl h0
          · intro _ _; rw [hst]
        | succ r =>
          have hrem2 : (st m).rem = r + 2 := hrem
          have hst : st (m + 1) =
              ⟨(st m).next, (st m).next + 1, (st m).psum + (st m).curr,
                .block, (st m).cyc, r + 1, (st m).base⟩ := by
            rw [st_succ, stepState, hmode, hrem]
          have hmul : (2 * (st m).cyc + 4 - (r + 1)) * (st m).base =
              (2 * (st m).cyc + 4 - (r + 2)) * (st m).base + (st m).base := by
            conv_lhs =>
              rw [show 2 * (st m).cyc + 4 - (r + 1) = (2 * (st m).cyc + 4 - (r + 2)) + 1 by omega]
            rw [add_mul, one_mul]
          refine ⟨?_, ?_, ?_, ?_, ?_,
            fun h => by simp [hst] at h, fun h => by simp [hst] at h, fun h => by simp [hst] at h,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hst] using hcyc
          · rw [hst]; dsimp only
            have : m + 1 + (r + 1) = m + (r + 2) := by omega
            simpa [hrem, this] using hpar
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only; omega
          · rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only; omega
          · intro _; rw [hst]; dsimp only
            rw [hrem2] at hb_psum
            rw [hmul]
            omega
          · intro _ _; rw [hst]
          · intro _ h0; rw [hst] at h0; dsimp only at h0; omega

/- Consequences of `st_inv` -/

private lemma eseq_strictMono : StrictMono eseq := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [← st_next_eq m]
  exact (st_inv m).hlt

private lemma eseq_lin (m : ℕ) : m + 1 ≤ eseq m :=
  (st_inv m).hlin

private lemma eseq_pos (m : ℕ) : 0 < eseq m := by
  have := eseq_lin m
  omega

private lemma eseq_succ_of_graham {m : ℕ} (hm : 2 ≤ m) (hg : (st m).mode = .graham) :
    eseq (m + 1) = psum m + (if Even m then 1 else 0) := by
  rw [← st_next_eq m, ← st_psum_eq m]
  exact (st_inv m).hg_next hg hm

private lemma eseq_overlap {m : ℕ} (hm : 3 ≤ m) :
    2 * eseq m + eseq (m - 1) ≤ 2 * psum m + 2 := by
  set k := m - 1
  have hm_eq : m = k + 1 := by omega
  have hk2 : 2 ≤ k := by omega
  rw [hm_eq]
  have hS : psum (k + 1) = psum k + eseq k := by simp [psum, Finset.sum_range_succ]
  rw [hS, ← st_next_eq k, ← st_psum_eq k]
  change 2 * (st k).next + (st k).curr ≤ 2 * ((st k).psum + (st k).curr) + 2
  have hinv := st_inv k
  cases hmode : (st k).mode with
  | graham =>
    have h1 := hinv.hg_next hmode hk2
    split_ifs at h1 <;> omega
  | block =>
    have hcyc := hinv.hcyc
    have hbase := hinv.hb_base hmode
    have hrem := hinv.hb_rem hmode
    have hcurr := hinv.hb_curr hmode
    have hpsum := hinv.hb_psum hmode
    have hbase_le_psum : (st k).base ≤ (st k).psum := by
      have h1 : 1 * (st k).base ≤ (2 * (st k).cyc + 4 - (st k).rem) * (st k).base :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hr : (st k).rem = 0
    · have h1 := hinv.hb_next_zero hmode hr
      omega
    · have h1 := hinv.hb_next_pos hmode hr
      omega

/- Phase stepping and cycle progression -/

private lemma rem_add (m d : ℕ) (hd : d ≤ (st m).rem) :
    (st (m + d)).rem = (st m).rem - d ∧
    (st (m + d)).mode = (st m).mode ∧
    (st (m + d)).cyc = (st m).cyc ∧
    ((st m).mode = .block → (st (m + d)).base = (st m).base) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases ih (by omega) with ⟨hrem, hmode, hcyc, hbase⟩
    rw [show m + (d + 1) = (m + d) + 1 by omega, st_succ, stepState]
    cases hm : (st (m + d)).mode with
    | graham =>
      cases hr : (st (m + d)).rem with
      | zero => omega
      | succ r =>
        cases r with
        | zero =>
          refine ⟨by dsimp only; omega, by dsimp only; rw [← hm, hmode],
            by dsimp only; exact hcyc, fun hb => by rw [hb] at hmode; rw [hmode] at hm; cases hm⟩
        | succ r =>
          refine ⟨by dsimp only; omega, by dsimp only; rw [← hm, hmode],
            by dsimp only; exact hcyc, fun hb => by rw [hb] at hmode; rw [hmode] at hm; cases hm⟩
    | block =>
      cases hr : (st (m + d)).rem with
      | zero => omega
      | succ r =>
        cases r with
        | zero =>
          refine ⟨by dsimp only; omega, by dsimp only; rw [← hm, hmode],
            by dsimp only; exact hcyc, fun hb => by dsimp only; exact hbase hb⟩
        | succ r =>
          refine ⟨by dsimp only; omega, by dsimp only; rw [← hm, hmode],
            by dsimp only; exact hcyc, fun hb => by dsimp only; exact hbase hb⟩

private lemma st_cyc_mono : Monotone fun m => (st m).cyc := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [st_succ, stepState]
  cases (st m).mode <;> rcases (st m).rem with _ | _ | _ <;> dsimp only <;> omega

private lemma exists_graham_end (n : ℕ) :
    ∃ b, n ≤ b ∧ (st b).mode = .graham ∧ (st b).rem = 0 := by
  set m₁ := n + (st n).rem
  have h1 := rem_add n (st n).rem le_rfl
  have hm₁_rem : (st m₁).rem = 0 := by simpa [m₁] using h1.1
  cases hm₁_mode : (st m₁).mode with
  | graham => exact ⟨m₁, by omega, hm₁_mode, hm₁_rem⟩
  | block =>
    have hst : (st (m₁ + 1)).mode = .graham := by
      rw [st_succ, stepState, hm₁_mode, hm₁_rem]
    set m₂ := (m₁ + 1) + (st (m₁ + 1)).rem
    have h2 := rem_add (m₁ + 1) (st (m₁ + 1)).rem le_rfl
    exact ⟨m₂, by omega, by rw [h2.2.1, hst], by simpa [m₂] using h2.1⟩

private lemma exists_block_end (n : ℕ) :
    ∃ c, n ≤ c ∧ (st c).mode = .block ∧ (st c).rem = 0 := by
  set m₁ := n + (st n).rem
  have h1 := rem_add n (st n).rem le_rfl
  have hm₁_rem : (st m₁).rem = 0 := by simpa [m₁] using h1.1
  cases hm₁_mode : (st m₁).mode with
  | block => exact ⟨m₁, by omega, hm₁_mode, hm₁_rem⟩
  | graham =>
    have hst : (st (m₁ + 1)).mode = .block := by
      rw [st_succ, stepState, hm₁_mode, hm₁_rem]
    set m₂ := (m₁ + 1) + (st (m₁ + 1)).rem
    have h2 := rem_add (m₁ + 1) (st (m₁ + 1)).rem le_rfl
    exact ⟨m₂, by omega, by rw [h2.2.1, hst], by simpa [m₂] using h2.1⟩

private lemma exists_block_end_cyc (n K : ℕ) :
    ∃ c, n ≤ c ∧ (st c).mode = .block ∧ (st c).rem = 0 ∧ K ≤ (st c).cyc := by
  induction K with
  | zero =>
    rcases exists_block_end n with ⟨c, hnc, hm, hr⟩
    exact ⟨c, hnc, hm, hr, Nat.zero_le _⟩
  | succ K ih =>
    rcases ih with ⟨c₁, hnc₁, hm₁, hr₁, hK⟩
    have hcyc_succ : (st (c₁ + 1)).cyc = (st c₁).cyc + 1 := by
      rw [st_succ, stepState, hm₁, hr₁]
    rcases exists_block_end (c₁ + 1) with ⟨c₂, hc₂, hm₂, hr₂⟩
    have hmono : (st (c₁ + 1)).cyc ≤ (st c₂).cyc := st_cyc_mono hc₂
    exact ⟨c₂, by omega, hm₂, hr₂, by omega⟩

/- `liminf` and `limsup` properties -/

private lemma eseq_ratio_ge_one (n : ℕ) :
    (1 : ℝ) ≤ eseq (n + 1) / (eseq n : ℝ) := by
  have hpos : (0 : ℝ) < (eseq n : ℝ) := by exact_mod_cast eseq_pos n
  have hle : (eseq n : ℝ) ≤ (eseq (n + 1) : ℝ) := by
    exact_mod_cast (eseq_strictMono (Nat.lt_succ_self n)).le
  rw [one_le_div hpos]
  exact hle

private lemma eseq_liminf_eq_one :
    liminf (fun n => eseq (n + 1) / (eseq n : ℝ)) atTop = 1 := by
  have hfreq_le : ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n in atTop, eseq (n + 1) / (eseq n : ℝ) ≤ 1 + ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    rcases exists_graham_end (max N K) with ⟨b, hb, hbm, hbr⟩
    refine ⟨b + 1, by omega, ?_⟩
    have hst : st (b + 1) =
        ⟨(st b).next, (st b).next + 1, (st b).psum + (st b).curr,
          .block, (st b).cyc, 2 * (st b).cyc + 3, (st b).base⟩ := by
      rw [st_succ, stepState, hbm, hbr]
    have hsucc : eseq (b + 1 + 1) = eseq (b + 1) + 1 := by
      rw [← st_next_eq (b + 1), eseq, hst]
    have hpos : (0 : ℝ) < (eseq (b + 1) : ℝ) := by exact_mod_cast eseq_pos (b + 1)
    have hK_le : (K : ℝ) ≤ (eseq (b + 1) : ℝ) := by
      have := eseq_lin (b + 1)
      exact_mod_cast (show K ≤ eseq (b + 1) by omega)
    have h1_lt : (1 : ℝ) < ε * (eseq (b + 1) : ℝ) := by
      have hdiv : 1 / ε < (eseq (b + 1) : ℝ) := lt_of_lt_of_le hK hK_le
      have := (div_lt_iff₀ hε).mp hdiv
      linarith
    rw [hsucc]
    push_cast
    rw [div_le_iff₀ hpos]
    linarith
  have hge_bdd : atTop.IsBoundedUnder (· ≥ ·) (fun n => eseq (n + 1) / (eseq n : ℝ)) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall eseq_ratio_ge_one)⟩
  have hge_cobdd : atTop.IsCoboundedUnder (· ≥ ·) (fun n => eseq (n + 1) / (eseq n : ℝ)) := by
    refine ⟨2, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    have hf : ∃ᶠ n in atTop, eseq (n + 1) / (eseq n : ℝ) ≤ 1 + 1 := hfreq_le 1 one_pos
    rcases (ha.and_frequently hf).exists with ⟨n, han, hn2⟩
    linarith
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact Filter.liminf_le_of_frequently_le (hfreq_le ε hε) hge_bdd
  · exact Filter.le_liminf_of_le hge_cobdd (Filter.Eventually.of_forall eseq_ratio_ge_one)

private lemma eseq_limsup_eq_top :
    limsup (fun n => eseq (n + 1) / (eseq n : ENNReal)) atTop = ⊤ := by
  have hK_le : ∀ K : ℕ, (K : ENNReal) ≤
      limsup (fun n => eseq (n + 1) / (eseq n : ENNReal)) atTop := by
    intro K
    refine Filter.le_limsup_of_frequently_le' ?_
    rw [Filter.frequently_atTop]
    intro N
    rcases exists_block_end_cyc N K with ⟨c, hNc, hcm, hcr, hKcyc⟩
    refine ⟨c, hNc, ?_⟩
    have hinv := st_inv c
    have hcyc := hinv.hcyc
    have hbase := hinv.hb_base hcm
    have hcurr := hinv.hb_curr hcm
    have hpsum := hinv.hb_psum hcm
    have hnext := hinv.hb_next_zero hcm hcr
    rw [hcr, Nat.sub_zero] at hpsum
    rw [hcr, add_zero] at hcurr
    have hcurr_lt : (st c).curr ≤ 2 * (st c).base := by omega
    have hbase_le_psum : (st c).base ≤ (st c).psum := by
      have h1 : 1 * (st c).base ≤ (2 * (st c).cyc + 4) * (st c).base :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hnat : K * eseq c ≤ eseq (c + 1) := by
      rw [← st_next_eq c, eseq]
      have h1 : K * (st c).curr ≤ (st c).cyc * (2 * (st c).base) :=
        Nat.mul_le_mul hKcyc hcurr_lt
      have h2 : (st c).cyc * (2 * (st c).base) = 2 * (st c).cyc * (st c).base := by ring
      have h3 : (2 * (st c).cyc + 4) * (st c).base =
          2 * (st c).cyc * (st c).base + 4 * (st c).base := by ring
      omega
    have hne0 : (eseq c : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (eseq_pos c).ne'
    have hnetop : (eseq c : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (eseq c)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)]
    exact_mod_cast hnat
  by_contra hne
  obtain ⟨K, hK⟩ := exists_nat_gt (limsup (fun n => eseq (n + 1) / (eseq n : ENNReal)) atTop).toReal
  have hle := hK_le K
  have hle' : (K : ℝ) ≤ (limsup (fun n => eseq (n + 1) / (eseq n : ENNReal)) atTop).toReal := by
    have := ENNReal.toReal_mono hne hle
    simpa using this
  linarith

/- Incompleteness after removing any infinite subset -/

private lemma eseq_not_isAddComplete {B : Set ℕ} (hB : B ⊆ range eseq) (hB' : B.Infinite) :
    ¬ IsAddComplete (range eseq \ B) := by
  have hpre : (eseq ⁻¹' B).Infinite := by
    intro hfin
    refine hB' <| (hfin.image eseq).subset fun b hb => ?_
    obtain ⟨m, rfl⟩ := hB hb
    exact ⟨m, hb, rfl⟩
  obtain ⟨i₀, hi₀B, hi₀⟩ := hpre.exists_gt 0
  have hAi₀ : 2 ≤ eseq i₀ := by
    have := eseq_lin i₀
    omega
  rw [IsAddComplete, Filter.not_eventually, Filter.frequently_atTop]
  intro N
  obtain ⟨m, hmB, hm⟩ := hpre.exists_gt (max (max i₀ N) 2)
  cases hmode : (st m).mode with
  | graham =>
    have hsum_le : psum m ≤ eseq (m + 1) := by
      rw [eseq_succ_of_graham (by omega) hmode]
      split_ifs <;> omega
    have hAm_lt : eseq m < eseq (m + 1) := eseq_strictMono (Nat.lt_succ_self m)
    have hAm_ge : m + 1 ≤ eseq m := eseq_lin m
    refine ⟨eseq (m + 1) - 1, by omega, ?_⟩
    rintro ⟨C, hC, hsumC⟩
    have hCsub : C ⊆ ((Finset.range m).erase i₀).image eseq := by
      intro x hx
      obtain ⟨⟨i, rfl⟩, hxB⟩ := hC hx
      have hle : eseq i ≤ ∑ y ∈ C, y :=
        Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hi_lt : i < m + 1 := eseq_strictMono.lt_iff_lt.mp (by omega)
      have hi_ne_m : i ≠ m := by rintro rfl; exact hxB hmB
      have hi_ne_i₀ : i ≠ i₀ := by rintro rfl; exact hxB hi₀B
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hi_ne_i₀, Finset.mem_range.mpr (by omega)⟩, rfl⟩
    have h1 : ∑ y ∈ C, y ≤ ∑ i ∈ (Finset.range m).erase i₀, eseq i :=
      (Finset.sum_le_sum_of_subset hCsub).trans
        (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
    have h2 : eseq i₀ + ∑ i ∈ (Finset.range m).erase i₀, eseq i = psum m :=
      Finset.add_sum_erase (Finset.range m) eseq (Finset.mem_range.mpr (by omega))
    omega
  | block =>
    set c := m + (st m).rem
    have hrem := rem_add m (st m).rem le_rfl
    have hc_rem : (st c).rem = 0 := by simpa [c] using hrem.1
    have hc_mode : (st c).mode = .block := by rw [hrem.2.1, hmode]
    have hc_base : (st c).base = (st m).base := hrem.2.2.2 hmode
    set j := c + 1
    have hinv_m := st_inv m
    have hbase_le_Am : (st m).base ≤ eseq m := by
      have h1 := hinv_m.hb_rem hmode
      have h2 := hinv_m.hb_curr hmode
      change (st m).base ≤ (st m).curr
      omega
    have hAj : eseq j = psum j - (st m).base + 2 := by
      have hS : psum j = psum c + eseq c := by simp [j, psum, Finset.sum_range_succ]
      rw [← st_next_eq c, hS, ← st_psum_eq c, eseq, ← hc_base]
      exact (st_inv c).hb_next_zero hc_mode hc_rem
    have hAm_lt_Aj : eseq m < eseq j := eseq_strictMono (by omega)
    have hAm_ge : m + 1 ≤ eseq m := eseq_lin m
    refine ⟨eseq j - 1, by omega, ?_⟩
    rintro ⟨C, hC, hsumC⟩
    have hCsub : C ⊆ ((Finset.range j).erase m).image eseq := by
      intro x hx
      obtain ⟨⟨i, rfl⟩, hxB⟩ := hC hx
      have hle : eseq i ≤ ∑ y ∈ C, y :=
        Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hi_lt : i < j := eseq_strictMono.lt_iff_lt.mp (by omega)
      have hi_ne_m : i ≠ m := by rintro rfl; exact hxB hmB
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hi_ne_m, Finset.mem_range.mpr hi_lt⟩, rfl⟩
    have h1 : ∑ y ∈ C, y ≤ ∑ i ∈ (Finset.range j).erase m, eseq i :=
      (Finset.sum_le_sum_of_subset hCsub).trans
        (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
    have h2 : eseq m + ∑ i ∈ (Finset.range j).erase m, eseq i = psum j :=
      Finset.add_sum_erase (Finset.range j) eseq (Finset.mem_range.mpr (by omega))
    omega

/- Finite-stretch Graham recurrence and gap descent -/

private def cP (a m : ℕ) : Set ℕ :=
  {k | ∃ I : Finset ℕ, I ⊆ Finset.Ico a m ∧ k = ∑ i ∈ I, eseq i}

private def cS (a m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a m, eseq i

private def cTail (a : ℕ) : Set ℕ :=
  Set.range (fun m => eseq (a + m))

private lemma cP_mono {a m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : cP a m₁ ⊆ cP a m₂ := by
  rintro k ⟨I, hI, rfl⟩
  exact ⟨I, hI.trans (Finset.Ico_subset_Ico_right h), rfl⟩

private lemma cP_subset_subsetSums {a m : ℕ} :
    cP a m ⊆ subsetSums (cTail a) := by
  rintro k ⟨I, hI, rfl⟩
  refine ⟨I.image eseq, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
    have hia : a ≤ i := (Finset.mem_Ico.1 (hI hi)).1
    exact ⟨i - a, by dsimp only; rw [Nat.add_sub_cancel' hia]⟩
  · rw [Finset.sum_image]
    intro x _ y _ hxy
    exact eseq_strictMono.injective hxy

private lemma cP_mem_of_lt {a m₁ m₂ k : ℕ} (hk : k ∈ cP a m₂) (hkl : k < eseq m₁) :
    k ∈ cP a m₁ := by
  rcases hk with ⟨I, hI, rfl⟩
  refine ⟨I, fun i hi => ?_, rfl⟩
  have hia : a ≤ i := (Finset.mem_Ico.1 (hI hi)).1
  have hle : eseq i ≤ ∑ j ∈ I, eseq j :=
    Finset.single_le_sum (f := eseq) (fun _ _ => Nat.zero_le _) hi
  have him : i < m₁ := eseq_strictMono.lt_iff_lt.1 (by omega)
  exact Finset.mem_Ico.2 ⟨hia, him⟩

private lemma cP_add_disjoint {a m₁ m₂ k₁ k₂ : ℕ} (ha1 : a ≤ m₁) (h12 : m₁ ≤ m₂)
    (hk₁ : k₁ ∈ cP a m₁) {J : Finset ℕ} (hJ : J ⊆ Finset.Ico m₁ m₂)
    (hk₂ : k₂ = ∑ i ∈ J, eseq i) : k₁ + k₂ ∈ cP a m₂ := by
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
  have hsum := Finset.sum_sdiff hI (f := eseq)
  change ∑ i ∈ Finset.Ico a m, eseq i - ∑ i ∈ I, eseq i = ∑ i ∈ Finset.Ico a m \ I, eseq i
  omega

private lemma cS_succ {a m : ℕ} (ham : a ≤ m) :
    cS a (m + 1) = cS a m + eseq m := by
  simp only [cS, Nat.Ico_succ_right_eq_insert_Ico ham,
    Finset.sum_insert (by simp : m ∉ Finset.Ico a m)]
  omega

private lemma cS_ge_two_mul {a m : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) :
    2 * (m - a) ≤ cS a m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  induction d with
  | zero => simp [cS]
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, cS_succ (by omega)]
    have h2 := eseq_lin (a + d)
    omega

private lemma cS_eq_sum_range (a r : ℕ) :
    cS a (a + r) = ∑ j ∈ Finset.range r, eseq (a + j) := by
  induction r with
  | zero => simp [cS]
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by omega, cS_succ (by omega),
      Finset.sum_range_succ, ih]

private structure Stretch (a b : ℕ) : Prop where
  ha : 2 ≤ a
  ha_even : Even a
  hb_odd : ¬ Even b
  hlen : a + 21 ≤ b
  hgraham : ∀ m, a ≤ m → m < b → (st m).mode = .graham

private lemma Stretch.psum_add_cS {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m < b) :
    psum a + cS a m + (if Even m then 1 else 0) = eseq (m + 1) := by
  have hsplit : psum a + cS a m = psum m := Finset.sum_range_add_sum_Ico eseq hm1
  have hsucc := eseq_succ_of_graham (m := m) (by have := hs.ha; omega) (hs.hgraham m hm1 hm2)
  omega

private lemma Stretch.add_two {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m + 1 < b) :
    eseq (m + 2) + (if Even m then 1 else 0) =
      eseq (m + 1) + eseq m + (if Even m then 0 else 1) := by
  have h1 := eseq_succ_of_graham (m := m) (by have := hs.ha; omega) (hs.hgraham m hm1 (by omega))
  have h2 := eseq_succ_of_graham (m := m + 1) (by have := hs.ha; omega)
    (hs.hgraham (m + 1) (by omega) hm2)
  rw [show m + 1 + 1 = m + 2 by omega] at h2
  have hS : psum (m + 1) = psum m + eseq m := by simp [psum, Finset.sum_range_succ]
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
    (he : Even m) : eseq (m + 2) + 1 = eseq (m + 1) + eseq m := by
  have h := hs.add_two hm1 hm2
  simp only [if_pos he] at h
  omega

private lemma Stretch.add_two_odd {a b m : ℕ} (hs : Stretch a b) (hm1 : a ≤ m) (hm2 : m + 1 < b)
    (ho : ¬ Even m) : eseq (m + 2) = eseq (m + 1) + eseq m + 1 := by
  have h := hs.add_two hm1 hm2
  simp only [if_neg ho] at h
  omega

private lemma Stretch.psum_add_cS_even {a b m : ℕ} (hs : Stretch a b) (hm1 : a + 1 ≤ m)
    (hm2 : m < b) (he : Even m) : psum a + cS a m = eseq m + eseq (m - 1) := by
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
    eseq (h + 1) + eseq h ≤ psum a + cS a (h + 1) + 1 ∧
      psum a + cS a (h + 1) ≤ eseq (h + 1) + eseq h := by
  have h1 := hs.psum_add_cS hh1 hh2
  have h2 := cS_succ hh1
  split_ifs at h1 <;> omega

private lemma Stretch.eq_fibSeq {a b : ℕ} (hs : Stretch a b) :
    ∀ j, a + j ≤ b → eseq (a + j) = fibSeq (eseq a) (eseq (a + 1)) j := by
  suffices hpair : ∀ j, a + j ≤ b →
      eseq (a + j) = fibSeq (eseq a) (eseq (a + 1)) j ∧
      (a + j + 1 ≤ b → eseq (a + j + 1) = fibSeq (eseq a) (eseq (a + 1)) (j + 1)) from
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
    have hge := eseq_lin (a + j)
    by_cases he : Even j
    · have hea : Even (a + j) := hpar.2 he
      simp only [if_pos he, if_pos hea] at hrec ⊢
      omega
    · have hoa : ¬ Even (a + j) := fun h => he (hpar.1 h)
      simp only [if_neg he, if_neg hoa] at hrec ⊢
      omega

/- Finite-range gap predicate and Graham gap descent -/

private def HasGapUpTo (a b w x : ℕ) : Prop :=
  ∀ n, x ≤ n → n < eseq b → ∃ p ∈ cP a b, n ≤ p ∧ p ≤ n + w

private lemma Stretch.lemma1_aux {a b : ℕ} (hs : Stretch a b) (k : ℕ) (hk : a + 3 + k ≤ b) :
    eseq (a + 3 + k) ≤ cS a (a + 3 + k) ∧
      ∀ n ≤ cS a (a + 3 + k), ∃ p ∈ cP a (a + 3 + k),
        n ≤ p ∧ p ≤ n + cS a (a + 3) := by
  induction k with
  | zero =>
    simp only [add_zero]
    have hS : cS a (a + 3) = eseq a + eseq (a + 1) + eseq (a + 2) := by
      rw [show a + 3 = (a + 2) + 1 by omega, cS_succ (by omega),
          show a + 2 = (a + 1) + 1 by omega, cS_succ (by omega),
          cS_succ (by omega)]
      simp [cS]
    have hf3 : eseq (a + 3) ≤ eseq (a + 2) + eseq (a + 1) + 1 := by
      have h := hs.add_two (m := a + 1) (by omega) (by have := hs.hlen; omega)
      rw [show a + 1 + 2 = a + 3 by omega, show a + 1 + 1 = a + 2 by omega] at h
      split_ifs at h <;> omega
    have hfa := eseq_lin a
    refine ⟨by omega, fun n hn => ?_⟩
    exact ⟨cS a (a + 3), ⟨Finset.Ico a (a + 3), Finset.Subset.rfl, rfl⟩, hn, by omega⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hfle, hcov⟩
    set m := a + 3 + k
    have hSm1 : cS a (m + 1) = cS a m + eseq m := cS_succ (by omega)
    have hfm1 : eseq (m + 1) ≤ 2 * eseq m := by
      have hrec := hs.add_two (m := m - 1) (by omega) (by omega)
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hrec
      have hlt : eseq (m - 1) < eseq m := eseq_strictMono (by omega)
      split_ifs at hrec <;> omega
    rw [show a + 3 + (k + 1) = m + 1 by omega]
    refine ⟨by omega, fun n hn => ?_⟩
    by_cases hle : n ≤ cS a m
    · rcases hcov n hle with ⟨p, hp, hnp, hpu⟩
      exact ⟨p, cP_mono (Nat.le_succ m) hp, hnp, hpu⟩
    · have hfn : eseq m ≤ n := by omega
      have hsub : n - eseq m ≤ cS a m := by omega
      rcases hcov (n - eseq m) hsub with ⟨p, hp, hnp, hpu⟩
      have hp' : p + eseq m ∈ cP a (m + 1) :=
        cP_add_disjoint (by omega) (Nat.le_succ m) hp (J := {m}) (by simp) (by simp)
      exact ⟨p + eseq m, hp', by omega, by omega⟩

private lemma Stretch.lemma1 {a b : ℕ} (hs : Stretch a b) :
    HasGapUpTo a b (cS a (a + 3)) 0 := by
  have hk : a + 3 + (b - (a + 3)) = b := by have := hs.hlen; omega
  have haux := hs.lemma1_aux (b - (a + 3)) (by omega)
  rw [hk] at haux
  intro n _ hnb
  exact haux.2 n (by omega)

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
    ∑ i ∈ cTele a₀ k, eseq i = eseq (a₀ + 2 * k) + k := by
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
    (∑ i ∈ cTele a₀ k, eseq i) + k = eseq (a₀ + 2 * k) := by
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
    (hm1 : a + 2 * y ≤ m) (hm2 : m ≤ b) : eseq m + y ∈ cP a (m + 1) := by
  set a₀ := m - 2 * y
  have hae : Even a₀ := by
    rcases he with ⟨t, ht⟩
    exact ⟨t - y, by omega⟩
  have hsum := hs.tele_sum_even (a₀ := a₀) (by omega) hae y (by omega)
  rw [show a₀ + 2 * y = m by omega] at hsum
  refine ⟨cTele a₀ y, ?_, hsum.symm⟩
  exact (cTele_subset a₀ y).trans (Finset.Ico_subset_Ico (by omega) (by omega))

private lemma Stretch.odd_sub_mem {a b m y : ℕ} (hs : Stretch a b) (ho : ¬ Even m)
    (hm1 : a + 2 * y ≤ m) (hm2 : m ≤ b) : eseq m - y ∈ cP a (m + 1) := by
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
    eseq m + y ∈ cP a (m + 1) := by
  set s := a + r
  set As := cS a s
  have hAr : r ≤ As := by
    have := cS_ge_two_mul (a := a) (by have := hs.ha; omega) (m := s) (by omega)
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
  have heq : As + ∑ i ∈ cTele a₀ k, eseq i = eseq m + y := by omega
  rwa [heq] at hadd

private lemma Stretch.odd_near_mem {a b : ℕ} (hs : Stretch a b) (r : ℕ)
    {m : ℕ} (hm1 : a + r + 2 * cS a (a + r) + 2 * r ≤ m) (hm2 : m ≤ b) (ho : ¬ Even m)
    {z : ℕ} (hzl : eseq m ≤ z + r) (hzr : z ≤ eseq m + r) : z ∈ cP a (m + 1) := by
  by_cases hle : z ≤ eseq m
  · have := hs.odd_sub_mem (m := m) (y := eseq m - z) ho (by omega) hm2
    rwa [show eseq m - (eseq m - z) = z by omega] at this
  · have := hs.odd_add_mem (r := r) (m := m) (y := z - eseq m) ho (by omega) (by omega) hm2
    rwa [show eseq m + (z - eseq m) = z by omega] at this

private lemma Stretch.near_mem {a b : ℕ} (hs : Stretch a b) (r : ℕ)
    {m : ℕ}
    (hm1 : a + max ((r + psum a) + 2 * cS a (a + (r + psum a)) + 2 * (r + psum a) + 1)
      (max (2 * r) (psum a + 1)) ≤ m)
    (hm2 : m ≤ b) {z : ℕ} (hzl : eseq m ≤ z + r) (hzr : z ≤ eseq m + r) :
    z ∈ cP a (m + 1) := by
  set c := psum a
  set r' := r + c
  by_cases he : Even m
  · by_cases hle : eseq m ≤ z
    · have := hs.even_add_mem (m := m) (y := z - eseq m) he (by omega) hm2
      rwa [show eseq m + (z - eseq m) = z by omega] at this
    · have hmb : m < b := by
        rcases eq_or_lt_of_le hm2 with rfl | hlt
        · exact absurd he hs.hb_odd
        · exact hlt
      have hrel := hs.psum_add_cS_even (m := m) (by omega) hmb he
      have hfm1 : c ≤ eseq (m - 1) := by
        have := eseq_lin (m - 1)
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

private lemma Stretch.gap_shrink_step {a b w x h z : ℕ} (hs : Stretch a b)
    (hh1 : a + 3 ≤ h) (hh2 : h < b)
    (hgap : HasGapUpTo a b (w + 1) x)
    (hz1 : eseq h + x + 2 ≤ z) (hz2 : z + w + 2 < eseq h + eseq (h - 2)) :
    ∃ q ∈ cP a (h + 1), z ≤ q ∧ q ≤ z + w := by
  have hpair : ∃ d : ℕ, eseq h ≤ d + 1 ∧ d ≤ eseq h ∧
      (∃ J₀ ⊆ Finset.Ico (h - 2) (h + 1), d = ∑ i ∈ J₀, eseq i) ∧
      (∃ J₁ ⊆ Finset.Ico (h - 2) (h + 1), d + 1 = ∑ i ∈ J₁, eseq i) := by
    have hJ_single : ({h} : Finset ℕ) ⊆ Finset.Ico (h - 2) (h + 1) := by
      intro i hi; simp only [Finset.mem_singleton] at hi; subst hi
      simp only [Finset.mem_Ico]; omega
    have hJ_pair : ({h - 2, h - 1} : Finset ℕ) ⊆ Finset.Ico (h - 2) (h + 1) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Ico]; omega
    have hsum_pair : ∑ i ∈ ({h - 2, h - 1} : Finset ℕ), eseq i = eseq (h - 2) + eseq (h - 1) := by
      rw [Finset.sum_pair (by omega)]
    by_cases he : Even (h - 2)
    · have hrec := hs.add_two_even (m := h - 2) (by omega) (by omega) he
      rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hrec
      refine ⟨eseq h, by omega, le_rfl, ⟨{h}, hJ_single, by simp⟩,
        ⟨{h - 2, h - 1}, hJ_pair, by rw [hsum_pair]; omega⟩⟩
    · have hrec := hs.add_two_odd (m := h - 2) (by omega) (by omega) he
      rw [show h - 2 + 2 = h by omega, show h - 2 + 1 = h - 1 by omega] at hrec
      refine ⟨eseq (h - 2) + eseq (h - 1), by omega, by omega,
        ⟨{h - 2, h - 1}, hJ_pair, hsum_pair.symm⟩,
        ⟨{h}, hJ_single, by simp; omega⟩⟩
  rcases hpair with ⟨d, hd1, hd2, ⟨J₀, hJ₀, hdJ₀⟩, ⟨J₁, hJ₁, hdJ₁⟩⟩
  set m := z - (d + 1)
  have hlt_b : eseq (h - 2) < eseq b := eseq_strictMono (by omega)
  rcases hgap m (by omega) (by omega) with ⟨p, hp, hmp, hpu⟩
  have hplt : p < eseq (h - 2) := by omega
  have hpP : p ∈ cP a (h - 2) := cP_mem_of_lt hp hplt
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
    HasGapUpTo a b w (eseq (a + hOff)) := by
  dsimp only
  set c := psum a
  set r := x + c + w + 10
  set r' := r + c
  set tOdd := r' + 2 * cS a (a + r') + 2 * r'
  set t1 := max (tOdd + 1) (max (2 * r) (c + 1))
  set hOff := max (max t1 6) (w + 14)
  set H := a + hOff
  intro n hn hnb
  have hHb : H < b := eseq_strictMono.lt_iff_lt.1 (by omega)
  have hex : ∃ k : ℕ, n < eseq (H + k) := ⟨b - H, by rwa [show H + (b - H) = b by omega]⟩
  classical
  let k := Nat.find hex
  have hk_spec : n < eseq (H + k) := Nat.find_spec hex
  have hk_le : k ≤ b - H := Nat.find_min' hex (by rwa [show H + (b - H) = b by omega])
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, add_zero] at hk_spec
    omega
  set h := H + (k - 1)
  have hH_le : H ≤ h := by omega
  have hhb : h < b := by omega
  have hfh_le : eseq h ≤ n := by
    change eseq (H + (k - 1)) ≤ n
    exact not_lt.1 (Nat.find_min hex (m := k - 1) (by omega))
  have hlt_fh1 : n < eseq (h + 1) := by
    rwa [show h + 1 = H + k by omega]
  have hcS_eq : cS a (a + (r + psum a)) = cS a (a + r') := rfl
  by_cases hc1 : n ≤ eseq h + r
  · have hmem : n ∈ cP a (h + 1) :=
      hs.near_mem r (m := h) (by omega) (by omega) (by omega) hc1
    exact ⟨n, cP_mono (by omega) hmem, le_rfl, by omega⟩
  · by_cases hc2 : eseq (h + 1) ≤ n + r
    · have hmem : n ∈ cP a (h + 2) :=
        hs.near_mem r (m := h + 1) (by omega) (by omega) hc2 (by omega)
      exact ⟨n, cP_mem_of_lt hmem hnb, le_rfl, by omega⟩
    · by_cases hc3 : n + w + 2 < eseq h + eseq (h - 2)
      · rcases hs.gap_shrink_step (by omega) hhb hgap (by omega) hc3 with ⟨q, hq, hnq, hqu⟩
        exact ⟨q, cP_mono (by omega) hq, hnq, hqu⟩
      · have hSb := hs.cS_succ_bounds (h := h) (by omega) hhb
        have hrec1 := hs.add_two (m := h - 1) (by omega) (by omega)
        rw [show h - 1 + 2 = h + 1 by omega, show h - 1 + 1 = h by omega] at hrec1
        have hrec2 := hs.add_two (m := h - 3) (by omega) (by omega)
        rw [show h - 3 + 2 = h - 1 by omega, show h - 3 + 1 = h - 2 by omega] at hrec2
        have hrec3 := hs.add_two (m := h - 4) (by omega) (by omega)
        rw [show h - 4 + 2 = h - 2 by omega, show h - 4 + 1 = h - 3 by omega] at hrec3
        have hfh4 : w + 8 ≤ eseq (h - 4) := by
          have := eseq_lin (h - 4)
          omega
        have hdiff : eseq (h + 1) + w + 5 ≤ eseq h + 2 * eseq (h - 2) := by
          split_ifs at hrec1 hrec2 hrec3 <;> omega
        set Sh := cS a (h + 1)
        set z := Sh - (n + w)
        have hz1 : eseq h + x + 2 ≤ z := by omega
        have hz2 : z + w + 2 < eseq h + eseq (h - 2) := by omega
        rcases hs.gap_shrink_step (by omega) hhb hgap hz1 hz2 with ⟨q, hq, hzq, hqu⟩
        have hqS : q ≤ Sh := by omega
        have hp_mem : Sh - q ∈ cP a (h + 1) := cP_compl hq
        exact ⟨Sh - q, cP_mono (by omega) hp_mem, by omega, by omega⟩

private lemma Stretch.descent_correct {a b : ℕ} (hs : Stretch a b)
    (w x : ℕ)
    (hbound : (descentRec (eseq a) (eseq (a + 1)) w x).1 < b - a)
    (hgap : HasGapUpTo a b w x) :
    HasGapUpTo a b 0 (descentRec (eseq a) (eseq (a + 1)) w x).2 := by
  induction w generalizing x with
  | zero => exact hgap
  | succ w ih =>
    have hc_eq : psum a = eseq (a + 1) - 1 := by
      have h1 := eseq_succ_of_graham (m := a) hs.ha (hs.hgraham a le_rfl (by have := hs.hlen; omega))
      rw [if_pos hs.ha_even] at h1
      omega
    set u := eseq a
    set v₀ := eseq (a + 1)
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
    have hx'_eq : x' = eseq (a + hOff) := (hs.eq_fibSeq hOff (by omega)).symm
    have hgap' : HasGapUpTo a b w x' := by
      rw [hx'_eq, hstep_eq]
      exact hs.lemma2 hgap
    exact ih x' hres_lt hgap'

/- Strong completeness of `eseq` -/

private lemma eseq_tail_complete (N : ℕ) : IsAddComplete (cTail N) := by
  rcases exists_block_end (max N 2) with ⟨c, hc_ge, hcm, hcr⟩
  let a := c + 1
  let u := eseq a
  let v₀ := eseq (a + 1)
  let L := stretchLen u v₀
  let b := a + L
  have hst_a : st a =
      ⟨(st c).next, (st c).psum + (st c).curr + 1, (st c).psum + (st c).curr,
        .graham, (st c).cyc + 1,
        stretchLen (st c).next ((st c).psum + (st c).curr + 1), 0⟩ := by
    rw [show a = c + 1 from rfl, st_succ, stepState, hcm, hcr]
  have ha_mode : (st a).mode = .graham := by rw [hst_a]
  have ha_rem : (st a).rem = L := by
    have hu : (st c).next = u := st_next_eq c
    have hv : (st c).psum + (st c).curr + 1 = v₀ := by
      rw [show v₀ = eseq (a + 1) from rfl, ← st_next_eq a, hst_a]
    rw [hst_a]; dsimp only; rw [hu, hv]
  have hc_odd : ¬ Even c := by
    have := (st_inv c).hpar
    simpa [hcr] using this
  have ha_even : Even a := by simp [a, Nat.even_add_one, hc_odd]
  have hs : Stretch a b := {
    ha := by omega
    ha_even := ha_even
    hb_odd := by
      have hLo : ¬ Even L := stretchLen_odd u v₀
      simp [b, Nat.even_add, ha_even, hLo]
    hlen := by have := stretchLen_ge u v₀; omega
    hgraham := fun m hm1 hm2 => by
      have hrm := (rem_add a (m - a) (by omega)).2.1
      rw [show a + (m - a) = m by omega, ha_mode] at hrm
      exact hrm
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
  have hbase : ∀ n, X ≤ n → n ≤ cS a b - X → n ∈ cP a b := by
    intro n hXn hnS
    by_cases hlt : n < eseq b
    · rcases hgap0 n hXn hlt with ⟨p, hp, hnp, hpn⟩
      have hpeq : p = n := by omega
      rwa [← hpeq]
    · have hSb := hs.cS_succ_bounds (h := b - 1) (by have := hs.hlen; omega) (by omega)
      rw [show b - 1 + 1 = b by omega] at hSb
      have hbm1_lt : eseq (b - 1) < eseq b := eseq_strictMono (by omega)
      set n' := cS a b - n
      have hn'_lt : n' < eseq b := by omega
      rcases hgap0 n' (by omega) hn'_lt with ⟨p, hp, hnp, hpn⟩
      have hpeq : p = n' := by omega
      rw [hpeq] at hp
      have hcomp := cP_compl hp
      rwa [show cS a b - n' = n by omega] at hcomp
  have hhc : psum a = v₀ - 1 := by
    have h1 := eseq_succ_of_graham (m := a) hs.ha (hs.hgraham a le_rfl (by have := hs.hlen; omega))
    rw [if_pos hs.ha_even] at h1
    omega
  have hXb : 2 * (2 * X + psum a) ≤ eseq (b - 1) := by
    have hL : L = 2 * max res.1 (2 * X + (v₀ - 1) + 10) + 1 := rfl
    have hlin := eseq_lin (b - 1)
    omega
  have hext : ∀ k n, X ≤ n → n ≤ cS a (b + k) - X → n ∈ cP a (b + k) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      intro n hXn hnS
      rw [show b + (k + 1) = (b + k) + 1 by omega] at hnS ⊢
      have hS_succ : cS a (b + k + 1) = cS a (b + k) + eseq (b + k) := cS_succ (by omega)
      by_cases hle : n ≤ cS a (b + k) - X
      · exact cP_mono (Nat.le_succ _) (ih n hXn hle)
      · have hsplit : psum a + cS a (b + k) = psum (b + k) :=
          Finset.sum_range_add_sum_Ico eseq (by omega)
        have hov : 2 * eseq (b + k) + eseq (b + k - 1) ≤ 2 * psum (b + k) + 2 :=
          eseq_overlap (by have := hs.ha; have := hs.hlen; omega)
        have hle_b : eseq (b - 1) ≤ eseq (b + k - 1) :=
          eseq_strictMono.monotone (by omega)
        have hsub_ge : X ≤ n - eseq (b + k) := by omega
        have hsub_le : n - eseq (b + k) ≤ cS a (b + k) - X := by omega
        have hmem := ih (n - eseq (b + k)) hsub_ge hsub_le
        have hadd := cP_add_disjoint (a := a) (m₁ := b + k) (m₂ := b + k + 1)
          (k₂ := eseq (b + k)) (by omega) (Nat.le_succ _) hmem (J := {b + k})
          (by simp) (by simp)
        rwa [show n - eseq (b + k) + eseq (b + k) = n by omega] at hadd
  have hcomp_a : IsAddComplete (cTail a) := by
    rw [IsAddComplete, Filter.eventually_atTop]
    refine ⟨X, fun n hn => ?_⟩
    have hS : n + X ≤ cS a (b + (n + X)) := by
      have := cS_ge_two_mul (a := a) (by have := hs.ha; omega) (m := b + (n + X)) (by omega)
      omega
    exact cP_subset_subsetSums (hext (n + X) n hn (by omega))
  have hsub : cTail a ⊆ cTail N := by
    rintro _ ⟨m, rfl⟩
    refine ⟨a - N + m, ?_⟩
    dsimp only
    congr 1
    omega
  exact hcomp_a.mono hsub

private lemma eseq_isAddStronglyCompleteNatSeq : IsAddStronglyCompleteNatSeq eseq :=
  fun N => eseq_tail_complete N

theorem erdos_346.variants.example : ∃ A : ℕ → ℕ, StrictMono A ∧ IsAddStronglyCompleteNatSeq A ∧
    (∀ B : Set ℕ, B ⊆ range A → B.Infinite → ¬ IsAddComplete (range A \ B)) ∧
    liminf (fun n => A (n + 1) / (A n : ℝ)) atTop = 1 ∧
    limsup (fun n => A (n + 1) / (A n : ENNReal)) atTop = ⊤ :=
  ⟨eseq, eseq_strictMono, eseq_isAddStronglyCompleteNatSeq,
    fun _ hB hB' => eseq_not_isAddComplete hB hB',
    eseq_liminf_eq_one, eseq_limsup_eq_top⟩

end OpenProofs.Erdos346
