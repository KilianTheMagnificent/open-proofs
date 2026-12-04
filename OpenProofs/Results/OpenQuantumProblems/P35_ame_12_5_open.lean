import FormalConjectures.OpenQuantumProblems.«35»

set_option maxHeartbeats 1200000

/-!
# `OpenQuantumProblem35.ame_12_5_open`

Upstream: `OpenQuantumProblem35.ame_12_5_open` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 898.
Proof idea: Realize the Bevins–Bidav (arXiv:2608.05781) Hermitian self-dual `[12, 6, 7]_{25}`
MDS stabilizer code as an explicit 12-qupent graph state over `GF(5)` with zero-diagonal
symmetric `12 × 12` adjacency matrix `Γ` (obtained by expanding `[I_6 | A_5]` in the trace-zero
basis `{1, 1 + 2α}` of `GF(25)` and applying a single local Fourier transform on party `0`).
Each basis string `w : Config 12 5` gets amplitude `ζ_5^{Q(w)} / 5^6`, where
`ζ_5 = exp(2πi / 5)` and `Q(w) = ∑_{i < j} Γ_{i, j} w_i w_j ∈ ZMod 5`. Normalization and
diagonal entries of every 6-party reduced density matrix are immediate (`5^6 / 5^12 = 1 / 5^6`).
For off-diagonal entries (`x ≠ y`), on-the-fly Gauss–Jordan inversion over `GF(5)` certified by
kernel `decide` across 32 blocks of 64 masks (`m < 2048`, popcount `6`) yields an inverse of
every `6 × 6` cross-cut block `Γ_{S, Sᶜ}`, guaranteeing a traced-out party `k` whose unit shift
multiplies the off-diagonal trace sum by `ζ_5^c ≠ 1`, forcing it to vanish.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

/- ### Arithmetic mod 5 and the symmetric `12 × 12` adjacency matrix `Γ` -/

private def a12_f5Add (a b : Fin 5) : Fin 5 :=
  ⟨(a.1 + b.1) % 5, Nat.mod_lt _ (by decide)⟩

private def a12_f5Sub (a b : Fin 5) : Fin 5 :=
  ⟨(a.1 + 5 - b.1) % 5, Nat.mod_lt _ (by decide)⟩

private lemma a12_f5Sub_add_one (a : Fin 5) : a12_f5Sub (a12_f5Add a 1) 1 = a := by
  revert a; decide

private lemma a12_f5Add_sub_one (a : Fin 5) : a12_f5Add (a12_f5Sub a 1) 1 = a := by
  revert a; decide

private lemma a12_natCast_f5Add_one (a : Fin 5) :
    ((a12_f5Add a 1).1 : ZMod 5) = (a.1 : ZMod 5) + 1 := by
  revert a; decide

private def a12_row12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Fin 5) (j : Fin 12) : Fin 5 :=
  match j.1 with
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5
  | 6 => c6 | 7 => c7 | 8 => c8 | 9 => c9 | 10 => c10 | _ => c11

private def a12_gammaRaw (i j : Fin 12) : Fin 5 :=
  match i.1 with
  | 0  => a12_row12 0 0 0 0 0 0 4 4 4 4 4 3 j
  | 1  => a12_row12 0 0 0 1 4 3 4 2 3 3 3 0 j
  | 2  => a12_row12 0 0 0 4 2 0 0 3 2 2 0 4 j
  | 3  => a12_row12 0 1 4 0 4 4 1 4 3 3 1 4 j
  | 4  => a12_row12 0 4 2 4 0 0 1 3 2 1 1 1 j
  | 5  => a12_row12 0 3 0 4 0 0 1 3 3 3 1 2 j
  | 6  => a12_row12 4 4 0 1 1 1 0 3 2 1 3 1 j
  | 7  => a12_row12 4 2 3 4 3 3 3 0 4 0 2 2 j
  | 8  => a12_row12 4 3 2 3 2 3 2 4 0 0 0 2 j
  | 9  => a12_row12 4 3 2 3 1 3 1 0 0 0 3 1 j
  | 10 => a12_row12 4 3 0 1 1 1 3 2 0 3 0 3 j
  | _  => a12_row12 3 0 4 4 1 2 1 2 2 1 3 0 j

private def a12_gammaZ5 (i j : Fin 12) : ZMod 5 :=
  ((a12_gammaRaw i j).1 : ZMod 5)

private lemma a12_gammaRaw_self (i : Fin 12) : a12_gammaRaw i i = 0 := by
  revert i; decide

private lemma a12_gammaRaw_symm (i j : Fin 12) : a12_gammaRaw i j = a12_gammaRaw j i := by
  revert i j; decide

private lemma a12_gammaZ5_self (i : Fin 12) : a12_gammaZ5 i i = 0 := by
  simp [a12_gammaZ5, a12_gammaRaw_self]

private lemma a12_gammaZ5_symm (i j : Fin 12) : a12_gammaZ5 i j = a12_gammaZ5 j i := by
  simp [a12_gammaZ5, a12_gammaRaw_symm]

/- ### Bitmask encoding and certified Gauss–Jordan inversion over `GF(5)` (zero recursive defs) -/

private def a12_maskRange (S : Fin 12 → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if h : i < 12 then (if S ⟨i, h⟩ then 2 ^ i else 0) else 0

private lemma a12_maskRange_succ (S : Fin 12 → Bool) (k : ℕ) :
    a12_maskRange S (k + 1) =
      a12_maskRange S k + (if h : k < 12 then (if S ⟨k, h⟩ then 2 ^ k else 0) else 0) := by
  simp only [a12_maskRange, Finset.sum_range_succ]

private lemma a12_maskRange_lt (S : Fin 12 → Bool) : ∀ k : ℕ, a12_maskRange S k < 2 ^ k := by
  intro k
  induction k with
  | zero => simp [a12_maskRange]
  | succ k ih =>
    rw [a12_maskRange_succ, pow_succ]
    have hterm : (if h : k < 12 then (if S ⟨k, h⟩ then 2 ^ k else 0) else 0) ≤ 2 ^ k := by
      split_ifs <;> omega
    omega

private lemma a12_maskRange_decomp (S : Fin 12 → Bool) (i : ℕ) (hi12 : i < 12) :
    ∀ k : ℕ, i < k →
      ∃ H : ℕ, a12_maskRange S k =
        a12_maskRange S i + (if S ⟨i, hi12⟩ then 2 ^ i else 0) + 2 ^ (i + 1) * H := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : k = i
    · subst heq
      refine ⟨0, ?_⟩
      rw [a12_maskRange_succ, dif_pos hi12, Nat.mul_zero, Nat.add_zero]
    · obtain ⟨H, hH⟩ := ih (by omega)
      have hge : i + 1 ≤ k := by omega
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hge
      refine ⟨H + (if h : k < 12 then (if S ⟨k, h⟩ then q else 0) else 0), ?_⟩
      rw [a12_maskRange_succ, hH, Nat.mul_add]
      by_cases hk12 : k < 12
      · simp only [dif_pos hk12]
        cases S ⟨k, hk12⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        · simp only [↓reduceIte, hq]; ring
      · simp only [dif_neg hk12, Nat.mul_zero, Nat.add_zero]

private def a12_bitAt12 (m : ℕ) (i : Fin 12) : Bool :=
  if i.1 < 11 then (m / 2 ^ i.1) % 2 == 1 else false

private lemma a12_bitAt12_maskRange (S : Fin 12 → Bool) (h11 : S 11 = false) (i : Fin 12) :
    a12_bitAt12 (a12_maskRange S 11) i = S i := by
  by_cases hi : i.1 < 11
  · simp only [a12_bitAt12, if_pos hi]
    obtain ⟨H, hH⟩ := a12_maskRange_decomp S i.1 i.isLt 11 hi
    have hlt : a12_maskRange S i.1 < 2 ^ i.1 := a12_maskRange_lt S i.1
    have hp : 0 < 2 ^ i.1 := by positivity
    have hSi : S ⟨i.1, i.isLt⟩ = S i := rfl
    rw [hH, hSi, pow_succ]
    cases hS : S i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (a12_maskRange S i.1 + 0 + 2 ^ i.1 * 2 * H) / 2 ^ i.1 = 2 * H := by
        rw [Nat.add_zero, show 2 ^ i.1 * 2 * H = 2 ^ i.1 * (2 * H) by ring,
          Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have h2 : (2 * H) % 2 = 0 := by omega
      rw [h1, h2]; rfl
    · simp only [↓reduceIte]
      have h1 : (a12_maskRange S i.1 + 2 ^ i.1 + 2 ^ i.1 * 2 * H) / 2 ^ i.1 = 1 + 2 * H := by
        rw [show a12_maskRange S i.1 + 2 ^ i.1 + 2 ^ i.1 * 2 * H =
            a12_maskRange S i.1 + 2 ^ i.1 * (1 + 2 * H) by ring,
          Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have h2 : (1 + 2 * H) % 2 = 1 := by omega
      rw [h1, h2]; rfl
  · have hi11 : i = 11 := Fin.ext (by have := i.isLt; omega)
    subst hi11
    simp [a12_bitAt12, h11]

private def a12_trueListNat (m : ℕ) : List (Fin 12) :=
  (List.finRange 12).filter fun i => a12_bitAt12 m i

private def a12_falseListNat (m : ℕ) : List (Fin 12) :=
  (List.finRange 12).filter fun i => !a12_bitAt12 m i

private def a12_subMatNat (ts fs : List (Fin 12)) : List (List ℕ) :=
  (List.finRange 6).map fun i =>
    (List.finRange 6).map fun j => (a12_gammaRaw (ts.getD i.1 0) (fs.getD j.1 0)).1

private def a12_inv5Nat (a : ℕ) : ℕ :=
  match a % 5 with
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

private def a12_scaleRow5 (c : ℕ) (r : List ℕ) : List ℕ :=
  r.map fun x => (c * x) % 5

private def a12_elimRow5 (f : ℕ) (piv r : List ℕ) : List ℕ :=
  List.zipWith (fun p x => (x + 5 - (f * p) % 5) % 5) piv r

private def a12_findPivot5 (col : ℕ) (rows : List (List ℕ)) :
    Option (List ℕ × List (List ℕ)) :=
  let res := rows.foldr (fun r (acc : Option (List ℕ) × List (List ℕ)) =>
    if r.getD col 0 % 5 != 0 then
      match acc.1 with
      | none => (some r, acc.2)
      | some p => (some r, p :: acc.2)
    else
      (acc.1, r :: acc.2)) (none, [])
  match res.1 with
  | none => none
  | some p => some (p, res.2)

private def a12_gaussStep5 (col : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  let done := rows.take col
  let rem := rows.drop col
  match a12_findPivot5 col rem with
  | none => rows
  | some (piv, rest) =>
      let p' := a12_scaleRow5 (a12_inv5Nat (piv.getD col 0)) piv
      let done' := done.map fun r => a12_elimRow5 (r.getD col 0) p' r
      let rest' := rest.map fun r => a12_elimRow5 (r.getD col 0) p' r
      done' ++ [p'] ++ rest'

private def a12_augRow6 (i : ℕ) (r : List ℕ) : List ℕ :=
  r ++ [if i == 0 then 1 else 0, if i == 1 then 1 else 0, if i == 2 then 1 else 0,
        if i == 3 then 1 else 0, if i == 4 then 1 else 0, if i == 5 then 1 else 0]

private def a12_gaussInv6Nat (M : List (List ℕ)) : List (List ℕ) :=
  let aug := (List.finRange 6).map fun i => a12_augRow6 i.1 (M.getD i.1 [])
  let r0 := a12_gaussStep5 0 aug
  let r1 := a12_gaussStep5 1 r0
  let r2 := a12_gaussStep5 2 r1
  let r3 := a12_gaussStep5 3 r2
  let r4 := a12_gaussStep5 4 r3
  let r5 := a12_gaussStep5 5 r4
  r5.map fun r => r.drop 6

private def a12_sum6Nat (f : Fin 6 → ℕ) : ℕ :=
  (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) % 5

private def a12_checkMulId6 (A B : List (List ℕ)) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      a12_sum6Nat (fun p => (A.getD i.1 []).getD p.1 0 * (B.getD p.1 []).getD j.1 0) ==
        if i == j then 1 else 0

private def a12_checkMaskNat (m : ℕ) : Bool :=
  let ts := a12_trueListNat m
  if ts.length == 6 then
    let fs := a12_falseListNat m
    let mat := a12_subMatNat ts fs
    let inv := a12_gaussInv6Nat mat
    a12_checkMulId6 mat inv && a12_checkMulId6 inv mat
  else true

private lemma a12_checkBlock_00 : ∀ b : Fin 64, a12_checkMaskNat (0 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_01 : ∀ b : Fin 64, a12_checkMaskNat (1 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_02 : ∀ b : Fin 64, a12_checkMaskNat (2 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_03 : ∀ b : Fin 64, a12_checkMaskNat (3 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_04 : ∀ b : Fin 64, a12_checkMaskNat (4 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_05 : ∀ b : Fin 64, a12_checkMaskNat (5 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_06 : ∀ b : Fin 64, a12_checkMaskNat (6 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_07 : ∀ b : Fin 64, a12_checkMaskNat (7 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_08 : ∀ b : Fin 64, a12_checkMaskNat (8 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_09 : ∀ b : Fin 64, a12_checkMaskNat (9 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_10 : ∀ b : Fin 64, a12_checkMaskNat (10 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_11 : ∀ b : Fin 64, a12_checkMaskNat (11 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_12 : ∀ b : Fin 64, a12_checkMaskNat (12 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_13 : ∀ b : Fin 64, a12_checkMaskNat (13 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_14 : ∀ b : Fin 64, a12_checkMaskNat (14 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_15 : ∀ b : Fin 64, a12_checkMaskNat (15 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_16 : ∀ b : Fin 64, a12_checkMaskNat (16 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_17 : ∀ b : Fin 64, a12_checkMaskNat (17 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_18 : ∀ b : Fin 64, a12_checkMaskNat (18 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_19 : ∀ b : Fin 64, a12_checkMaskNat (19 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_20 : ∀ b : Fin 64, a12_checkMaskNat (20 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_21 : ∀ b : Fin 64, a12_checkMaskNat (21 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_22 : ∀ b : Fin 64, a12_checkMaskNat (22 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_23 : ∀ b : Fin 64, a12_checkMaskNat (23 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_24 : ∀ b : Fin 64, a12_checkMaskNat (24 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_25 : ∀ b : Fin 64, a12_checkMaskNat (25 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_26 : ∀ b : Fin 64, a12_checkMaskNat (26 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_27 : ∀ b : Fin 64, a12_checkMaskNat (27 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_28 : ∀ b : Fin 64, a12_checkMaskNat (28 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_29 : ∀ b : Fin 64, a12_checkMaskNat (29 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_30 : ∀ b : Fin 64, a12_checkMaskNat (30 * 64 + b.1) = true := by decide
private lemma a12_checkBlock_31 : ∀ b : Fin 64, a12_checkMaskNat (31 * 64 + b.1) = true := by decide

private lemma a12_checkMaskNat_all (m : ℕ) (hm : m < 2048) : a12_checkMaskNat m = true := by
  have hq : m / 64 < 32 := by omega
  let r : Fin 64 := ⟨m % 64, by omega⟩
  have heq : m = (m / 64) * 64 + r.1 := by dsimp [r]; omega
  rw [heq]
  generalize hk : m / 64 = k at hq ⊢
  interval_cases k
  · exact a12_checkBlock_00 r
  · exact a12_checkBlock_01 r
  · exact a12_checkBlock_02 r
  · exact a12_checkBlock_03 r
  · exact a12_checkBlock_04 r
  · exact a12_checkBlock_05 r
  · exact a12_checkBlock_06 r
  · exact a12_checkBlock_07 r
  · exact a12_checkBlock_08 r
  · exact a12_checkBlock_09 r
  · exact a12_checkBlock_10 r
  · exact a12_checkBlock_11 r
  · exact a12_checkBlock_12 r
  · exact a12_checkBlock_13 r
  · exact a12_checkBlock_14 r
  · exact a12_checkBlock_15 r
  · exact a12_checkBlock_16 r
  · exact a12_checkBlock_17 r
  · exact a12_checkBlock_18 r
  · exact a12_checkBlock_19 r
  · exact a12_checkBlock_20 r
  · exact a12_checkBlock_21 r
  · exact a12_checkBlock_22 r
  · exact a12_checkBlock_23 r
  · exact a12_checkBlock_24 r
  · exact a12_checkBlock_25 r
  · exact a12_checkBlock_26 r
  · exact a12_checkBlock_27 r
  · exact a12_checkBlock_28 r
  · exact a12_checkBlock_29 r
  · exact a12_checkBlock_30 r
  · exact a12_checkBlock_31 r

private def a12_matEntry (M : List (List ℕ)) (i j : Fin 6) : ZMod 5 :=
  (((M.getD i.1 []).getD j.1 0 : ℕ) : ZMod 5)

private lemma a12_matEntry_subMatNat (ts fs : List (Fin 12)) (i j : Fin 6) :
    a12_matEntry (a12_subMatNat ts fs) i j = a12_gammaZ5 (ts.getD i.1 0) (fs.getD j.1 0) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma a12_checkMulId6_sound (A B : List (List ℕ)) (h : a12_checkMulId6 A B = true)
    (i j : Fin 6) :
    (∑ p : Fin 6, a12_matEntry A i p * a12_matEntry B p j) = if i = j then (1 : ZMod 5) else 0 := by
  simp only [a12_checkMulId6, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hij := h i j
  rw [Fin.sum_univ_six]
  have hcast :
      (((a12_sum6Nat fun p => (A.getD i.1 []).getD p.1 0 * (B.getD p.1 []).getD j.1 0) : ℕ) : ZMod 5) =
        (((if i = j then 1 else 0 : ℕ) : ZMod 5)) := congrArg Nat.cast hij
  have hmod : ∀ n : ℕ, ((n % 5 : ℕ) : ZMod 5) = (n : ZMod 5) := fun n => ZMod.natCast_mod n 5
  simp only [a12_sum6Nat, hmod, Nat.cast_add, Nat.cast_mul] at hcast
  by_cases heq : i = j
  · subst heq; simpa [a12_matEntry] using hcast
  · simpa [a12_matEntry, heq] using hcast

private lemma a12_sum_fin12_of_list6 (L : List (Fin 12)) (hlen : L.length = 6) (hnd : L.Nodup)
    (g : Fin 12 → ZMod 5) (hsupp : ∀ x : Fin 12, x ∉ L → g x = 0) :
    (∑ m : Fin 12, g m) = ∑ i : Fin 6, g (L.getD i.1 0) := by
  have h1 : (∑ m : Fin 12, g m) = ∑ m ∈ L.toFinset, g m := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    exact hsupp x (by simpa [List.mem_toFinset] using hx)
  rw [h1, List.sum_toFinset _ hnd]
  match L, hlen with
  | [a0, a1, a2, a3, a4, a5], _ =>
    rw [Fin.sum_univ_six]
    simp [List.getD]
    ring

private lemma a12_mem_list6_iff (L : List (Fin 12)) (hlen : L.length = 6) (x : Fin 12) :
    x ∈ L ↔ ∃ i : Fin 6, L.getD i.1 0 = x := by
  match L, hlen with
  | [a0, a1, a2, a3, a4, a5], _ =>
    constructor
    · intro hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [List.getD]

private lemma a12_filter_finRange12_length (P : Fin 12 → Bool) :
    ((List.finRange 12).filter P).length =
      (Finset.univ.filter fun x : Fin 12 => P x = true).card := by
  have hnd : ((List.finRange 12).filter P).Nodup := (List.nodup_finRange 12).filter P
  have hset : ((List.finRange 12).filter P).toFinset =
      Finset.univ.filter fun x : Fin 12 => P x = true := by
    ext x
    simp [List.mem_toFinset, List.mem_filter]
  rw [← hset, List.toFinset_card_of_nodup hnd]

private lemma a12_exists_nonzero_cut12 (S : Fin 12 → Bool)
    (hcard : (Finset.univ.filter (fun x : Fin 12 => S x = true)).card = 6)
    (d : Fin 12 → ZMod 5)
    (hd_supp : ∀ x : Fin 12, S x = false → d x = 0)
    (hd_ne : ∃ a₀ : Fin 12, S a₀ = true ∧ d a₀ ≠ 0) :
    ∃ k : Fin 12, S k = false ∧ (∑ m : Fin 12, a12_gammaZ5 k m * d m) ≠ 0 := by
  rcases hd_ne with ⟨a₀, ha₀, hda₀⟩
  by_contra h
  push Not at h
  cases h11 : S 11
  · let m : ℕ := a12_maskRange S 11
    have hm_lt : m < 2048 := by simpa using a12_maskRange_lt S 11
    have hbit : ∀ i : Fin 12, a12_bitAt12 m i = S i := a12_bitAt12_maskRange S h11
    have hts_eq : a12_trueListNat m = (List.finRange 12).filter S := by
      simp [a12_trueListNat, hbit]
    have hfs_eq : a12_falseListNat m = (List.finRange 12).filter (fun i => !S i) := by
      simp [a12_falseListNat, hbit]
    have hts_len : (a12_trueListNat m).length = 6 := by
      rw [hts_eq, a12_filter_finRange12_length, hcard]
    have hts_nd : (a12_trueListNat m).Nodup := by
      rw [hts_eq]; exact (List.nodup_finRange 12).filter _
    have hfs_len : (a12_falseListNat m).length = 6 := by
      rw [hfs_eq, a12_filter_finRange12_length]
      have hpart : (Finset.univ.filter fun x : Fin 12 => S x = true).card +
          (Finset.univ.filter fun x : Fin 12 => (!S x) = true).card = 12 := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _x : Fin 12, (1 : ℕ)
        · exact Finset.sum_congr rfl fun x _ => by cases S x <;> simp
        · simp
      omega
    have hchk := a12_checkMaskNat_all m hm_lt
    simp only [a12_checkMaskNat, hts_len, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    let B := a12_gaussInv6Nat (a12_subMatNat (a12_trueListNat m) (a12_falseListNat m))
    have hright : ∀ i j : Fin 6,
        (∑ p : Fin 6, a12_gammaZ5 ((a12_trueListNat m).getD i.1 0) ((a12_falseListNat m).getD p.1 0) *
          a12_matEntry B p j) = if i = j then (1 : ZMod 5) else 0 := by
      intro i j
      simpa [a12_matEntry_subMatNat] using a12_checkMulId6_sound _ _ hchk.1 i j
    have ha₀_mem : a₀ ∈ a12_trueListNat m := by
      rw [hts_eq, List.mem_filter]; exact ⟨List.mem_finRange a₀, ha₀⟩
    obtain ⟨i₀, hi₀⟩ := (a12_mem_list6_iff (a12_trueListNat m) hts_len a₀).mp ha₀_mem
    have hzero : (∑ p : Fin 6,
        (∑ m' : Fin 12, a12_gammaZ5 ((a12_falseListNat m).getD p.1 0) m' * d m') *
          a12_matEntry B p i₀) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hp_mem : (a12_falseListNat m).getD p.1 0 ∈ a12_falseListNat m :=
        (a12_mem_list6_iff (a12_falseListNat m) hfs_len _).mpr ⟨p, rfl⟩
      have hp_mem' : (a12_falseListNat m).getD p.1 0 ∈ (List.finRange 12).filter (fun i => !S i) :=
        hfs_eq ▸ hp_mem
      have hSp : S ((a12_falseListNat m).getD p.1 0) = false := by
        simpa using (List.mem_filter.mp hp_mem').2
      rw [h _ hSp, zero_mul]
    have heval : (∑ p : Fin 6,
        (∑ m' : Fin 12, a12_gammaZ5 ((a12_falseListNat m).getD p.1 0) m' * d m') *
          a12_matEntry B p i₀) = d a₀ := by
      have hinner : ∀ p : Fin 6,
          (∑ m' : Fin 12, a12_gammaZ5 ((a12_falseListNat m).getD p.1 0) m' * d m') =
            ∑ i : Fin 6, a12_gammaZ5 ((a12_falseListNat m).getD p.1 0) ((a12_trueListNat m).getD i.1 0) *
              d ((a12_trueListNat m).getD i.1 0) := by
        intro p
        refine a12_sum_fin12_of_list6 (a12_trueListNat m) hts_len hts_nd _ fun x hx => ?_
        have hSx : S x = false := by
          cases hS : S x
          · rfl
          · exfalso; apply hx; rw [hts_eq, List.mem_filter]; exact ⟨List.mem_finRange x, hS⟩
        rw [hd_supp x hSx, mul_zero]
      simp_rw [hinner, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin 6,
          (∑ p : Fin 6,
              a12_gammaZ5 ((a12_falseListNat m).getD p.1 0) ((a12_trueListNat m).getD i.1 0) *
                d ((a12_trueListNat m).getD i.1 0) * a12_matEntry B p i₀) =
            if i = i₀ then d ((a12_trueListNat m).getD i.1 0) else 0 := by
        intro i
        calc
          (∑ p : Fin 6,
              a12_gammaZ5 ((a12_falseListNat m).getD p.1 0) ((a12_trueListNat m).getD i.1 0) *
                d ((a12_trueListNat m).getD i.1 0) * a12_matEntry B p i₀)
              = d ((a12_trueListNat m).getD i.1 0) *
                  ∑ p : Fin 6, a12_gammaZ5 ((a12_trueListNat m).getD i.1 0)
                    ((a12_falseListNat m).getD p.1 0) * a12_matEntry B p i₀ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [a12_gammaZ5_symm]
                ring
          _ = d ((a12_trueListNat m).getD i.1 0) * (if i = i₀ then (1 : ZMod 5) else 0) := by
                rw [hright i i₀]
          _ = if i = i₀ then d ((a12_trueListNat m).getD i.1 0) else 0 := by
                split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hi₀]
    exact hda₀ (heval.symm.trans hzero)
  · let S' : Fin 12 → Bool := fun i => !S i
    have hS'11 : S' 11 = false := by simp [S', h11]
    let m : ℕ := a12_maskRange S' 11
    have hm_lt : m < 2048 := by simpa using a12_maskRange_lt S' 11
    have hbit : ∀ i : Fin 12, a12_bitAt12 m i = S' i := a12_bitAt12_maskRange S' hS'11
    have hts_eq : a12_trueListNat m = (List.finRange 12).filter (fun i => !S i) := by
      simp [a12_trueListNat, hbit, S']
    have hfs_eq : a12_falseListNat m = (List.finRange 12).filter S := by
      simp [a12_falseListNat, hbit, S']
    have hfs_len : (a12_falseListNat m).length = 6 := by
      rw [hfs_eq, a12_filter_finRange12_length, hcard]
    have hfs_nd : (a12_falseListNat m).Nodup := by
      rw [hfs_eq]; exact (List.nodup_finRange 12).filter _
    have hts_len : (a12_trueListNat m).length = 6 := by
      rw [hts_eq, a12_filter_finRange12_length]
      have hpart : (Finset.univ.filter fun x : Fin 12 => S x = true).card +
          (Finset.univ.filter fun x : Fin 12 => (!S x) = true).card = 12 := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _x : Fin 12, (1 : ℕ)
        · exact Finset.sum_congr rfl fun x _ => by cases S x <;> simp
        · simp
      omega
    have hchk := a12_checkMaskNat_all m hm_lt
    simp only [a12_checkMaskNat, hts_len, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    let B := a12_gaussInv6Nat (a12_subMatNat (a12_trueListNat m) (a12_falseListNat m))
    have hleft : ∀ i j : Fin 6,
        (∑ p : Fin 6, a12_matEntry B i p *
          a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) ((a12_falseListNat m).getD j.1 0)) =
          if i = j then (1 : ZMod 5) else 0 := by
      intro i j
      simpa [a12_matEntry_subMatNat] using a12_checkMulId6_sound _ _ hchk.2 i j
    have ha₀_mem : a₀ ∈ a12_falseListNat m := by
      rw [hfs_eq, List.mem_filter]; exact ⟨List.mem_finRange a₀, ha₀⟩
    obtain ⟨i₀, hi₀⟩ := (a12_mem_list6_iff (a12_falseListNat m) hfs_len a₀).mp ha₀_mem
    have hzero : (∑ p : Fin 6,
        a12_matEntry B i₀ p *
          (∑ m' : Fin 12, a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) m' * d m')) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hp_mem : (a12_trueListNat m).getD p.1 0 ∈ a12_trueListNat m :=
        (a12_mem_list6_iff (a12_trueListNat m) hts_len _).mpr ⟨p, rfl⟩
      have hp_mem' : (a12_trueListNat m).getD p.1 0 ∈ (List.finRange 12).filter (fun i => !S i) :=
        hts_eq ▸ hp_mem
      have hSp : S ((a12_trueListNat m).getD p.1 0) = false := by
        simpa using (List.mem_filter.mp hp_mem').2
      rw [h _ hSp, mul_zero]
    have heval : (∑ p : Fin 6,
        a12_matEntry B i₀ p *
          (∑ m' : Fin 12, a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) m' * d m')) = d a₀ := by
      have hinner : ∀ p : Fin 6,
          (∑ m' : Fin 12, a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) m' * d m') =
            ∑ j : Fin 6, a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) ((a12_falseListNat m).getD j.1 0) *
              d ((a12_falseListNat m).getD j.1 0) := by
        intro p
        refine a12_sum_fin12_of_list6 (a12_falseListNat m) hfs_len hfs_nd _ fun x hx => ?_
        have hSx : S x = false := by
          cases hS : S x
          · rfl
          · exfalso; apply hx; rw [hfs_eq, List.mem_filter]; exact ⟨List.mem_finRange x, hS⟩
        rw [hd_supp x hSx, mul_zero]
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin 6,
          (∑ p : Fin 6,
              a12_matEntry B i₀ p *
                (a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) ((a12_falseListNat m).getD j.1 0) *
                  d ((a12_falseListNat m).getD j.1 0))) =
            if i₀ = j then d ((a12_falseListNat m).getD j.1 0) else 0 := by
        intro j
        calc
          (∑ p : Fin 6,
              a12_matEntry B i₀ p *
                (a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) ((a12_falseListNat m).getD j.1 0) *
                  d ((a12_falseListNat m).getD j.1 0)))
              = d ((a12_falseListNat m).getD j.1 0) *
                  ∑ p : Fin 6, a12_matEntry B i₀ p *
                    a12_gammaZ5 ((a12_trueListNat m).getD p.1 0) ((a12_falseListNat m).getD j.1 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => by ring
          _ = d ((a12_falseListNat m).getD j.1 0) * (if i₀ = j then (1 : ZMod 5) else 0) := by
                rw [hleft i₀ j]
          _ = if i₀ = j then d ((a12_falseListNat m).getD j.1 0) else 0 := by
                split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hi₀]
    exact hda₀ (heval.symm.trans hzero)

/- ### Additive character `a12_char5` and 12-qupent graph state -/

private noncomputable def a12_ζ5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma a12_ζ5_pow_five : a12_ζ5 ^ 5 = 1 := by
  rw [a12_ζ5, ← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma a12_norm_ζ5 : ‖a12_ζ5‖ = 1 := by
  have h : 2 * Real.pi * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [a12_ζ5, h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 5)

private noncomputable def a12_char5 (p : ZMod 5) : ℂ :=
  a12_ζ5 ^ p.val

private lemma a12_char5_zero : a12_char5 0 = 1 := by
  simp [a12_char5]

private lemma a12_char5_add (p q : ZMod 5) : a12_char5 (p + q) = a12_char5 p * a12_char5 q := by
  symm
  calc
    a12_char5 p * a12_char5 q = a12_ζ5 ^ (p.val + q.val) := (pow_add a12_ζ5 p.val q.val).symm
    _ = a12_ζ5 ^ (5 * ((p.val + q.val) / 5) + (p.val + q.val) % 5) := by
          rw [Nat.div_add_mod]
    _ = (a12_ζ5 ^ 5) ^ ((p.val + q.val) / 5) * a12_ζ5 ^ ((p.val + q.val) % 5) := by
          rw [pow_add, pow_mul]
    _ = a12_char5 (p + q) := by
          rw [a12_ζ5_pow_five, one_pow, one_mul, a12_char5, ZMod.val_add]

private lemma a12_norm_char5 (p : ZMod 5) : ‖a12_char5 p‖ = 1 := by
  rw [a12_char5, norm_pow, a12_norm_ζ5, one_pow]

private lemma a12_char5_mul_star_self (p : ZMod 5) : a12_char5 p * star (a12_char5 p) = 1 := by
  simpa [RCLike.star_def, a12_norm_char5] using (RCLike.mul_conj (a12_char5 p))

private lemma a12_star_char5 (p : ZMod 5) : star (a12_char5 p) = a12_char5 (-p) := by
  have h1 : a12_char5 p * star (a12_char5 p) = 1 := a12_char5_mul_star_self p
  have h2 : a12_char5 (-p) * a12_char5 p = 1 := by
    rw [← a12_char5_add, neg_add_cancel, a12_char5_zero]
  linear_combination a12_char5 (-p) * h1 - star (a12_char5 p) * h2

private lemma a12_char5_ne_one {p : ZMod 5} (hp : p ≠ 0) : a12_char5 p ≠ 1 := by
  intro heq
  have hval_pos : 0 < p.val := Nat.pos_of_ne_zero fun h0 => hp (by
    rw [← ZMod.natCast_zmod_val p, h0]; rfl)
  have hval_lt : p.val < 5 := p.val_lt
  rw [a12_char5, a12_ζ5, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi0) Complex.I_ne_zero
  have hmul : (((p.val : ℂ) / 5) - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination hn
  have hsub : (p.val : ℂ) / 5 - (n : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hpi
  have hC : (p.val : ℂ) = (5 : ℂ) * (n : ℂ) := by
    have h5 : (5 : ℂ) ≠ 0 := by norm_num
    field_simp at hsub
    linear_combination hsub
  have hreal : (p.val : ℝ) = (5 : ℝ) * (n : ℝ) := by exact_mod_cast hC
  have hint : (p.val : ℤ) = 5 * n := by exact_mod_cast hreal
  omega

private def a12_phaseTerm12 (w : Config 12 5) (i j : Fin 12) : ZMod 5 :=
  a12_gammaZ5 i j * ((w i).1 : ZMod 5) * ((w j).1 : ZMod 5)

private def a12_graphPhase12 (w : Config 12 5) : ZMod 5 :=
  ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j), a12_phaseTerm12 w i j

private noncomputable def a12_graphState12 : StateVector 12 5 :=
  mkStateVector fun w => a12_char5 (a12_graphPhase12 w) * (1 / 15625 : ℂ)

private lemma a12_graphState12_apply (w : Config 12 5) :
    a12_graphState12 w = a12_char5 (a12_graphPhase12 w) * (1 / 15625 : ℂ) := rfl

private def a12_shiftAt12 (k : Fin 12) (w : Config 12 5) : Config 12 5 :=
  Function.update w k (a12_f5Add (w k) 1)

private lemma a12_graphPhase12_shiftAt (k : Fin 12) (w : Config 12 5) :
    a12_graphPhase12 (a12_shiftAt12 k w) =
      a12_graphPhase12 w + ∑ m : Fin 12, a12_gammaZ5 k m * ((w m).1 : ZMod 5) := by
  have hdiff :
      a12_graphPhase12 (a12_shiftAt12 k w) - a12_graphPhase12 w =
        ∑ m : Fin 12, a12_gammaZ5 k m * ((w m).1 : ZMod 5) := by
    let lin : Fin 12 → ZMod 5 := fun m => a12_gammaZ5 k m * ((w m).1 : ZMod 5)
    have hlin_k : lin k = 0 := by simp [lin, a12_gammaZ5_self]
    have hterm : ∀ i j : Fin 12, i < j →
        a12_phaseTerm12 (a12_shiftAt12 k w) i j - a12_phaseTerm12 w i j =
          if i = k then lin j else if j = k then lin i else 0 := by
      intro i j hij
      unfold a12_phaseTerm12
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := ne_of_gt hij
        simp only [a12_shiftAt12, Function.update_self, Function.update_of_ne hjk,
          a12_natCast_f5Add_one, ↓reduceIte, lin]
        ring
      · by_cases hjk : j = k
        · subst hjk
          simp only [a12_shiftAt12, Function.update_self, Function.update_of_ne hik,
            a12_natCast_f5Add_one, if_neg hik, ↓reduceIte, lin]
          rw [a12_gammaZ5_symm i j]
          ring
        · simp [a12_shiftAt12, hik, hjk]
    have hcomb :
        a12_graphPhase12 (a12_shiftAt12 k w) - a12_graphPhase12 w =
          ∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j),
            (if i = k then lin j else if j = k then lin i else 0) := by
      unfold a12_graphPhase12
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact hterm i j (Finset.mem_filter.mp hj).2
    rw [hcomb]
    have hsplit :
        (∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j),
          (if i = k then lin j else if j = k then lin i else 0)) =
          (∑ m : Fin 12, if k < m then lin m else 0) +
            (∑ m : Fin 12, if m < k then lin m else 0) := by
      have houter :
          (∑ i : Fin 12, ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j),
            (if i = k then lin j else if j = k then lin i else 0)) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => k < j), lin j) +
              (∑ i ∈ Finset.univ.erase k,
                ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j),
                  if j = k then lin i else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          refine Finset.sum_congr rfl fun j _ => by simp [hik]
      rw [houter]
      congr 1
      · rw [Finset.sum_filter]
      · calc
          (∑ i ∈ Finset.univ.erase k,
            ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => i < j),
              if j = k then lin i else 0)
              = ∑ i ∈ Finset.univ.erase k, if i < k then lin i else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_ite_eq']
                by_cases hik : i < k <;> simp [hik]
          _ = ∑ i : Fin 12, if i < k then lin i else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                simp
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ↓reduceIte, zero_add, add_zero, lin]
    · simp only [lt_irrefl, ↓reduceIte, add_zero, a12_gammaZ5_self, zero_mul]
    · have hnot : ¬ m < k := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ↓reduceIte, zero_add, add_zero, lin]
  linear_combination hdiff

private def a12_shiftConfig6_5 (j : Fin 6) : Equiv.Perm (Config 6 5) where
  toFun z := Function.update z j (a12_f5Add (z j) 1)
  invFun z := Function.update z j (a12_f5Sub (z j) 1)
  left_inv z := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [a12_f5Sub_add_one]
    · simp [hi]
  right_inv z := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [a12_f5Add_sub_one]
    · simp [hi]

private lemma a12_permuteConfig_combineFirst_shiftConfig6_5
    (π : Equiv.Perm (Fin 12)) (x : Config 6 5) (z : Config 6 5)
    (k : Fin 12) (hk : ¬ (π k).1 < 6) :
    let j : Fin 6 := ⟨(π k).1 - 6, by omega⟩
    permuteConfig π (combineFirst (n := 12) (d := 5) 6 (by decide) x (a12_shiftConfig6_5 j z)) =
      a12_shiftAt12 k (permuteConfig π (combineFirst (n := 12) (d := 5) 6 (by decide) x z)) := by
  intro j
  funext i
  by_cases hik : i = k
  · subst hik
    simp [permuteConfig, combineFirst, a12_shiftAt12, a12_shiftConfig6_5, hk, j]
  · have hpi_ne : π i ≠ π k := fun h => hik (π.injective h)
    by_cases hlt : (π i).1 < 6
    · simp [permuteConfig, combineFirst, a12_shiftAt12, hik, hlt]
    · have hj_ne : (⟨(π i).1 - 6, by omega⟩ : Fin 6) ≠ j := by
        intro hEq
        have hval : (π i).1 - 6 = (π k).1 - 6 := congrArg Fin.val hEq
        exact hpi_ne (Fin.ext (by omega))
      simp [permuteConfig, combineFirst, a12_shiftAt12, a12_shiftConfig6_5, hik, hlt, hj_ne]

private lemma a12_graphState12_isNormalized : IsNormalized a12_graphState12 := by
  have hnorm_sq : ‖a12_graphState12‖ ^ 2 = 1 := by
    calc
      ‖a12_graphState12‖ ^ 2 = ∑ w : Config 12 5, ‖a12_graphState12 w‖ ^ 2 := by
        simpa using (EuclideanSpace.norm_sq_eq a12_graphState12)
      _ = ∑ _w : Config 12 5, ((1 / 15625 : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [a12_graphState12_apply, norm_mul, a12_norm_char5, one_mul]
        norm_num
      _ = (Fintype.card (Config 12 5) : ℝ) * ((1 / 15625 : ℝ) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
        rw [card_config]
        norm_num
  exact (isNormalized_iff_norm_sq_eq_one a12_graphState12).2 hnorm_sq

private lemma a12_graphState12_offdiag_zero
    (π : Equiv.Perm (Fin 12)) {x y : Config 6 5} (hxy : x ≠ y) :
    (∑ z : Config 6 5,
      a12_char5 (a12_graphPhase12 (permuteConfig π
        (combineFirst (n := 12) (d := 5) 6 (by decide) x z))) *
        star (a12_char5 (a12_graphPhase12 (permuteConfig π
          (combineFirst (n := 12) (d := 5) 6 (by decide) y z))))) = 0 := by
  let S : Fin 12 → Bool := fun i => decide ((π i).1 < 6)
  have hcard : (Finset.univ.filter (fun i : Fin 12 => S i = true)).card = 6 := by
    have hbij :
        (Finset.univ.filter (fun i : Fin 12 => S i = true)).card =
          (Finset.univ.filter (fun j : Fin 12 => decide (j.1 < 6) = true)).card := by
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact π.injective h
      · intro j hj
        refine ⟨π.symm j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
        simpa using hj
    rw [hbij]
    decide
  let d : Fin 12 → ZMod 5 := fun i =>
    if h : (π i).1 < 6 then
      ((x ⟨(π i).1, h⟩).1 : ZMod 5) - ((y ⟨(π i).1, h⟩).1 : ZMod 5)
    else 0
  have hd_supp : ∀ i : Fin 12, S i = false → d i = 0 := by
    intro i hi
    have hnot : ¬ (π i).1 < 6 := by simpa [S] using hi
    simp [d, hnot]
  have hd_ne : ∃ a₀ : Fin 12, S a₀ = true ∧ d a₀ ≠ 0 := by
    have hex : ∃ p : Fin 6, x p ≠ y p := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨p, hp⟩
    let a₀ : Fin 12 := π.symm ⟨p.1, by omega⟩
    have hpa₀ : π a₀ = ⟨p.1, by omega⟩ := by simp [a₀]
    have hlt : (π a₀).1 < 6 := by rw [hpa₀]; exact p.2
    refine ⟨a₀, by simp [S, hlt], ?_⟩
    have hda₀ : d a₀ = ((x p).1 : ZMod 5) - ((y p).1 : ZMod 5) := by
      simp only [d, dif_pos hlt]
      have hidx : (⟨(π a₀).1, hlt⟩ : Fin 6) = p := Fin.ext (by simp [hpa₀])
      rw [hidx]
    rw [hda₀]
    intro hzero
    have heq : ((x p).1 : ZMod 5) = ((y p).1 : ZMod 5) := sub_eq_zero.mp hzero
    have hval : (x p).1 = (y p).1 := by
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (x p).isLt, ZMod.val_natCast_of_lt (y p).isLt] at h1
      exact h1
    exact hp (Fin.ext hval)
  rcases a12_exists_nonzero_cut12 S hcard d hd_supp hd_ne with ⟨k, hkS, hc_ne⟩
  have hk_not : ¬ (π k).1 < 6 := by simpa [S] using hkS
  let j : Fin 6 := ⟨(π k).1 - 6, by omega⟩
  let c : ZMod 5 := ∑ m : Fin 12, a12_gammaZ5 k m * d m
  let w1 : Config 6 5 → Config 12 5 :=
    fun z => permuteConfig π (combineFirst (n := 12) (d := 5) 6 (by decide) x z)
  let w2 : Config 6 5 → Config 12 5 :=
    fun z => permuteConfig π (combineFirst (n := 12) (d := 5) 6 (by decide) y z)
  have hcoord : ∀ (z : Config 6 5) (m : Fin 12),
      ((w1 z m).1 : ZMod 5) - ((w2 z m).1 : ZMod 5) = d m := by
    intro z m
    by_cases hlt : (π m).1 < 6
    · simp [w1, w2, d, permuteConfig, combineFirst, hlt]
    · have heq : w1 z m = w2 z m := by simp [w1, w2, permuteConfig, combineFirst, hlt]
      simp [heq, d, hlt]
  let f : Config 6 5 → ℂ := fun z =>
    a12_char5 (a12_graphPhase12 (w1 z)) * star (a12_char5 (a12_graphPhase12 (w2 z)))
  have hshift : ∀ z : Config 6 5, f (a12_shiftConfig6_5 j z) = a12_char5 c * f z := by
    intro z
    have hf1 : w1 (a12_shiftConfig6_5 j z) = a12_shiftAt12 k (w1 z) :=
      a12_permuteConfig_combineFirst_shiftConfig6_5 π x z k hk_not
    have hf2 : w2 (a12_shiftConfig6_5 j z) = a12_shiftAt12 k (w2 z) :=
      a12_permuteConfig_combineFirst_shiftConfig6_5 π y z k hk_not
    have hphase :
        a12_graphPhase12 (w1 (a12_shiftConfig6_5 j z)) -
          a12_graphPhase12 (w2 (a12_shiftConfig6_5 j z)) =
          c + (a12_graphPhase12 (w1 z) - a12_graphPhase12 (w2 z)) := by
      rw [hf1, hf2, a12_graphPhase12_shiftAt, a12_graphPhase12_shiftAt]
      have hsub :
          (∑ m : Fin 12, a12_gammaZ5 k m * ((w1 z m).1 : ZMod 5)) -
            (∑ m : Fin 12, a12_gammaZ5 k m * ((w2 z m).1 : ZMod 5)) = c := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_sub, hcoord z m]
      linear_combination hsub
    dsimp only [f]
    rw [a12_star_char5, a12_star_char5, ← a12_char5_add, ← a12_char5_add, ← a12_char5_add]
    congr 1
    linear_combination hphase
  have hsum : (∑ z : Config 6 5, f z) = a12_char5 c * (∑ z : Config 6 5, f z) := by
    calc
      ∑ z : Config 6 5, f z = ∑ z : Config 6 5, f (a12_shiftConfig6_5 j z) :=
        (Equiv.sum_comp (a12_shiftConfig6_5 j) f).symm
      _ = ∑ z : Config 6 5, a12_char5 c * f z := Finset.sum_congr rfl fun z _ => hshift z
      _ = a12_char5 c * ∑ z : Config 6 5, f z := (Finset.mul_sum _ _ _).symm
  have hfac : (1 - a12_char5 c) * (∑ z : Config 6 5, f z) = 0 := by linear_combination hsum
  have hne : (1 : ℂ) - a12_char5 c ≠ 0 := sub_ne_zero.mpr (a12_char5_ne_one hc_ne).symm
  exact (mul_eq_zero.mp hfac).resolve_left hne

private lemma a12_graphState12_hasMaximallyMixed (π : Equiv.Perm (Fin 12)) :
    HasMaximallyMixedFirstReduction (n := 12) (d := 5) (12 / 2) (Nat.div_le_self 12 2)
      (permuteState π a12_graphState12) := by
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [reducedDensityFirst, maximallyMixed_apply]
  have hterm : ∀ z : Config 6 5,
      permuteState π a12_graphState12 (combineFirst (n := 12) (d := 5) 6 (by decide) x z) *
        star (permuteState π a12_graphState12
          (combineFirst (n := 12) (d := 5) 6 (by decide) y z)) =
      (1 / 244140625 : ℂ) *
        (a12_char5 (a12_graphPhase12 (permuteConfig π
          (combineFirst (n := 12) (d := 5) 6 (by decide) x z))) *
         star (a12_char5 (a12_graphPhase12 (permuteConfig π
          (combineFirst (n := 12) (d := 5) 6 (by decide) y z))))) := by
    intro z
    rw [permuteState_apply, permuteState_apply, a12_graphState12_apply, a12_graphState12_apply]
    generalize a12_char5 (a12_graphPhase12 (permuteConfig π
      (combineFirst (n := 12) (d := 5) 6 (by decide) x z))) = u
    generalize a12_char5 (a12_graphPhase12 (permuteConfig π
      (combineFirst (n := 12) (d := 5) 6 (by decide) y z))) = v
    have hconst : (1 / 15625 : ℂ) * star (1 / 15625 : ℂ) = (1 / 244140625 : ℂ) := by norm_num
    rw [star_mul', ← hconst]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hxy : x = y
  · subst hxy
    have hsum :
        (∑ z : Config 6 5,
          a12_char5 (a12_graphPhase12 (permuteConfig π
            (combineFirst (n := 12) (d := 5) 6 (by decide) x z))) *
          star (a12_char5 (a12_graphPhase12 (permuteConfig π
            (combineFirst (n := 12) (d := 5) 6 (by decide) x z))))) = 15625 := by
      calc
        _ = ∑ _z : Config 6 5, (1 : ℂ) :=
              Finset.sum_congr rfl fun z _ => a12_char5_mul_star_self _
        _ = (Fintype.card (Config 6 5) : ℂ) := by simp [Finset.sum_const]
        _ = 15625 := by rw [card_config]; norm_num
    rw [hsum, if_pos rfl, card_config]
    norm_num
  · rw [a12_graphState12_offdiag_zero π hxy, mul_zero, if_neg hxy]

theorem ame_12_5_open :
    ExistsAME 12 5 :=
  ⟨a12_graphState12, a12_graphState12_isNormalized, a12_graphState12_hasMaximallyMixed⟩

end OpenProofs.OpenQuantumProblem35
