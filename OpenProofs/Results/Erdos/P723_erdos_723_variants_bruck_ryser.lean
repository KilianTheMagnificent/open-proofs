import FormalConjectures.ErdosProblems.«723»
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares

/-!
# `Erdos723.erdos_723.variants.bruck_ryser`

Upstream: `Erdos723.erdos_723.variants.bruck_ryser` (category research solved), `FormalConjectures/ErdosProblems/723.lean` line 72.
Proof idea: The Bruck–Ryser theorem (1949). Let `N = n^2 + n + 1` be the number of points and lines
of the projective plane of order `n`, and let `A` be its `N × N` incidence matrix over `ℚ`. Since
every point lies on `n + 1` lines and every two distinct points determine a unique line,
`Aᵀ A = n I + J`, giving the quadratic identity `∑ i, (A x)_i^2 = n ∑ x_j^2 + (∑ x_j)^2`.
Because `n ≡ 1` or `2 (mod 4)`, `N + 1 = 4m` is divisible by `4`. Adding `n x_N^2` to both sides
and applying the `4 × 4` Euler quaternion orthogonal matrix (from `Nat.sum_four_squares n`) to
each of the `m` blocks of `4` coordinates yields an invertible change of variables `y = T x` with
`∑_{i<N} z_i(y)^2 + n u(y)^2 = ∑_{j<N} y_j^2 + y_N^2 + w(y)^2`. By induction on leading principal
minors, there exist signs `ε_i ∈ {±1}` making the `N × N` block `M - diag(ε)` invertible; setting
`y_N = 1` and solving `(M - diag(ε)) y_lead = -b` forces `z_i(y)^2 = y_i^2` for all `i < N`,
canceling the `N` squares to leave `n u(y)^2 = 1 + w(y)^2 > 0`. Clearing denominators and applying
`Nat.eq_sq_add_sq_iff` yields `n = a^2 + b^2` in `ℕ`.
-/

open Configuration
open scoped Matrix
open Erdos723

namespace OpenProofs.Erdos723

private def eulerMat (c0 c1 c2 c3 : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![ c0, -c1, -c2, -c3;
      c1,  c0, -c3,  c2;
      c2,  c3,  c0, -c1;
      c3, -c2,  c1,  c0]

private lemma eulerMat_transpose_mul (c0 c1 c2 c3 : ℚ) :
    (eulerMat c0 c1 c2 c3)ᵀ * eulerMat c0 c1 c2 c3 =
      (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
    ring

private lemma eulerMat_mul_transpose (c0 c1 c2 c3 : ℚ) :
    eulerMat c0 c1 c2 c3 * (eulerMat c0 c1 c2 c3)ᵀ =
      (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
    ring

private lemma dotProduct_mulVec_self {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℚ) :
    (∑ i : Fin m, (B.mulVec x i) ^ 2) = dotProduct x ((Bᵀ * B).mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma det_updateRow_last_single {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ) :
    (B.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).det =
      (B.submatrix Fin.castSucc Fin.castSucc).det := by
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    B.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)
  have hcast : ∀ a : Fin k, e (Sum.inl a) = Fin.castSucc a :=
    fun a => Fin.ext (by simp [e, finSumFinEquiv_apply_left])
  have hlast : ∀ a : Fin 1, e (Sum.inr a) = Fin.last k :=
    fun a => Fin.ext (by simp [e, finSumFinEquiv_apply_right, Fin.eq_zero a])
  have hre : M'.reindex e.symm e.symm =
      Matrix.fromBlocks (B.submatrix Fin.castSucc Fin.castSucc)
        (Matrix.of fun i (_ : Fin 1) => B (Fin.castSucc i) (Fin.last k))
        0 (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, M', hcast]
      rw [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, M', hcast, hlast]
      rw [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M', hcast, hlast]
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne]
    · have hij : i = j := Subsingleton.elim i j
      subst hij
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, M', hlast]
      rw [Matrix.updateRow_self, Pi.single_eq_same]
  rw [← Matrix.det_reindex_self e.symm M', hre, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

private lemma exists_sign_det_sub_diagonal_ne_zero :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℚ),
      ∃ ε : Fin k → ℚ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (M - Matrix.diagonal ε).det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro M
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  | succ k ih =>
    intro M
    let M₀ : Matrix (Fin k) (Fin k) ℚ := M.submatrix Fin.castSucc Fin.castSucc
    obtain ⟨ε₀, hε₀_sign, hε₀_det⟩ := ih M₀
    let ε_of (t : ℚ) : Fin (k + 1) → ℚ := Fin.snoc ε₀ t
    let B (t : ℚ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := M - Matrix.diagonal (ε_of t)
    have hB_sub : (B 0).submatrix Fin.castSucc Fin.castSucc = M₀ - Matrix.diagonal ε₀ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [B, M₀, ε_of, Fin.snoc_castSucc]
      · simp [B, M₀, hij, Fin.castSucc_inj]
    have hB_upd : ∀ t : ℚ,
        B t = (B 0).updateRow (Fin.last k)
          ((B 0) (Fin.last k) + (-t) • Pi.single (Fin.last k) 1) := by
      intro t
      ext i j
      by_cases hi : i = Fin.last k
      · subst hi
        rw [Matrix.updateRow_self]
        by_cases hj : j = Fin.last k
        · subst hj
          simp [B, ε_of, Fin.snoc_last]
          ring
        · simp [B, hj, Ne.symm hj, Pi.single_eq_of_ne hj]
      · rw [Matrix.updateRow_ne hi]
        by_cases hij : i = j
        · subst hij
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          simp [B, ε_of, Fin.snoc_castSucc]
        · simp [B, hij]
    have hdet_t : ∀ t : ℚ, (B t).det = (B 0).det - t * (M₀ - Matrix.diagonal ε₀).det := by
      intro t
      rw [hB_upd t, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
        Matrix.det_updateRow_smul, det_updateRow_last_single, hB_sub]
      ring
    have hdiff : (B (-1)).det - (B 1).det = 2 * (M₀ - Matrix.diagonal ε₀).det := by
      rw [hdet_t (-1), hdet_t 1]
      ring
    by_cases h1 : (B 1).det ≠ 0
    · refine ⟨ε_of 1, fun i => ?_, h1⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · left; simp [ε_of]
      · simpa [ε_of] using hε₀_sign j
    · push_neg at h1
      have hm1 : (B (-1)).det ≠ 0 := by
        intro hm1
        rw [hm1, h1, sub_self] at hdiff
        have : (M₀ - Matrix.diagonal ε₀).det = 0 := by linarith
        exact hε₀_det this
      refine ⟨ε_of (-1), fun i => ?_, hm1⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · right; simp [ε_of]
      · simpa [ε_of] using hε₀_sign j

private lemma nat_eq_sq_add_sq_of_rat {n : ℕ} (hn : 0 < n) {r₁ r₂ : ℚ}
    (h : (n : ℚ) = r₁ ^ 2 + r₂ ^ 2) : ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  let d : ℕ := r₁.den * r₂.den
  have hd_pos : 0 < d := Nat.mul_pos (Nat.pos_of_ne_zero r₁.den_nz) (Nat.pos_of_ne_zero r₂.den_nz)
  let p : ℤ := r₁.num * (r₂.den : ℤ)
  let q : ℤ := r₂.num * (r₁.den : ℤ)
  have hp : (p : ℚ) = r₁ * (d : ℚ) := by
    have hd1 : (r₁.den : ℚ) ≠ 0 := by exact_mod_cast r₁.den_nz
    have hr1 : (r₁.num : ℚ) / (r₁.den : ℚ) = r₁ := Rat.num_div_den r₁
    calc
      (p : ℚ) = (r₁.num : ℚ) * (r₂.den : ℚ) := by dsimp [p]; push_cast; rfl
      _ = ((r₁.num : ℚ) / (r₁.den : ℚ)) * ((r₁.den : ℚ) * (r₂.den : ℚ)) := by
          field_simp
      _ = r₁ * (d : ℚ) := by rw [hr1]; dsimp [d]; push_cast; rfl
  have hq : (q : ℚ) = r₂ * (d : ℚ) := by
    have hd2 : (r₂.den : ℚ) ≠ 0 := by exact_mod_cast r₂.den_nz
    have hr2 : (r₂.num : ℚ) / (r₂.den : ℚ) = r₂ := Rat.num_div_den r₂
    calc
      (q : ℚ) = (r₂.num : ℚ) * (r₁.den : ℚ) := by dsimp [q]; push_cast; rfl
      _ = ((r₂.num : ℚ) / (r₂.den : ℚ)) * ((r₁.den : ℚ) * (r₂.den : ℚ)) := by
          field_simp
      _ = r₂ * (d : ℚ) := by rw [hr2]; dsimp [d]; push_cast; rfl
  have hrat : ((n * d ^ 2 : ℕ) : ℚ) = ((p.natAbs ^ 2 + q.natAbs ^ 2 : ℕ) : ℚ) := by
    have h1 : (p : ℚ) ^ 2 = (p.natAbs : ℚ) ^ 2 := by
      have hz : (p.natAbs : ℤ) ^ 2 = p ^ 2 := Int.natAbs_sq p
      have hcast : (((p.natAbs : ℤ) ^ 2 : ℤ) : ℚ) = ((p ^ 2 : ℤ) : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) hz
      simpa using hcast.symm
    have h2 : (q : ℚ) ^ 2 = (q.natAbs : ℚ) ^ 2 := by
      have hz : (q.natAbs : ℤ) ^ 2 = q ^ 2 := Int.natAbs_sq q
      have hcast : (((q.natAbs : ℤ) ^ 2 : ℤ) : ℚ) = ((q ^ 2 : ℤ) : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) hz
      simpa using hcast.symm
    push_cast
    rw [← h1, ← h2, hp, hq]
    linear_combination (d : ℚ) ^ 2 * h
  have hnat : n * d ^ 2 = p.natAbs ^ 2 + q.natAbs ^ 2 := by exact_mod_cast hrat
  rw [Nat.eq_sq_add_sq_iff]
  intro l hl hl3
  have hnd_ne : n * d ^ 2 ≠ 0 := mul_ne_zero hn.ne' (pow_ne_zero 2 hd_pos.ne')
  have hnd_even := (Nat.eq_sq_add_sq_iff.mp ⟨p.natAbs, q.natAbs, hnat⟩) l
    (by
      rw [Nat.mem_primeFactors] at hl ⊢
      exact ⟨hl.1, dvd_mul_of_dvd_left hl.2.1 _, hnd_ne⟩)
    hl3
  have hprime : l.Prime := Nat.prime_of_mem_primeFactors hl
  haveI : Fact l.Prime := ⟨hprime⟩
  rw [padicValNat.mul hn.ne' (pow_ne_zero 2 hd_pos.ne'), sq,
    padicValNat.mul hd_pos.ne' hd_pos.ne'] at hnd_even
  rcases hnd_even with ⟨t, ht⟩
  refine ⟨t - padicValNat l d, ?_⟩
  omega

theorem erdos_723.variants.bruck_ryser {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (n : ℕ) (pp : ProjectivePlane P L) (hpp : pp.order = n) :
    (n ≡ 1 [MOD 4] ∨ n ≡ 2 [MOD 4]) → ∃ a b, n = a ^ 2 + b ^ 2 := by
  intro hmod
  letI : ProjectivePlane P L := pp
  classical
  have hn1 : 1 < n := hpp ▸ ProjectivePlane.one_lt_order P L
  have hn_pos : 0 < n := by omega
  have hn_q_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  set N : ℕ := n ^ 2 + n + 1 with hN_def
  have hcardP : Fintype.card P = N := by rw [ProjectivePlane.card_points P L, hpp]
  have hcardL : Fintype.card L = N := by rw [ProjectivePlane.card_lines P L, hpp]
  let eP : Fin N ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
  let eL : Fin N ≃ L := (Fintype.equivFinOfCardEq hcardL).symm
  let A : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j => if eP j ∈ eL i then 1 else 0
  -- Incidence identity: Aᵀ A = n I + J
  have hATA : ∀ j₁ j₂ : Fin N,
      (Aᵀ * A) j₁ j₂ = (if j₁ = j₂ then (n : ℚ) else 0) + 1 := by
    intro j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
    have hterm : ∀ i : Fin N,
        (if eP j₁ ∈ eL i then (1 : ℚ) else 0) * (if eP j₂ ∈ eL i then 1 else 0) =
        if eP j₁ ∈ eL i ∧ eP j₂ ∈ eL i then 1 else 0 := by
      intro i
      by_cases h1 : eP j₁ ∈ eL i <;> by_cases h2 : eP j₂ ∈ eL i <;> simp [h1, h2]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.univ.filter (fun i : Fin N => eP j₁ ∈ eL i ∧ eP j₂ ∈ eL i)).card =
        Fintype.card {l : L // eP j₁ ∈ l ∧ eP j₂ ∈ l} by
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr (Equiv.subtypeEquiv eL (fun _ => Iff.rfl))]
    by_cases h12 : j₁ = j₂
    · subst h12
      rw [if_pos rfl]
      have hcard : Fintype.card {l : L // eP j₁ ∈ l ∧ eP j₁ ∈ l} = n + 1 := by
        have h1 : Fintype.card {l : L // eP j₁ ∈ l ∧ eP j₁ ∈ l} =
            Fintype.card {l : L // eP j₁ ∈ l} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_self_iff)
        rw [h1, ← Nat.card_eq_fintype_card]
        exact (ProjectivePlane.lineCount_eq L (eP j₁)).trans (by rw [hpp])
      rw [hcard]; push_cast; ring
    · rw [if_neg h12, zero_add]
      have hpne : eP j₁ ≠ eP j₂ := eP.injective.ne h12
      obtain ⟨l₀, hl₀, huniq⟩ := HasLines.existsUnique_line (P := P) (L := L) (eP j₁) (eP j₂) hpne
      haveI : Unique {l : L // eP j₁ ∈ l ∧ eP j₂ ∈ l} :=
        { default := ⟨l₀, hl₀⟩
          uniq := fun ⟨l, hl⟩ => Subtype.ext (huniq l hl) }
      rw [Fintype.card_unique]
      norm_num
  have hquad : ∀ x : Fin N → ℚ,
      (∑ i : Fin N, (A.mulVec x i) ^ 2) =
        (n : ℚ) * (∑ j : Fin N, (x j) ^ 2) + (∑ j : Fin N, x j) ^ 2 := by
    intro x
    rw [dotProduct_mulVec_self A x]
    simp only [dotProduct, Matrix.mulVec]
    have hexp : ∀ j₁ : Fin N,
        x j₁ * (∑ j₂ : Fin N, (Aᵀ * A) j₁ j₂ * x j₂) =
        (n : ℚ) * (x j₁) ^ 2 + x j₁ * (∑ j₂ : Fin N, x j₂) := by
      intro j₁
      simp_rw [hATA j₁, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  -- Pad to a multiple of 4 using n ≡ 1 or 2 (mod 4)
  have h4dvd : 4 ∣ N + 1 := by
    simp only [Nat.ModEq] at hmod
    have hm : n % 4 = 1 ∨ n % 4 = 2 := by
      rcases hmod with h1 | h2
      · left; omega
      · right; omega
    have : (N + 1) % 4 = 0 := by
      rw [hN_def]
      rcases hm with h1 | h2
      · have hq : n = 4 * (n / 4) + 1 := by omega
        rw [hq]; ring_nf; omega
      · have hq : n = 4 * (n / 4) + 2 := by omega
        rw [hq]; ring_nf; omega
    omega
  obtain ⟨m, hm⟩ := h4dvd
  -- Four-squares Euler orthogonal block matrix
  obtain ⟨c0, c1, c2, c3, hc⟩ := Nat.sum_four_squares n
  have hcq : (c0 : ℚ) ^ 2 + (c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2 = (n : ℚ) := by
    exact_mod_cast hc
  let H : Matrix (Fin 4) (Fin 4) ℚ := eulerMat c0 c1 c2 c3
  have hHTH : Hᵀ * H = (n : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    dsimp [H]; rw [eulerMat_transpose_mul, hcq]
  have hHHT : H * Hᵀ = (n : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    dsimp [H]; rw [eulerMat_mul_transpose, hcq]
  let e4 : Fin (N + 1) ≃ Fin m × Fin 4 :=
    (finCongr (by omega : N + 1 = m * 4)).trans finProdFinEquiv.symm
  let Tmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ :=
    Matrix.of fun i j => if (e4 i).1 = (e4 j).1 then H (e4 i).2 (e4 j).2 else 0
  have hT_orth : Tmatᵀ * Tmat = (n : ℚ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Tmat, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← e4.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    by_cases hblock : (e4 i).1 = (e4 j).1
    · have hsum : (∑ q : Fin m, ∑ r : Fin 4,
          (if q = (e4 i).1 then H r (e4 i).2 else 0) * (if q = (e4 j).1 then H r (e4 j).2 else 0)) =
          (Hᵀ * H) (e4 i).2 (e4 j).2 := by
        rw [Finset.sum_eq_single (e4 i).1]
        · simp [hblock, Matrix.mul_apply, Matrix.transpose_apply]
        · intro q _ hq; simp [hq]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, hHTH, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne2 : (e4 i).2 ≠ (e4 j).2 := fun h2 => hij (e4.injective (Prod.ext hblock h2))
        simp [hij, hne2]
    · have hzero : ∀ (q : Fin m) (r : Fin 4),
          (if q = (e4 i).1 then H r (e4 i).2 else 0) * (if q = (e4 j).1 then H r (e4 j).2 else 0) = 0 := by
        intro q r
        by_cases hqi : q = (e4 i).1
        · subst hqi; simp [hblock]
        · simp [hqi]
      have hij : i ≠ j := fun h => hblock (by rw [h])
      simp [hzero, hij]
  have hT_orth' : Tmat * Tmatᵀ = (n : ℚ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Tmat, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← e4.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    by_cases hblock : (e4 i).1 = (e4 j).1
    · have hsum : (∑ q : Fin m, ∑ r : Fin 4,
          (if (e4 i).1 = q then H (e4 i).2 r else 0) * (if (e4 j).1 = q then H (e4 j).2 r else 0)) =
          (H * Hᵀ) (e4 i).2 (e4 j).2 := by
        rw [Finset.sum_eq_single (e4 i).1]
        · simp [hblock, Matrix.mul_apply, Matrix.transpose_apply]
        · intro q _ hq; simp [Ne.symm hq]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, hHHT, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne2 : (e4 i).2 ≠ (e4 j).2 := fun h2 => hij (e4.injective (Prod.ext hblock h2))
        simp [hij, hne2]
    · have hzero : ∀ (q : Fin m) (r : Fin 4),
          (if (e4 i).1 = q then H (e4 i).2 r else 0) * (if (e4 j).1 = q then H (e4 j).2 r else 0) = 0 := by
        intro q r
        by_cases hqi : (e4 i).1 = q
        · rw [← hqi]; simp [Ne.symm hblock]
        · simp [hqi]
      have hij : i ≠ j := fun h => hblock (by rw [h])
      simp [hzero, hij]
  let Tinv : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ := (n : ℚ)⁻¹ • Tmatᵀ
  have hT_Tinv : Tmat * Tinv = 1 := by
    dsimp [Tinv]
    rw [Matrix.mul_smul, hT_orth', smul_smul, inv_mul_cancel₀ hn_q_ne, one_smul]
  -- Linear map Zmat : y ↦ A (x_lead) where x = Tinv y
  let Zmat : Matrix (Fin N) (Fin (N + 1)) ℚ :=
    Matrix.of fun i k => ∑ j : Fin N, A i j * Tinv (Fin.castSucc j) k
  let M : Matrix (Fin N) (Fin N) ℚ := Zmat.submatrix id Fin.castSucc
  let b : Fin N → ℚ := fun i => Zmat i (Fin.last N)
  obtain ⟨ε, hε_sign, hε_det⟩ := exists_sign_det_sub_diagonal_ne_zero N M
  let D : Matrix (Fin N) (Fin N) ℚ := M - Matrix.diagonal ε
  have hD_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hε_det)
  let yLead : Fin N → ℚ := -(D⁻¹.mulVec b)
  let y : Fin (N + 1) → ℚ := Fin.snoc yLead 1
  let x : Fin (N + 1) → ℚ := Tinv.mulVec y
  have hy_eq : Tmat.mulVec x = y := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, hT_Tinv, Matrix.one_mulVec]
  have hsum_sq_y : (∑ j : Fin (N + 1), (y j) ^ 2) = (n : ℚ) * (∑ j : Fin (N + 1), (x j) ^ 2) := by
    have h1 : (∑ j : Fin (N + 1), (y j) ^ 2) = ∑ j : Fin (N + 1), (Tmat.mulVec x j) ^ 2 := by
      rw [hy_eq]
    rw [h1, dotProduct_mulVec_self Tmat x, hT_orth, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    simp [dotProduct, sq]
  have hDy : D.mulVec yLead = -b := by
    dsimp [yLead]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hD_inv, Matrix.one_mulVec]
  have hAx_eq : ∀ i : Fin N, A.mulVec (fun j => x (Fin.castSucc j)) i = ε i * yLead i := by
    intro i
    have hZ : A.mulVec (fun j => x (Fin.castSucc j)) i = Zmat.mulVec y i := by
      simp only [Matrix.mulVec, dotProduct, Zmat, Matrix.of_apply, x]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hZ]
    have hsplit : Zmat.mulVec y i = M.mulVec yLead i + b i := by
      simp only [Matrix.mulVec, dotProduct, M, b, Matrix.submatrix_apply, id_eq]
      rw [Fin.sum_univ_castSucc]
      simp [y, Fin.snoc_castSucc, Fin.snoc_last]
    have hDi : M.mulVec yLead i - ε i * yLead i = -b i := by
      have := congrFun hDy i
      simpa [D, Matrix.sub_mulVec, Matrix.mulVec_diagonal] using this
    linarith
  have hAx_sq : (∑ i : Fin N, (A.mulVec (fun j => x (Fin.castSucc j)) i) ^ 2) =
      ∑ i : Fin N, (yLead i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAx_eq i, mul_pow]
    rcases hε_sign i with h1 | h1 <;> rw [h1] <;> ring
  have hqx := hquad (fun j => x (Fin.castSucc j))
  rw [hAx_sq] at hqx
  have hsum_y_split : (∑ j : Fin (N + 1), (y j) ^ 2) = (∑ i : Fin N, (yLead i) ^ 2) + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [y, Fin.snoc_castSucc, Fin.snoc_last]
  have hsum_x_split : (∑ j : Fin (N + 1), (x j) ^ 2) =
      (∑ i : Fin N, (x (Fin.castSucc i)) ^ 2) + (x (Fin.last N)) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
  have hkey : (n : ℚ) * (x (Fin.last N)) ^ 2 = 1 + (∑ j : Fin N, x (Fin.castSucc j)) ^ 2 := by
    rw [hsum_y_split, hsum_x_split, hqx] at hsum_sq_y
    linarith
  have hu_ne : x (Fin.last N) ≠ 0 := by
    intro h0
    rw [h0] at hkey
    have hsq0 : (0 : ℚ) ≤ (∑ j : Fin N, x (Fin.castSucc j)) ^ 2 := sq_nonneg _
    linarith
  have hrat_n : (n : ℚ) = (1 / x (Fin.last N)) ^ 2 +
      ((∑ j : Fin N, x (Fin.castSucc j)) / x (Fin.last N)) ^ 2 := by
    have hsq_ne : (x (Fin.last N)) ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    field_simp
    linarith
  exact nat_eq_sq_add_sq_of_rat hn_pos hrat_n

end OpenProofs.Erdos723
