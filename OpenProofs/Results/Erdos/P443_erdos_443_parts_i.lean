import FormalConjectures.ErdosProblems.«443»

/-!
# `Erdos443.erdos_443.parts.i`

Upstream: `Erdos443.erdos_443.parts.i` (category research solved), `FormalConjectures/ErdosProblems/443.lean` line 52.
Proof idea: Given `s : ℕ`, set `N = 2 ^ (2 * s + 3) - 1`, `M = 2 ^ (2 * s + 3) + 1`, `n = 2 * N`,
and `m = 2 * M` (so `n < m` and `M^2 - N^2 = 2 ^ (2 * s + 5)`). For each `j ∈ {0, ..., s - 1}`,
let `x_j = 2 ^ (2 * s + 2 - j) + 2 ^ (j + 1)` and `y_j = 2 ^ (2 * s + 2 - j) - 2 ^ (j + 1)`.
Then `x_j^2 - y_j^2 = 2 ^ (2 * s + 5) = M^2 - N^2`, `0 < y_j < N`, and `0 < x_j < M`, so setting
`k_j = M - x_j ∈ [1, M]` and `l_j = N - y_j ∈ [1, N]` yields
`k_j * (m - k_j) = M^2 - x_j^2 = N^2 - y_j^2 = l_j * (n - l_j) ∈ A n ∩ A m`.
As `j` ranges over `Fin s`, `x_j` is strictly decreasing, so these `s` elements of `A n ∩ A m`
are pairwise distinct.
-/

open Erdos443

namespace OpenProofs.Erdos443

private lemma erdos443_pow_strict (s j : ℕ) (hj : j + 1 < s) :
    2 ^ (2 * s + 2 - (j + 1)) + 2 ^ (j + 2) < 2 ^ (2 * s + 2 - j) + 2 ^ (j + 1) := by
  have h1 : 2 ^ (2 * s + 2 - j) = 2 * 2 ^ (2 * s + 2 - (j + 1)) := by
    rw [show 2 * s + 2 - j = (2 * s + 2 - (j + 1)) + 1 by omega, pow_succ]
    ring
  have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
  have h3 : 2 ^ (j + 1) < 2 ^ (2 * s + 2 - (j + 1)) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem erdos_443.parts.i :
    ∀ s : ℕ, ∃ m n : ℕ, n < m ∧ s ≤ (A n ∩ A m).card := by
  intro s
  let P : ℕ := 2 ^ (2 * s + 3)
  have hP_ge : 8 ≤ P := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * s + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let N : ℕ := P - 1
  let M : ℕ := P + 1
  refine ⟨2 * M, 2 * N, by omega, ?_⟩
  let x : ℕ → ℕ := fun j => 2 ^ (2 * s + 2 - j) + 2 ^ (j + 1)
  let y : ℕ → ℕ := fun j => 2 ^ (2 * s + 2 - j) - 2 ^ (j + 1)
  let f : Fin s → ℕ := fun j => (M - x j.1) * (2 * M - (M - x j.1))
  have hx_lt_M : ∀ j : ℕ, j < s → x j < M := by
    intro j hj
    dsimp only [x, M, P]
    have h1 : 2 ^ (2 * s + 2 - j) ≤ 2 ^ (2 * s + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (j + 1) ≤ 2 ^ (2 * s + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 * s + 3) = 2 * 2 ^ (2 * s + 2) := by rw [pow_succ]; ring
    omega
  have hy_lt_N : ∀ j : ℕ, j < s → y j < N := by
    intro j hj
    dsimp only [y, N, P]
    have h1 : 2 ^ (2 * s + 2 - j) ≤ 2 ^ (2 * s + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (j + 1) ≥ 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 * s + 3) = 2 * 2 ^ (2 * s + 2) := by rw [pow_succ]; ring
    omega
  have hx_strict : ∀ i j : ℕ, i < j → j < s → x j < x i := by
    intro i j hij hjs
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact erdos443_pow_strict s i hjs
      · exact lt_trans (erdos443_pow_strict s j hjs) (ih hlt (by omega))
  have hmem : ∀ j : Fin s, f j ∈ A (2 * N) ∩ A (2 * M) := by
    intro j
    have hj : j.1 < s := j.2
    have hxm : x j.1 < M := hx_lt_M j.1 hj
    have hyn : y j.1 < N := hy_lt_N j.1 hj
    have hpow_le : 2 ^ (j.1 + 1) ≤ 2 ^ (2 * s + 2 - j.1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hval_eq : (M - x j.1) * (2 * M - (M - x j.1)) = (N - y j.1) * (2 * N - (N - y j.1)) := by
      zify [hxm.le, hyn.le, show M - x j.1 ≤ 2 * M by omega, show N - y j.1 ≤ 2 * N by omega]
      have hxZ : (x j.1 : ℤ) = (2 : ℤ) ^ (2 * s + 2 - j.1) + (2 : ℤ) ^ (j.1 + 1) := by
        dsimp only [x]; push_cast; rfl
      have hyZ : (y j.1 : ℤ) = (2 : ℤ) ^ (2 * s + 2 - j.1) - (2 : ℤ) ^ (j.1 + 1) := by
        dsimp only [y]; rw [Nat.cast_sub hpow_le]; push_cast; rfl
      have hMZ : (M : ℤ) = (2 : ℤ) ^ (2 * s + 3) + 1 := by dsimp only [M, P]; push_cast; rfl
      have hNZ : (N : ℤ) = (2 : ℤ) ^ (2 * s + 3) - 1 := by
        dsimp only [N, P]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hprod : (2 : ℤ) ^ (2 * s + 2 - j.1) * (2 : ℤ) ^ (j.1 + 1) = (2 : ℤ) ^ (2 * s + 3) := by
        rw [← pow_add]; congr 1; omega
      rw [hxZ, hyZ, hMZ, hNZ]
      linear_combination -4 * hprod
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · change f j ∈ (Finset.Icc 1 (2 * N / 2)).image fun k => k * (2 * N - k)
      refine Finset.mem_image.mpr ⟨N - y j.1, ?_, hval_eq.symm⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · change f j ∈ (Finset.Icc 1 (2 * M / 2)).image fun k => k * (2 * M - k)
      refine Finset.mem_image.mpr ⟨M - x j.1, ?_, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : ∀ r : Fin s, (f r : ℤ) = (M : ℤ) ^ 2 - (x r.1 : ℤ) ^ 2 := by
      intro r
      have hrm : x r.1 < M := hx_lt_M r.1 r.2
      dsimp only [f]
      zify [hrm.le, show M - x r.1 ≤ 2 * M by omega]
      ring
    have heqZ : (x i.1 : ℤ) ^ 2 = (x j.1 : ℤ) ^ 2 := by
      have h1 := hval i
      have h2 := hval j
      have h3 : (f i : ℤ) = (f j : ℤ) := by exact_mod_cast hij
      linarith
    have hx_eq : x i.1 = x j.1 := by
      have : (x i.1 : ℤ) = (x j.1 : ℤ) := by nlinarith
      exact_mod_cast this
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (hx_strict i.1 j.1 hlt j.2).ne' hx_eq
    · exact hne (Fin.ext heq)
    · exact (hx_strict j.1 i.1 hgt i.2).ne hx_eq
  calc s = (Finset.univ : Finset (Fin s)).card := by simp
    _ = ((Finset.univ : Finset (Fin s)).image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (A (2 * N) ∩ A (2 * M)).card := Finset.card_le_card (by
        intro z hz
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        exact hmem j)

end OpenProofs.Erdos443
