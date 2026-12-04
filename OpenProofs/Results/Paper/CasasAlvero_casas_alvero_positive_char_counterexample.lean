import FormalConjectures.Paper.CasasAlvero
import Mathlib.Algebra.Field.ULift

/-!
# `CasasAlvero.casas_alvero.positive_char_counterexample`

Upstream: `CasasAlvero.casas_alvero.positive_char_counterexample` (category research solved), `FormalConjectures/Paper/CasasAlvero.lean` line 161.
Proof idea: Take `K = ULift (ZMod p)` (a field of characteristic `p` in any universe) and
`P = X ^ (p + 1) - X ^ p`. Then `P` is monic of degree `p + 1` with distinct roots `0` and `1`, so
it cannot equal `(X - C α) ^ (p + 1)`. For each `i < p`, both `P` and `P.hasseDeriv i` vanish at `0`;
for `i = p`, comparing coefficients shows `P.hasseDeriv p = X - 1`, which shares the root `1`
with `P`. Hence `P` satisfies `HasCasasAlveroPropᵣ P`, and therefore `HasCasasAlveroProp P`.
-/

open Polynomial
open CasasAlvero

namespace OpenProofs.CasasAlvero

universe u

theorem casas_alvero.positive_char_counterexample {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p),
      let P := X ^ (p + 1) - X ^ p
      Monic P ∧ HasCasasAlveroProp P ∧
      ¬∃ α : K, P = (X - C α) ^ P.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (ULift.{u} (ZMod p)) p := by
    refine ⟨fun n => ?_⟩
    rw [← (ULift.ringEquiv (R := ZMod p)).map_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero_iff (ZMod p) p n
  refine ⟨ULift.{u} (ZMod p), inferInstance, hchar, ?_⟩
  dsimp only
  set K := ULift.{u} (ZMod p)
  set P : K[X] := X ^ (p + 1) - X ^ p
  have hdeg_lt : (X ^ p : K[X]).degree < (X ^ (p + 1) : K[X]).degree := by
    rw [degree_X_pow, degree_X_pow]
    exact_mod_cast Nat.lt_succ_self p
  have hmonic : P.Monic := (monic_X_pow (p + 1)).sub_of_left hdeg_lt
  have hnatDeg : P.natDegree = p + 1 := by
    have hdeg : P.degree = ((p + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
    exact natDegree_eq_of_degree_eq_some hdeg
  have hroot0 : IsRoot P (0 : K) := by
    simp [IsRoot, P, hp.ne_zero]
  have hroot1 : IsRoot P (1 : K) := by
    simp [IsRoot, P]
  refine ⟨hmonic, ?_, ?_⟩
  · apply HasCasasAlveroPropᵣ.hasCasasAlveroProp
    intro i hi
    rw [hnatDeg, Finset.mem_range] at hi
    by_cases hip : i < p
    · refine ⟨0, hroot0, ?_⟩
      rw [IsRoot, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add]
      have h1 : (X ^ (p + 1) : K[X]).coeff i = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      have h2 : (X ^ p : K[X]).coeff i = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      simp [P, h1, h2]
    · have hieq : i = p := by omega
      rw [hieq]
      refine ⟨1, hroot1, ?_⟩
      have hhp : hasseDeriv p P = X - 1 := by
        ext n
        rw [hasseDeriv_coeff]
        have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
        rcases n with _ | _ | n
        · simp [P, coeff_X_pow]
        · have hch : ((p + 1).choose p : K) = 1 := by
            rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, hp0, zero_add]
          rw [show 1 + p = p + 1 by omega, hch, one_mul]
          simp [P, coeff_X_pow, coeff_one]
        · have h1 : (X ^ (p + 1) : K[X]).coeff (n + 2 + p) = 0 := by
            rw [coeff_X_pow, if_neg (by omega)]
          have h2 : (X ^ p : K[X]).coeff (n + 2 + p) = 0 := by
            rw [coeff_X_pow, if_neg (by omega)]
          simp [P, h1, h2, coeff_X, coeff_one]
      rw [IsRoot, hhp]
      simp
  · rintro ⟨α, hα⟩
    have h0 : ((0 : K) - α) ^ P.natDegree = 0 := by
      have := hroot0
      rw [hα, IsRoot, eval_pow, eval_sub, eval_X, eval_C] at this
      exact this
    have h1 : ((1 : K) - α) ^ P.natDegree = 0 := by
      have := hroot1
      rw [hα, IsRoot, eval_pow, eval_sub, eval_X, eval_C] at this
      exact this
    have hα0 : (0 : K) - α = 0 := eq_zero_of_pow_eq_zero h0
    have hα1 : (1 : K) - α = 0 := eq_zero_of_pow_eq_zero h1
    have h01 : (1 : K) = 0 := by linear_combination hα1 - hα0
    exact one_ne_zero h01

end OpenProofs.CasasAlvero
