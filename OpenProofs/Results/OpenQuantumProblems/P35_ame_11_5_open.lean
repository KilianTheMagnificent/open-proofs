import FormalConjectures.OpenQuantumProblems.«35»
import OpenProofs.Results.OpenQuantumProblems.P35_ame_12_5_open

/-!
# `OpenQuantumProblem35.ame_11_5_open`

Upstream: `OpenQuantumProblem35.ame_11_5_open` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 869.
Proof idea: Project the proved 12-qupent AME state `ψ` from `OpenProofs.OpenQuantumProblem35.ame_12_5_open`
onto basis state `0` on the last party: `φ w = √5 * ψ (w 0, ..., w 10, 0)`. For any permutation
`π` of `Fin 11`, lifting `π` to `Fin 12` by placing party `11` at slot `5` (the sixth kept party)
identifies the 5-party reduced density matrix of `permuteState π φ` with `5` times the `(·, 0)`
subblock of the 6-party reduced density matrix of `permuteState (lift π) ψ`, which is
`5 * (5⁻⁶ I) = 5⁻⁵ I = maximallyMixed 5 5`. Taking the trace at `π = 1` gives `‖φ‖² = 1`.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

private def ame115_snoc11 (w : Config 11 5) : Config 12 5 :=
  fun i => if h : i.1 < 11 then w ⟨i.1, h⟩ else 0

private def ame115_snoc5 (x : Config 5 5) : Config 6 5 :=
  fun i => if h : i.1 < 5 then x ⟨i.1, h⟩ else 0

private lemma ame115_snoc5_inj {x y : Config 5 5} (h : ame115_snoc5 x = ame115_snoc5 y) : x = y := by
  funext i
  have hi := congrFun h ⟨i.1, by omega⟩
  simpa [ame115_snoc5, i.isLt] using hi

private def ame115_liftPerm (π : Equiv.Perm (Fin 11)) : Equiv.Perm (Fin 12) where
  toFun i :=
    if h : i.1 < 11 then
      let j := π ⟨i.1, h⟩
      if j.1 < 5 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    else ⟨5, by decide⟩
  invFun r :=
    if h : r.1 < 5 then ⟨(π.symm ⟨r.1, by omega⟩).1, by omega⟩
    else if r.1 = 5 then ⟨11, by decide⟩
    else ⟨(π.symm ⟨r.1 - 1, by omega⟩).1, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases hi : i.1 < 11
    · dsimp only
      rw [dif_pos hi]
      by_cases hj : (π ⟨i.1, hi⟩).1 < 5
      · rw [if_pos hj, dif_pos (by dsimp only; omega)]
        simp only [Fin.val_mk]
        have harg : (⟨(π ⟨i.1, hi⟩).1, by omega⟩ : Fin 11) = π ⟨i.1, hi⟩ := Fin.ext rfl
        rw [harg, Equiv.symm_apply_apply]
      · rw [if_neg hj, dif_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
        simp only [Fin.val_mk]
        have harg : (⟨(π ⟨i.1, hi⟩).1 + 1 - 1, by omega⟩ : Fin 11) = π ⟨i.1, hi⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [harg, Equiv.symm_apply_apply]
    · dsimp only
      rw [dif_neg hi, dif_neg (by decide), if_pos (by decide)]
      simp only [Fin.val_mk]
      have := i.isLt; omega
  right_inv r := by
    apply Fin.ext
    by_cases hr5 : r.1 < 5
    · dsimp only
      rw [dif_pos hr5, dif_pos (by dsimp only; exact (π.symm ⟨r.1, by omega⟩).isLt)]
      simp only [Fin.eta, Equiv.apply_symm_apply, Fin.val_mk, if_pos hr5]
    · by_cases heq5 : r.1 = 5
      · dsimp only
        rw [dif_neg hr5, if_pos heq5, dif_neg (by decide)]
        exact heq5.symm
      · dsimp only
        rw [dif_neg hr5, if_neg heq5,
          dif_pos (by dsimp only; exact (π.symm ⟨r.1 - 1, by omega⟩).isLt)]
        have hr1 : ¬ r.1 - 1 < 5 := by omega
        simp only [Fin.eta, Equiv.apply_symm_apply, Fin.val_mk, if_neg hr1]
        omega

private lemma ame115_snoc11_permute_combine (π : Equiv.Perm (Fin 11))
    (x : Config 5 5) (z : Config 6 5) :
    ame115_snoc11 (permuteConfig π (combineFirst (n := 11) (d := 5) 5 (by decide) x z)) =
      permuteConfig (ame115_liftPerm π)
        (combineFirst (n := 12) (d := 5) 6 (by decide) (ame115_snoc5 x) z) := by
  funext i
  by_cases hi : i.1 < 11
  · by_cases hj : (π ⟨i.1, hi⟩).1 < 5
    · have hlt6 : (ame115_liftPerm π i).1 < 6 := by
        simp [ame115_liftPerm, hi, hj]; omega
      have hlt5 : (ame115_liftPerm π i).1 < 5 := by
        simp [ame115_liftPerm, hi, hj]
      have hidx : (⟨(ame115_liftPerm π i).1, hlt5⟩ : Fin 5) = ⟨(π ⟨i.1, hi⟩).1, hj⟩ :=
        Fin.ext (by simp [ame115_liftPerm, hi, hj])
      simp [ame115_snoc11, ame115_snoc5, permuteConfig, combineFirst, hi, hj, hlt6, hlt5, hidx]
    · have hge6 : ¬ (ame115_liftPerm π i).1 < 6 := by
        simp [ame115_liftPerm, hi, hj]; omega
      have hidx : (⟨(ame115_liftPerm π i).1 - 6, by omega⟩ : Fin 6) =
          ⟨(π ⟨i.1, hi⟩).1 - 5, by omega⟩ :=
        Fin.ext (by simp [ame115_liftPerm, hi, hj])
      simp [ame115_snoc11, permuteConfig, combineFirst, hi, hj, hge6, hidx]
  · have hpi5 : ame115_liftPerm π i = ⟨5, by decide⟩ := by
      simp [ame115_liftPerm, hi]
    have hlt6 : (ame115_liftPerm π i).1 < 6 := by rw [hpi5]; decide
    have hge5 : ¬ (ame115_liftPerm π i).1 < 5 := by rw [hpi5]; decide
    simp [ame115_snoc11, ame115_snoc5, permuteConfig, combineFirst, hi, hlt6, hge5]

private def ame115_combineEquiv : Config 5 5 × Config 6 5 ≃ Config 11 5 where
  toFun p := combineFirst (n := 11) (d := 5) 5 (by decide) p.1 p.2
  invFun w := (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨5 + j.1, by omega⟩)
  left_inv p := by
    apply Prod.ext <;> funext i
    · simp [combineFirst, i.isLt]
    · simp [combineFirst]
  right_inv w := by
    funext i
    by_cases hi : i.1 < 5
    · simp [combineFirst, hi]
    · have harg : (⟨5 + (i.1 - 5), by omega⟩ : Fin 11) = i := Fin.ext (by dsimp only; omega)
      simp [combineFirst, hi, harg]

private noncomputable def ame115_projState (ψ : StateVector 12 5) : StateVector 11 5 :=
  mkStateVector fun w => ((Real.sqrt 5 : ℝ) : ℂ) * ψ (ame115_snoc11 w)

theorem ame_11_5_open : ExistsAME 11 5 := by
  rcases ame_12_5_open with ⟨ψ, hψ⟩
  let φ : StateVector 11 5 := ame115_projState ψ
  have hsqrt5 : ((Real.sqrt 5 : ℝ) : ℂ) * star ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hred : ∀ π : Equiv.Perm (Fin 11),
      HasMaximallyMixedFirstReduction (n := 11) (d := 5) 5 (by decide) (permuteState π φ) := by
    intro π
    ext x y
    have hψπ := congrFun (congrFun (hψ.2 (ame115_liftPerm π)) (ame115_snoc5 x)) (ame115_snoc5 y)
    have hpull :
        reducedDensityFirst (n := 11) (d := 5) 5 (by decide) (permuteState π φ) x y =
          (5 : ℂ) * reducedDensityFirst (n := 12) (d := 5) 6 (by decide)
            (permuteState (ame115_liftPerm π) ψ) (ame115_snoc5 x) (ame115_snoc5 y) := by
      unfold reducedDensityFirst
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [φ, ame115_projState, permuteState_apply, mkStateVector_apply,
        ame115_snoc11_permute_combine, star_mul']
      rw [mul_mul_mul_comm, hsqrt5]
    rw [hpull, hψπ]
    simp only [maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, card_config]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl]
      norm_num
    · have hne : ame115_snoc5 x ≠ ame115_snoc5 y := fun h => hxy (ame115_snoc5_inj h)
      rw [if_neg hxy, if_neg hne]
      ring
  refine ⟨φ, ?_, hred⟩
  have hnormC : ((‖φ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ∑ w : Config 11 5, φ w * star (φ w) := by
      have hnsq : ‖φ‖ ^ 2 = ∑ w : Config 11 5, ‖φ w‖ ^ 2 := by
        simpa using (EuclideanSpace.norm_sq_eq φ)
      rw [hnsq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, ← ame115_combineEquiv.sum_comp, Fintype.sum_prod_type]
    have hdiag : ∀ x : Config 5 5,
        (∑ z : Config 6 5,
          φ (combineFirst (n := 11) (d := 5) 5 (by decide) x z) *
            star (φ (combineFirst (n := 11) (d := 5) 5 (by decide) x z))) =
        (Fintype.card (Config 5 5) : ℂ)⁻¹ := by
      intro x
      have hmx := congrFun (congrFun (hred (Equiv.refl (Fin 11))) x) x
      simpa [reducedDensityFirst, permuteState_apply, permuteConfig_refl,
        maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hmx
    calc
      (∑ x : Config 5 5, ∑ z : Config 6 5,
          φ (ame115_combineEquiv (x, z)) * star (φ (ame115_combineEquiv (x, z))))
          = ∑ _x : Config 5 5, (Fintype.card (Config 5 5) : ℂ)⁻¹ :=
            Finset.sum_congr rfl fun x _ => hdiag x
      _ = (Fintype.card (Config 5 5) : ℂ) * (Fintype.card (Config 5 5) : ℂ)⁻¹ := by
            simp [Finset.sum_const]
      _ = 1 := by rw [card_config]; norm_num
  exact (isNormalized_iff_norm_sq_eq_one φ).2 (Complex.ofReal_injective (by simpa using hnormC))

end OpenProofs.OpenQuantumProblem35
