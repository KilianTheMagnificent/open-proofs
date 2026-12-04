import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_4_3_exists`

Upstream: `OpenQuantumProblem35.ame_4_3_exists` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 760.
Proof idea: construct the four-qutrit MDS code state (from a pair of orthogonal Latin squares of
order 3), the uniform superposition with amplitude `1 / 3` over configurations `x : Config 4 3`
satisfying `x 2 ≡ x 0 + x 1 (mod 3)` and `x 3 ≡ x 0 + 2 * x 1 (mod 3)`. There are `9` such valid
configurations, giving squared norm `9 * (1 / 9) = 1`. Because any two coordinates of a valid
configuration uniquely determine the remaining two, every party permutation induces an injective
completion map from the first two parties to the last two, so
`hasMaximallyMixedFirstReduction_of_completion` yields `IsAME`.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

private def ame43Valid (x : Config 4 3) : Prop :=
  (x 2).val = ((x 0).val + (x 1).val) % 3 ∧
    (x 3).val = ((x 0).val + 2 * (x 1).val) % 3

private instance : DecidablePred ame43Valid := by
  intro x
  unfold ame43Valid
  infer_instance

private def ame43Pair (u v : Fin 3) : Config 4 3 :=
  fun k =>
    if k = 0 then u
    else if k = 1 then v
    else if k = 2 then ⟨(u.val + v.val) % 3, Nat.mod_lt _ (by decide)⟩
    else ⟨(u.val + 2 * v.val) % 3, Nat.mod_lt _ (by decide)⟩

private lemma ame43Valid_pair (u v : Fin 3) : ame43Valid (ame43Pair u v) := by
  constructor <;> simp [ame43Pair]

private lemma ame43Pair_injective :
    Function.Injective (fun p : Fin 3 × Fin 3 => ame43Pair p.1 p.2) := by
  intro p q h
  have h0 : p.1 = q.1 := by simpa [ame43Pair] using congrFun h 0
  have h1 : p.2 = q.2 := by simpa [ame43Pair] using congrFun h 1
  exact Prod.ext h0 h1

private lemma ame43Valid_iff_exists_pair (x : Config 4 3) :
    ame43Valid x ↔ ∃ p : Fin 3 × Fin 3, ame43Pair p.1 p.2 = x := by
  constructor
  · intro hx
    refine ⟨(x 0, x 1), ?_⟩
    funext k
    fin_cases k
    · simp [ame43Pair]
    · simp [ame43Pair]
    · apply Fin.ext
      simpa [ame43Pair] using hx.1.symm
    · apply Fin.ext
      simpa [ame43Pair] using hx.2.symm
  · rintro ⟨⟨u, v⟩, rfl⟩
    exact ame43Valid_pair u v

private lemma ame43Valid_eq_of_eq_two {w₁ w₂ : Config 4 3}
    (h1 : ame43Valid w₁) (h2 : ame43Valid w₂)
    {i j : Fin 4} (hij : i ≠ j) (hi : w₁ i = w₂ i) (hj : w₁ j = w₂ j) :
    w₁ = w₂ := by
  have ha0 : (w₁ 0).val < 3 := (w₁ 0).isLt
  have ha1 : (w₁ 1).val < 3 := (w₁ 1).isLt
  have ha2 : (w₁ 2).val < 3 := (w₁ 2).isLt
  have ha3 : (w₁ 3).val < 3 := (w₁ 3).isLt
  have hb0 : (w₂ 0).val < 3 := (w₂ 0).isLt
  have hb1 : (w₂ 1).val < 3 := (w₂ 1).isLt
  have hb2 : (w₂ 2).val < 3 := (w₂ 2).isLt
  have hb3 : (w₂ 3).val < 3 := (w₂ 3).isLt
  have h1_2 := h1.1
  have h1_3 := h1.2
  have h2_2 := h2.1
  have h2_3 := h2.2
  have hval : (w₁ 0).val = (w₂ 0).val ∧ (w₁ 1).val = (w₂ 1).val := by
    have hi' : (w₁ i).val = (w₂ i).val := congrArg Fin.val hi
    have hj' : (w₁ j).val = (w₂ j).val := congrArg Fin.val hj
    fin_cases i <;> fin_cases j <;> simp at hij hi' hj' ⊢ <;> omega
  funext k
  apply Fin.ext
  fin_cases k <;> simp <;> omega

private lemma exists_ame43Valid_of_lt {i j : Fin 4} (hij : i < j) (a b : Fin 3) :
    ∃ w : Config 4 3, ame43Valid w ∧ w i = a ∧ w j = b := by
  have ha : a.val < 3 := a.isLt
  have hb : b.val < 3 := b.isLt
  fin_cases i <;> fin_cases j <;> simp at hij
  · refine ⟨ame43Pair a b, ame43Valid_pair _ _, ?_, ?_⟩ <;> simp [ame43Pair]
  · refine ⟨ame43Pair a ⟨(b.val + 2 * a.val) % 3, Nat.mod_lt _ (by decide)⟩,
      ame43Valid_pair _ _, ?_, ?_⟩
    · simp [ame43Pair]
    · apply Fin.ext; simp [ame43Pair]; omega
  · refine ⟨ame43Pair a ⟨(2 * b.val + a.val) % 3, Nat.mod_lt _ (by decide)⟩,
      ame43Valid_pair _ _, ?_, ?_⟩
    · simp [ame43Pair]
    · apply Fin.ext; simp [ame43Pair]; omega
  · refine ⟨ame43Pair ⟨(b.val + 2 * a.val) % 3, Nat.mod_lt _ (by decide)⟩ a,
      ame43Valid_pair _ _, ?_, ?_⟩
    · simp [ame43Pair]
    · apply Fin.ext; simp [ame43Pair]; omega
  · refine ⟨ame43Pair ⟨(b.val + a.val) % 3, Nat.mod_lt _ (by decide)⟩ a,
      ame43Valid_pair _ _, ?_, ?_⟩
    · simp [ame43Pair]
    · apply Fin.ext; simp [ame43Pair]; omega
  · refine ⟨ame43Pair ⟨(2 * a.val + 2 * b.val) % 3, Nat.mod_lt _ (by decide)⟩
      ⟨(b.val + 2 * a.val) % 3, Nat.mod_lt _ (by decide)⟩,
      ame43Valid_pair _ _, ?_, ?_⟩
    · apply Fin.ext; simp [ame43Pair]; omega
    · apply Fin.ext; simp [ame43Pair]; omega

private lemma exists_ame43Valid_of_two {i j : Fin 4} (hij : i ≠ j) (a b : Fin 3) :
    ∃ w : Config 4 3, ame43Valid w ∧ w i = a ∧ w j = b := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact exists_ame43Valid_of_lt hlt a b
  · rcases exists_ame43Valid_of_lt hgt b a with ⟨w, hw, hwb, hwa⟩
    exact ⟨w, hw, hwa, hwb⟩

private noncomputable def ame43State : StateVector 4 3 :=
  mkStateVector fun x => if ame43Valid x then (1 / 3 : ℂ) else 0

private lemma ame43State_apply (x : Config 4 3) :
    ame43State x = if ame43Valid x then (1 / 3 : ℂ) else 0 := by
  rw [ame43State, mkStateVector_apply]

private lemma ame43State_isNormalized : IsNormalized ame43State := by
  classical
  let S : Finset (Config 4 3) := Finset.univ.filter ame43Valid
  have hS : S = Finset.univ.image (fun p : Fin 3 × Fin 3 => ame43Pair p.1 p.2) := by
    ext x
    simp [S, ame43Valid_iff_exists_pair]
  have hcardS : S.card = 9 := by
    rw [hS, Finset.card_image_of_injective _ ame43Pair_injective]
    simp
  have hnorm_sq : ‖ame43State‖ ^ 2 = 1 := by
    calc
      ‖ame43State‖ ^ 2
          = ∑ x : Config 4 3, ‖ame43State x‖ ^ 2 := by
              simpa using (EuclideanSpace.norm_sq_eq ame43State)
      _ = ∑ x : Config 4 3, if ame43Valid x then ‖(1 / 3 : ℂ)‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro x _
            by_cases hx : ame43Valid x <;> simp [ame43State_apply, hx]
      _ = (S.card : ℝ) * ‖(1 / 3 : ℂ)‖ ^ 2 := by
            rw [← Finset.sum_filter (s := Finset.univ) (p := ame43Valid)
              (f := fun _ => ‖(1 / 3 : ℂ)‖ ^ 2)]
            simp [S, Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
            rw [hcardS]
            norm_num
  exact (isNormalized_iff_norm_sq_eq_one ame43State).2 hnorm_sq

private noncomputable def ame43Witness (π : Equiv.Perm (Fin 4)) (x : Config 2 3) : Config 4 3 :=
  Classical.choose
    (exists_ame43Valid_of_two (π.symm.injective.ne (by decide : (0 : Fin 4) ≠ 1)) (x 0) (x 1))

private lemma ame43Witness_spec (π : Equiv.Perm (Fin 4)) (x : Config 2 3) :
    ame43Valid (ame43Witness π x) ∧
      ame43Witness π x (π.symm 0) = x 0 ∧
      ame43Witness π x (π.symm 1) = x 1 :=
  Classical.choose_spec
    (exists_ame43Valid_of_two (π.symm.injective.ne (by decide : (0 : Fin 4) ≠ 1)) (x 0) (x 1))

private noncomputable def ame43Completion (π : Equiv.Perm (Fin 4)) (x : Config 2 3) : Config 2 3 :=
  fun j => ame43Witness π x (π.symm (rightIndex (m := 2) (n := 4) (by decide) j))

private lemma ame43Valid_permute_combine_iff
    (π : Equiv.Perm (Fin 4)) (x z : Config 2 3) :
    ame43Valid (permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x z)) ↔
      z = ame43Completion π x := by
  have hspec := ame43Witness_spec π x
  have h0 : permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x z) (π.symm 0) = x 0 := by
    have hL := combineFirst_leftIndex (n := 4) (d := 3) (m := 2) (by decide) x z 0
    simpa [permuteConfig, leftIndex] using hL
  have h1 : permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x z) (π.symm 1) = x 1 := by
    have hL := combineFirst_leftIndex (n := 4) (d := 3) (m := 2) (by decide) x z 1
    simpa [permuteConfig, leftIndex] using hL
  constructor
  · intro hvalid
    have hw : permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x z) =
        ame43Witness π x :=
      ame43Valid_eq_of_eq_two hvalid hspec.1
        (π.symm.injective.ne (by decide : (0 : Fin 4) ≠ 1))
        (h0.trans hspec.2.1.symm) (h1.trans hspec.2.2.symm)
    funext j
    have hR := combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) x z j
    have hEq := congrFun hw (π.symm (rightIndex (m := 2) (n := 4) (by decide) j))
    simpa [permuteConfig, ame43Completion, hR] using hEq
  · intro hz
    subst hz
    have hw : permuteConfig π
        (combineFirst (n := 4) (d := 3) 2 (by decide) x (ame43Completion π x)) =
        ame43Witness π x := by
      have hall : ∀ r : Fin 4,
          combineFirst (n := 4) (d := 3) 2 (by decide) x (ame43Completion π x) r =
            ame43Witness π x (π.symm r) := by
        intro r
        fin_cases r
        · simpa [leftIndex] using
            (combineFirst_leftIndex (n := 4) (d := 3) (m := 2) (by decide) x
              (ame43Completion π x) 0).trans hspec.2.1.symm
        · simpa [leftIndex] using
            (combineFirst_leftIndex (n := 4) (d := 3) (m := 2) (by decide) x
              (ame43Completion π x) 1).trans hspec.2.2.symm
        · simpa [rightIndex, ame43Completion] using
            combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) x
              (ame43Completion π x) 0
        · simpa [rightIndex, ame43Completion] using
            combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) x
              (ame43Completion π x) 1
      funext k
      simpa [permuteConfig] using hall (π k)
    rw [hw]
    exact hspec.1

private lemma ame43Completion_injective (π : Equiv.Perm (Fin 4)) :
    Function.Injective (ame43Completion π) := by
  intro x y hxy
  have hx : ame43Valid (permuteConfig π
      (combineFirst (n := 4) (d := 3) 2 (by decide) x (ame43Completion π x))) :=
    (ame43Valid_permute_combine_iff π x (ame43Completion π x)).2 rfl
  have hy : ame43Valid (permuteConfig π
      (combineFirst (n := 4) (d := 3) 2 (by decide) y (ame43Completion π x))) :=
    (ame43Valid_permute_combine_iff π y (ame43Completion π x)).2 hxy
  have h2 :
      permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x (ame43Completion π x))
        (π.symm 2) =
      permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) y (ame43Completion π x))
        (π.symm 2) := by
    have hRx := combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) x (ame43Completion π x) 0
    have hRy := combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) y (ame43Completion π x) 0
    simpa [permuteConfig, rightIndex] using hRx.trans hRy.symm
  have h3 :
      permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x (ame43Completion π x))
        (π.symm 3) =
      permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) y (ame43Completion π x))
        (π.symm 3) := by
    have hRx := combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) x (ame43Completion π x) 1
    have hRy := combineFirst_rightIndex (n := 4) (d := 3) (m := 2) (by decide) y (ame43Completion π x) 1
    simpa [permuteConfig, rightIndex] using hRx.trans hRy.symm
  have hw := ame43Valid_eq_of_eq_two hx hy
    (π.symm.injective.ne (by decide : (2 : Fin 4) ≠ 3)) h2 h3
  funext i
  have hLx := combineFirst_leftIndex (n := 4) (d := 3) (m := 2) (by decide) x (ame43Completion π x) i
  have hLy := combineFirst_leftIndex (n := 4) (d := 3) (m := 2) (by decide) y (ame43Completion π x) i
  have hEq := congrFun hw (π.symm (leftIndex (m := 2) (n := 4) (by decide) i))
  simpa [permuteConfig, hLx, hLy] using hEq

theorem ame_4_3_exists : ExistsAME 4 3 := by
  refine ⟨ame43State, ame43State_isNormalized, ?_⟩
  intro π
  apply hasMaximallyMixedFirstReduction_of_completion
    (n := 4) (d := 3) (m := 4 / 2) (hm := Nat.div_le_self 4 2)
    (ψ := permuteState π ame43State)
    (completion := ame43Completion π)
    (coeff := (1 / 3 : ℂ))
  · intro x z
    rw [permuteState_apply, ame43State_apply]
    by_cases h : z = ame43Completion π x
    · have hv := (ame43Valid_permute_combine_iff π x z).2 h
      rw [if_pos hv, if_pos h]
    · have hv : ¬ ame43Valid (permuteConfig π (combineFirst (n := 4) (d := 3) 2 (by decide) x z)) :=
        fun hv => h ((ame43Valid_permute_combine_iff π x z).1 hv)
      rw [if_neg hv, if_neg h]
  · exact ame43Completion_injective π
  · simp
    norm_num

end OpenProofs.OpenQuantumProblem35
