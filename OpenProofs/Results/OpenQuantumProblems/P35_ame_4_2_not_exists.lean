import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_4_2_not_exists`

Upstream: `OpenQuantumProblem35.ame_4_2_not_exists` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 739.
Proof idea: Higuchi-Sudbery nonexistence of an `AME(4, 2)` state via an exact four-qubit polynomial
identity (Rains shadow inequality at weight zero). For any four-qubit state `ψ`, define the
invariant `I₄ = ∑ x, (-1)^{wt(x)} ψ(x) ψ(flip x)` and for each subset `A ⊆ Fin 4` the subsystem
purity `P(A) = Tr(ρ_A^2)`. A pointwise one-qubit identity on `Fin 2`, multiplied over all four
qubits and summed over quadruples of basis states, yields
`I₄ * star I₄ = ∑ A : Finset (Fin 4), (-1)^|A| * P(A)`.
For an `AME(4, 2)` state, normalization gives `P(∅) = P(univ) = 1`, maximally mixed two-qubit
reductions give `P(A) = 1/4` for `|A| = 2` and `P(A) = 1/2` for `|A| = 1`, and complement symmetry
`P(Aᶜ) = P(A)` gives `P(A) = 1/2` for `|A| = 3`. Summing over the `16` subsets gives
`I₄ * star I₄ = -1/2`, contradicting `0 ≤ (I₄ * star I₄).re`.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

private def flip1 (u : Fin 2) : Fin 2 :=
  if u = 0 then 1 else 0

private def sgn1 (u : Fin 2) : ℂ :=
  if u = 0 then 1 else -1

private def flip4 (x : Config 4 2) : Config 4 2 :=
  fun i => flip1 (x i)

private def sgn4 (x : Config 4 2) : ℂ :=
  ∏ i : Fin 4, sgn1 (x i)

private def swapOn (A : Finset (Fin 4)) (a b : Config 4 2) : Config 4 2 :=
  fun i => if i ∈ A then b i else a i

private def purity (ψ : StateVector 4 2) (A : Finset (Fin 4)) : ℂ :=
  ∑ a : Config 4 2, ∑ b : Config 4 2,
    ψ a * ψ b * star (ψ (swapOn A a b)) * star (ψ (swapOn A b a))

private def inv4 (ψ : StateVector 4 2) : ℂ :=
  ∑ a : Config 4 2, sgn4 a * ψ a * ψ (flip4 a)

private def K1 (u v w t : Fin 2) : ℂ :=
  if v = flip1 u ∧ t = flip1 w then sgn1 u * sgn1 w else 0

private def M0 (u v w t : Fin 2) : ℂ :=
  if w = u ∧ t = v then 1 else 0

private def M1 (u v w t : Fin 2) : ℂ :=
  if w = v ∧ t = u then 1 else 0

private lemma star_sgn1 (u : Fin 2) : star (sgn1 u) = sgn1 u := by
  fin_cases u <;> simp [sgn1]

private lemma star_sgn4 (x : Config 4 2) : star (sgn4 x) = sgn4 x := by
  simp [sgn4, star_sgn1]

private lemma K1_eq (u v w t : Fin 2) :
    K1 u v w t = (-M1 u v w t) + M0 u v w t := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;>
    simp [K1, M0, M1, flip1, sgn1]

private lemma prod_K1_eq (a b c d : Config 4 2) :
    (∏ i : Fin 4, K1 (a i) (b i) (c i) (d i)) =
      if b = flip4 a ∧ d = flip4 c then sgn4 a * sgn4 c else 0 := by
  by_cases h : b = flip4 a ∧ d = flip4 c
  · rcases h with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    simp only [K1, flip4, and_self, ↓reduceIte, Finset.prod_mul_distrib, sgn4]
  · rw [if_neg h]
    have hex : ∃ i : Fin 4, ¬ (b i = flip1 (a i) ∧ d i = flip1 (c i)) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [K1, hi])

private lemma prod_M1_mul_M0_eq (A : Finset (Fin 4)) (a b c d : Config 4 2) :
    (∏ i ∈ A, M1 (a i) (b i) (c i) (d i)) * (∏ i ∈ Finset.univ \ A, M0 (a i) (b i) (c i) (d i)) =
      if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0 := by
  by_cases h : c = swapOn A a b ∧ d = swapOn A b a
  · rcases h with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    have h1 : (∏ i ∈ A, M1 (a i) (b i) (swapOn A a b i) (swapOn A b a i)) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i hi
      simp [M1, swapOn, hi]
    have h0 : (∏ i ∈ Finset.univ \ A, M0 (a i) (b i) (swapOn A a b i) (swapOn A b a i)) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i hi
      have hni : i ∉ A := (Finset.mem_sdiff.mp hi).2
      simp [M0, swapOn, hni]
    rw [h1, h0, mul_one]
  · rw [if_neg h]
    have hex : ∃ i : Fin 4, ¬ (c i = swapOn A a b i ∧ d i = swapOn A b a i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
    rcases hex with ⟨i, hi⟩
    by_cases hiA : i ∈ A
    · have h1 : (∏ j ∈ A, M1 (a j) (b j) (c j) (d j)) = 0 := by
        refine Finset.prod_eq_zero hiA ?_
        have hi' : ¬ (c i = b i ∧ d i = a i) := by simpa [swapOn, hiA] using hi
        simp [M1, hi']
      rw [h1, zero_mul]
    · have h0 : (∏ j ∈ Finset.univ \ A, M0 (a j) (b j) (c j) (d j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩) ?_
        have hi' : ¬ (c i = a i ∧ d i = b i) := by simpa [swapOn, hiA] using hi
        simp [M0, hi']
      rw [h0, mul_zero]

private lemma pointwise_kernel_identity (a b c d : Config 4 2) :
    (if b = flip4 a ∧ d = flip4 c then sgn4 a * sgn4 c else 0) =
      ∑ A : Finset (Fin 4),
        (-1 : ℂ) ^ A.card * (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0) := by
  rw [← prod_K1_eq]
  have h1 :
      (∏ i : Fin 4, K1 (a i) (b i) (c i) (d i)) =
        ∏ i ∈ (Finset.univ : Finset (Fin 4)),
          ((-M1 (a i) (b i) (c i) (d i)) + M0 (a i) (b i) (c i) (d i)) := by
    refine Finset.prod_congr rfl ?_
    intro i _
    exact K1_eq (a i) (b i) (c i) (d i)
  rw [h1, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin 4)).powerset = Finset.univ := by
    ext A
    simp
  rw [hpow]
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [Finset.prod_neg, mul_assoc, prod_M1_mul_M0_eq]

private lemma inv4_mul_star_eq (ψ : StateVector 4 2) :
    inv4 ψ * star (inv4 ψ) =
      ∑ A : Finset (Fin 4), (-1 : ℂ) ^ A.card * purity ψ A := by
  have hsum :
      (∑ a : Config 4 2, ∑ b : Config 4 2, ∑ c : Config 4 2, ∑ d : Config 4 2,
        (if b = flip4 a ∧ d = flip4 c then sgn4 a * sgn4 c else 0) *
          (ψ a * ψ b * star (ψ c) * star (ψ d))) =
      (∑ a : Config 4 2, ∑ b : Config 4 2, ∑ c : Config 4 2, ∑ d : Config 4 2,
        (∑ A : Finset (Fin 4),
          (-1 : ℂ) ^ A.card * (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0)) *
          (ψ a * ψ b * star (ψ c) * star (ψ d))) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [pointwise_kernel_identity]
  have hlhs :
      (∑ a : Config 4 2, ∑ b : Config 4 2, ∑ c : Config 4 2, ∑ d : Config 4 2,
        (if b = flip4 a ∧ d = flip4 c then sgn4 a * sgn4 c else 0) *
          (ψ a * ψ b * star (ψ c) * star (ψ d))) =
      inv4 ψ * star (inv4 ψ) := by
    have hstep1 :
        ∀ a b c : Config 4 2,
          (∑ d : Config 4 2,
            (if b = flip4 a ∧ d = flip4 c then sgn4 a * sgn4 c else 0) *
              (ψ a * ψ b * star (ψ c) * star (ψ d))) =
          if b = flip4 a then
            (sgn4 a * sgn4 c) * (ψ a * ψ b * star (ψ c) * star (ψ (flip4 c)))
          else 0 := by
      intro a b c
      by_cases hb : b = flip4 a
      · simp [hb]
      · simp [hb]
    simp_rw [hstep1]
    have hstep2 :
        ∀ a : Config 4 2,
          (∑ b : Config 4 2, ∑ c : Config 4 2,
            if b = flip4 a then
              (sgn4 a * sgn4 c) * (ψ a * ψ b * star (ψ c) * star (ψ (flip4 c)))
            else 0) =
          ∑ c : Config 4 2,
            (sgn4 a * ψ a * ψ (flip4 a)) * (sgn4 c * star (ψ c) * star (ψ (flip4 c))) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hstep2]
    rw [inv4, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [star_mul', star_sgn4]
  have hrhs :
      (∑ a : Config 4 2, ∑ b : Config 4 2, ∑ c : Config 4 2, ∑ d : Config 4 2,
        (∑ A : Finset (Fin 4),
          (-1 : ℂ) ^ A.card * (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0)) *
          (ψ a * ψ b * star (ψ c) * star (ψ d))) =
      ∑ A : Finset (Fin 4), (-1 : ℂ) ^ A.card * purity ψ A := by
    simp_rw [Finset.sum_mul]
    calc
      (∑ a : Config 4 2, ∑ b : Config 4 2, ∑ c : Config 4 2, ∑ d : Config 4 2,
          ∑ A : Finset (Fin 4),
            (-1 : ℂ) ^ A.card * (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0) *
              (ψ a * ψ b * star (ψ c) * star (ψ d)))
          = ∑ a : Config 4 2, ∑ b : Config 4 2, ∑ A : Finset (Fin 4),
              ∑ c : Config 4 2, ∑ d : Config 4 2,
                (-1 : ℂ) ^ A.card *
                  (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0) *
                  (ψ a * ψ b * star (ψ c) * star (ψ d)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            trans (∑ c : Config 4 2, ∑ A : Finset (Fin 4), ∑ d : Config 4 2,
              (-1 : ℂ) ^ A.card *
                (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0) *
                (ψ a * ψ b * star (ψ c) * star (ψ d)))
            · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ a : Config 4 2, ∑ b : Config 4 2, ∑ A : Finset (Fin 4),
            (-1 : ℂ) ^ A.card *
              (ψ a * ψ b * star (ψ (swapOn A a b)) * star (ψ (swapOn A b a))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun A _ => ?_
            have hcd :
                ∀ c : Config 4 2,
                  (∑ d : Config 4 2,
                    (-1 : ℂ) ^ A.card *
                      (if c = swapOn A a b ∧ d = swapOn A b a then (1 : ℂ) else 0) *
                      (ψ a * ψ b * star (ψ c) * star (ψ d))) =
                  if c = swapOn A a b then
                    (-1 : ℂ) ^ A.card *
                      (ψ a * ψ b * star (ψ c) * star (ψ (swapOn A b a)))
                  else 0 := by
              intro c
              by_cases hc : c = swapOn A a b
              · simp [hc]
              · simp [hc]
            simp_rw [hcd]
            simp
      _ = ∑ A : Finset (Fin 4), (-1 : ℂ) ^ A.card * purity ψ A := by
            trans (∑ a : Config 4 2, ∑ A : Finset (Fin 4), ∑ b : Config 4 2,
              (-1 : ℂ) ^ A.card *
                (ψ a * ψ b * star (ψ (swapOn A a b)) * star (ψ (swapOn A b a))))
            · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [purity, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
  exact hlhs.symm.trans (hsum.trans hrhs)

private lemma purity_compl (ψ : StateVector 4 2) (A : Finset (Fin 4)) :
    purity ψ Aᶜ = purity ψ A := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : swapOn Aᶜ a b = swapOn A b a := by
    funext i
    by_cases hi : i ∈ A <;> simp [swapOn, hi]
  have h2 : swapOn Aᶜ b a = swapOn A a b := by
    funext i
    by_cases hi : i ∈ A <;> simp [swapOn, hi]
  rw [h1, h2]
  ring

private lemma sum_mul_star_eq_one_of_isNormalized {ψ : StateVector 4 2} (hψ : IsNormalized ψ) :
    (∑ a : Config 4 2, ψ a * star (ψ a)) = 1 := by
  have hnorm : ‖ψ‖ ^ 2 = 1 := (isNormalized_iff_norm_sq_eq_one ψ).mp hψ
  have hsum : (∑ a : Config 4 2, ‖ψ a‖ ^ 2) = 1 := by
    simpa [EuclideanSpace.norm_sq_eq] using hnorm
  calc
    (∑ a : Config 4 2, ψ a * star (ψ a))
        = ∑ a : Config 4 2, ((‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simpa [RCLike.star_def] using (RCLike.mul_conj (ψ a))
    _ = ((∑ a : Config 4 2, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          rfl
    _ = 1 := by
          rw [hsum]
          norm_num

private lemma purity_empty {ψ : StateVector 4 2} (hψ : IsNormalized ψ) :
    purity ψ ∅ = 1 := by
  have hswap : ∀ a b : Config 4 2, swapOn ∅ a b = a := by
    intro a b
    funext i
    simp [swapOn]
  have h1 := sum_mul_star_eq_one_of_isNormalized hψ
  calc
    purity ψ ∅
        = ∑ a : Config 4 2, ∑ b : Config 4 2, (ψ a * star (ψ a)) * (ψ b * star (ψ b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hswap a b, hswap b a]
          ring
    _ = (∑ a : Config 4 2, ψ a * star (ψ a)) * (∑ b : Config 4 2, ψ b * star (ψ b)) := by
          rw [Finset.sum_mul_sum]
    _ = 1 := by
          rw [h1, mul_one]

private def combineFirstEquiv : Config 2 2 × Config 2 2 ≃ Config 4 2 where
  toFun p := combineFirst (n := 4) (d := 2) 2 (by decide) p.1 p.2
  invFun a :=
    (fun i => a (leftIndex (m := 2) (n := 4) (by decide) i),
      fun j => a (rightIndex (m := 2) (n := 4) (by decide) j))
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp [combineFirst_leftIndex, combineFirst_rightIndex]
  right_inv a := by
    funext i
    by_cases hi : i.1 < 2
    · simp [combineFirst, leftIndex, hi]
    · simp only [combineFirst, hi, ↓reduceDIte]
      exact congrArg a (Fin.ext (by simp [rightIndex]; omega))

private def permuteConfigEquiv (π : Equiv.Perm (Fin 4)) : Config 4 2 ≃ Config 4 2 where
  toFun := permuteConfig π
  invFun := permuteConfig π.symm
  left_inv x := by
    funext i
    simp [permuteConfig]
  right_inv x := by
    funext i
    simp [permuteConfig]

private def splitEquiv (π : Equiv.Perm (Fin 4)) : Config 2 2 × Config 2 2 ≃ Config 4 2 :=
  combineFirstEquiv.trans (permuteConfigEquiv π)

private lemma exists_perm_of_card_two {A : Finset (Fin 4)} (hA : A.card = 2) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i : Fin 4, i ∈ A ↔ (π i).1 < 2 := by
  have h1 : Fintype.card {i : Fin 4 // i ∈ A} = 2 := by
    simpa using hA
  have h2 : Fintype.card {i : Fin 4 // i ∉ A} = 2 := by
    simp [hA]
  let e1 : {i : Fin 4 // i ∈ A} ≃ Fin 2 := Fintype.equivFinOfCardEq h1
  let e2 : {i : Fin 4 // i ∉ A} ≃ Fin 2 := Fintype.equivFinOfCardEq h2
  let π : Equiv.Perm (Fin 4) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e1 e2).trans finSumFinEquiv)
  refine ⟨π, ?_⟩
  intro i
  by_cases hi : i ∈ A
  · have hpi : π i = finSumFinEquiv (m := 2) (n := 2) (Sum.inl (e1 ⟨i, hi⟩)) := by
      simp [π, hi]
    rw [hpi, finSumFinEquiv_apply_left]
    simpa [hi] using (e1 ⟨i, hi⟩).isLt
  · have hpi : π i = finSumFinEquiv (m := 2) (n := 2) (Sum.inr (e2 ⟨i, hi⟩)) := by
      simp [π, hi]
    rw [hpi, finSumFinEquiv_apply_right]
    simp [hi]

private lemma swapOn_splitEquiv_of_card_two {A : Finset (Fin 4)} {π : Equiv.Perm (Fin 4)}
    (hπ : ∀ i : Fin 4, i ∈ A ↔ (π i).1 < 2) (x z y w : Config 2 2) :
    swapOn A (splitEquiv π (x, z)) (splitEquiv π (y, w)) = splitEquiv π (y, z) := by
  funext i
  by_cases hi : i ∈ A
  · have hlt : (π i).1 < 2 := (hπ i).mp hi
    simp [swapOn, hi, splitEquiv, combineFirstEquiv, permuteConfigEquiv, permuteConfig,
      combineFirst, hlt]
  · have hnot : ¬ (π i).1 < 2 := fun hlt => hi ((hπ i).mpr hlt)
    simp [swapOn, hi, splitEquiv, combineFirstEquiv, permuteConfigEquiv, permuteConfig,
      combineFirst, hnot]

private lemma purity_card_two {ψ : StateVector 4 2} (hψ : IsAME ψ)
    {A : Finset (Fin 4)} (hA : A.card = 2) :
    purity ψ A = 1 / 4 := by
  rcases exists_perm_of_card_two hA with ⟨π, hπ⟩
  have hred :
      reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) =
        maximallyMixed 2 2 := by
    simpa [HasMaximallyMixedFirstReduction] using hψ.2 π
  have hpurity :
      purity ψ A =
        ∑ x : Config 2 2, ∑ y : Config 2 2,
          reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) x y *
            reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) y x := by
    unfold purity
    rw [← (splitEquiv π).sum_comp]
    simp_rw [← (splitEquiv π).sum_comp, Fintype.sum_prod_type]
    calc
      (∑ x : Config 2 2, ∑ z : Config 2 2, ∑ y : Config 2 2, ∑ w : Config 2 2,
          ψ (splitEquiv π (x, z)) * ψ (splitEquiv π (y, w)) *
            star (ψ (swapOn A (splitEquiv π (x, z)) (splitEquiv π (y, w)))) *
            star (ψ (swapOn A (splitEquiv π (y, w)) (splitEquiv π (x, z)))))
          = ∑ x : Config 2 2, ∑ y : Config 2 2, ∑ z : Config 2 2, ∑ w : Config 2 2,
              (permuteState π ψ (combineFirst (n := 4) (d := 2) 2 (by decide) x z) *
                star (permuteState π ψ (combineFirst (n := 4) (d := 2) 2 (by decide) y z))) *
              (permuteState π ψ (combineFirst (n := 4) (d := 2) 2 (by decide) y w) *
                star (permuteState π ψ (combineFirst (n := 4) (d := 2) 2 (by decide) x w))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
              Finset.sum_congr rfl fun w _ => ?_
            rw [swapOn_splitEquiv_of_card_two hπ x z y w,
              swapOn_splitEquiv_of_card_two hπ y w x z]
            simp only [splitEquiv, Equiv.trans_apply, combineFirstEquiv, permuteConfigEquiv,
              Equiv.coe_fn_mk, permuteState_apply]
            ring
      _ = ∑ x : Config 2 2, ∑ y : Config 2 2,
            reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) x y *
              reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) y x := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [reducedDensityFirst, reducedDensityFirst, Finset.sum_mul_sum]
  rw [hpurity, hred]
  have hterm :
      ∀ x : Config 2 2,
        (∑ y : Config 2 2, maximallyMixed 2 2 x y * maximallyMixed 2 2 y x) =
          ((4 : ℂ)⁻¹) * ((4 : ℂ)⁻¹) := by
    intro x
    have hcard : (Fintype.card (Config 2 2) : ℂ) = 4 := by
      rw [card_config]
      norm_num
    simp_rw [maximallyMixed_apply, hcard]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [Ne.symm hyx]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, card_config, nsmul_eq_mul]
  norm_num

private def swapFirst (x y : Config 2 2) : Config 2 2 :=
  fun j => if j = 0 then y 0 else x 1

private lemma swapOn_singleton_splitEquiv {k : Fin 4} {π : Equiv.Perm (Fin 4)}
    (hπ : π k = 0) (x z y w : Config 2 2) :
    swapOn ({k} : Finset (Fin 4)) (splitEquiv π (x, z)) (splitEquiv π (y, w)) =
      splitEquiv π (swapFirst x y, z) := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [swapOn, splitEquiv, combineFirstEquiv, permuteConfigEquiv, permuteConfig,
      combineFirst, hπ, swapFirst]
  · have hne0 : π i ≠ 0 := by
      intro h0
      exact hik (π.injective (h0.trans hπ.symm))
    by_cases hlt : (π i).1 < 2
    · have h1 : (⟨(π i).1, hlt⟩ : Fin 2) = 1 := by
        apply Fin.ext
        have hne : (π i).1 ≠ 0 := fun h0 => hne0 (Fin.ext h0)
        change (π i).1 = 1
        omega
      simp [swapOn, hik, splitEquiv, combineFirstEquiv, permuteConfigEquiv, permuteConfig,
        combineFirst, hlt, h1, swapFirst]
    · simp [swapOn, hik, splitEquiv, combineFirstEquiv, permuteConfigEquiv, permuteConfig,
        combineFirst, hlt]

private lemma eq_swapFirst_iff (x y : Config 2 2) :
    x = swapFirst x y ↔ x 0 = y 0 := by
  constructor
  · intro h
    simpa [swapFirst] using congrFun h 0
  · intro h
    funext j
    fin_cases j
    · simpa [swapFirst] using h
    · simp [swapFirst]

private lemma purity_singleton {ψ : StateVector 4 2} (hψ : IsAME ψ) (k : Fin 4) :
    purity ψ ({k} : Finset (Fin 4)) = 1 / 2 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap k 0
  have hπ : π k = 0 := Equiv.swap_apply_left k 0
  have hred :
      reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) =
        maximallyMixed 2 2 := by
    simpa [HasMaximallyMixedFirstReduction] using hψ.2 π
  have hpurity :
      purity ψ ({k} : Finset (Fin 4)) =
        ∑ x : Config 2 2, ∑ y : Config 2 2,
          reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) x (swapFirst x y) *
            reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) y (swapFirst y x) := by
    unfold purity
    rw [← (splitEquiv π).sum_comp]
    simp_rw [← (splitEquiv π).sum_comp, Fintype.sum_prod_type]
    calc
      (∑ x : Config 2 2, ∑ z : Config 2 2, ∑ y : Config 2 2, ∑ w : Config 2 2,
          ψ (splitEquiv π (x, z)) * ψ (splitEquiv π (y, w)) *
            star (ψ (swapOn ({k} : Finset (Fin 4)) (splitEquiv π (x, z)) (splitEquiv π (y, w)))) *
            star (ψ (swapOn ({k} : Finset (Fin 4)) (splitEquiv π (y, w)) (splitEquiv π (x, z)))))
          = ∑ x : Config 2 2, ∑ y : Config 2 2, ∑ z : Config 2 2, ∑ w : Config 2 2,
              (permuteState π ψ (combineFirst (n := 4) (d := 2) 2 (by decide) x z) *
                star (permuteState π ψ
                  (combineFirst (n := 4) (d := 2) 2 (by decide) (swapFirst x y) z))) *
              (permuteState π ψ (combineFirst (n := 4) (d := 2) 2 (by decide) y w) *
                star (permuteState π ψ
                  (combineFirst (n := 4) (d := 2) 2 (by decide) (swapFirst y x) w))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
              Finset.sum_congr rfl fun w _ => ?_
            rw [swapOn_singleton_splitEquiv hπ x z y w,
              swapOn_singleton_splitEquiv hπ y w x z]
            simp only [splitEquiv, Equiv.trans_apply, combineFirstEquiv, permuteConfigEquiv,
              Equiv.coe_fn_mk, permuteState_apply]
            ring
      _ = ∑ x : Config 2 2, ∑ y : Config 2 2,
            reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) x (swapFirst x y) *
              reducedDensityFirst (n := 4) (d := 2) 2 (by decide) (permuteState π ψ) y (swapFirst y x) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [reducedDensityFirst, reducedDensityFirst, Finset.sum_mul_sum]
  rw [hpurity, hred]
  have hcard : (Fintype.card (Config 2 2) : ℂ) = 4 := by
    rw [card_config]
    norm_num
  have hsum_eq :
      (∑ x : Config 2 2, ∑ y : Config 2 2,
          maximallyMixed 2 2 x (swapFirst x y) * maximallyMixed 2 2 y (swapFirst y x)) =
        ∑ x : Config 2 2, ∑ y : Config 2 2,
          if x 0 = y 0 then ((4 : ℂ)⁻¹ * (4 : ℂ)⁻¹) else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [maximallyMixed_apply, maximallyMixed_apply, hcard]
    simp only [eq_swapFirst_iff]
    by_cases h0 : x 0 = y 0
    · simp [h0]
    · have h0' : y 0 ≠ x 0 := Ne.symm h0
      simp [h0, h0']
  rw [hsum_eq]
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp_rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv]
  norm_num

private noncomputable def valOfCard (k : ℕ) : ℂ :=
  if k = 0 ∨ k = 4 then 1 else if k = 1 ∨ k = 3 then 1 / 2 else 1 / 4

private lemma purity_eq_valOfCard {ψ : StateVector 4 2} (hψ : IsAME ψ) (A : Finset (Fin 4)) :
    purity ψ A = valOfCard A.card := by
  have hle : A.card ≤ 4 := by
    simpa using Finset.card_le_univ A
  match h : A.card with
  | 0 =>
      have hA : A = ∅ := Finset.card_eq_zero.mp h
      rw [hA, purity_empty hψ.1]
      simp [valOfCard]
  | 1 =>
      rcases Finset.card_eq_one.mp h with ⟨k, rfl⟩
      rw [purity_singleton hψ k]
      simp [valOfCard]
  | 2 =>
      rw [purity_card_two hψ h]
      simp [valOfCard]
  | 3 =>
      have hc : Aᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, h]
      rcases Finset.card_eq_one.mp hc with ⟨k, hk⟩
      rw [← purity_compl, hk, purity_singleton hψ k]
      simp [valOfCard]
  | 4 =>
      have hc : Aᶜ = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_compl, Fintype.card_fin, h])
      rw [← purity_compl, hc, purity_empty hψ.1]
      simp [valOfCard]
  | n + 5 =>
      omega

private lemma alternating_valOfCard_sum :
    (∑ A : Finset (Fin 4), (-1 : ℂ) ^ A.card * valOfCard A.card) = -(1 / 2 : ℂ) := by
  have hmap : ∀ A ∈ (Finset.univ : Finset (Finset (Fin 4))), A.card ∈ Finset.range 5 := by
    intro A _
    have hle : A.card ≤ 4 := by simpa using Finset.card_le_univ A
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber :
      ∀ k ∈ Finset.range 5,
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) => A.card = k),
            (-1 : ℂ) ^ A.card * valOfCard A.card) =
          (Nat.choose 4 k : ℂ) * ((-1 : ℂ) ^ k * valOfCard k) := by
    intro k _
    have hset :
        (Finset.univ.filter (fun A : Finset (Fin 4) => A.card = k)) =
          (Finset.univ : Finset (Fin 4)).powersetCard k := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hset]
    have hcongr :
        (∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard k,
            (-1 : ℂ) ^ A.card * valOfCard A.card) =
          ∑ _A ∈ (Finset.univ : Finset (Fin 4)).powersetCard k,
            (-1 : ℂ) ^ k * valOfCard k := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfiber]
  have h42 : Nat.choose 4 2 = 6 := by decide
  simp [Finset.sum_range_succ, valOfCard, h42]
  norm_num

theorem ame_4_2_not_exists : ¬ ExistsAME 4 2 := by
  rintro ⟨ψ, hψ⟩
  have hid : inv4 ψ * star (inv4 ψ) = -(1 / 2 : ℂ) := by
    rw [inv4_mul_star_eq]
    calc
      (∑ A : Finset (Fin 4), (-1 : ℂ) ^ A.card * purity ψ A)
          = ∑ A : Finset (Fin 4), (-1 : ℂ) ^ A.card * valOfCard A.card := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [purity_eq_valOfCard hψ A]
      _ = -(1 / 2 : ℂ) := alternating_valOfCard_sum
  have hre : (inv4 ψ * star (inv4 ψ)).re = -(1 / 2 : ℝ) := by
    simpa using congrArg Complex.re hid
  have hnonneg : 0 ≤ (inv4 ψ * star (inv4 ψ)).re := by
    have hmul : inv4 ψ * star (inv4 ψ) = ((‖inv4 ψ‖ ^ 2 : ℝ) : ℂ) := by
      simpa [RCLike.star_def] using (RCLike.mul_conj (inv4 ψ))
    rw [hmul, Complex.ofReal_re]
    exact sq_nonneg _
  linarith

end OpenProofs.OpenQuantumProblem35
