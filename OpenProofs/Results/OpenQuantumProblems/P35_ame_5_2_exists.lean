import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_5_2_exists`

Upstream: `OpenQuantumProblem35.ame_5_2_exists` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 727.
Proof idea: Construct the 5-qubit cyclic graph state (`C_5` graph state), whose computational-basis
amplitudes are `± 1 / √32` with signs given by the parity of `x₀x₁ + x₁x₂ + x₂x₃ + x₃x₄ + x₄x₀`.
Every amplitude has squared norm `1 / 32` across all `32` basis strings, giving unit `L²` norm.
For any permutation `π` of the five qubits, tracing out the last three qubits yields diagonal
entries `8 / 32 = 1 / 4`, while for any two distinct 2-qubit configurations `x ≠ y`, the two
corresponding 5-qubit configurations differ on a nonempty subset of `{π⁻¹ 0, π⁻¹ 1}`; in `C_5`
there is always a third vertex `k ∉ {π⁻¹ 0, π⁻¹ 1}` with exactly one neighbor in that difference
set, so flipping qubit `k` defines an involution on the traced-out 3-qubit configurations that
negates every summand, forcing all off-diagonal entries to vanish.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

private def flipBit (b : Fin 2) : Fin 2 :=
  if b = 0 then 1 else 0

private lemma flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

private def flipAt (k : Fin 5) (w : Config 5 2) : Config 5 2 :=
  Function.update w k (flipBit (w k))

private def c5Par5 (a0 a1 a2 a3 a4 : Fin 2) : Bool :=
  xor (xor (xor (xor ((a0 == 1) && (a1 == 1)) ((a1 == 1) && (a2 == 1)))
    ((a2 == 1) && (a3 == 1))) ((a3 == 1) && (a4 == 1))) ((a4 == 1) && (a0 == 1))

private def c5Parity (x : Config 5 2) : Bool :=
  c5Par5 (x 0) (x 1) (x 2) (x 3) (x 4)

private def c5Sign (x : Config 5 2) : ℂ :=
  if c5Parity x then -1 else 1

private noncomputable def c5GraphState : StateVector 5 2 :=
  mkStateVector fun x => c5Sign x * uniformCoeff 32

private lemma c5GraphState_apply (x : Config 5 2) :
    c5GraphState x = c5Sign x * uniformCoeff 32 := by
  rw [c5GraphState, mkStateVector_apply]

private lemma c5Sign_norm (x : Config 5 2) : ‖c5Sign x‖ = 1 := by
  unfold c5Sign
  split_ifs <;> simp

private lemma c5Sign_star (x : Config 5 2) : star (c5Sign x) = c5Sign x := by
  unfold c5Sign
  split_ifs <;> simp

private lemma c5Sign_mul_self (x : Config 5 2) : c5Sign x * c5Sign x = 1 := by
  unfold c5Sign
  split_ifs <;> simp

private lemma c5Sign_mul (x y : Config 5 2) :
    c5Sign x * c5Sign y = if xor (c5Parity x) (c5Parity y) then (-1 : ℂ) else 1 := by
  unfold c5Sign
  cases c5Parity x <;> cases c5Parity y <;> norm_num

private lemma c5Par5_flip0 (a0 a1 a2 a3 a4 : Fin 2) :
    c5Par5 (flipBit a0) a1 a2 a3 a4 =
      xor (c5Par5 a0 a1 a2 a3 a4) (xor (a4 == 1) (a1 == 1)) := by
  decide +revert

private lemma c5Par5_flip1 (a0 a1 a2 a3 a4 : Fin 2) :
    c5Par5 a0 (flipBit a1) a2 a3 a4 =
      xor (c5Par5 a0 a1 a2 a3 a4) (xor (a0 == 1) (a2 == 1)) := by
  decide +revert

private lemma c5Par5_flip2 (a0 a1 a2 a3 a4 : Fin 2) :
    c5Par5 a0 a1 (flipBit a2) a3 a4 =
      xor (c5Par5 a0 a1 a2 a3 a4) (xor (a1 == 1) (a3 == 1)) := by
  decide +revert

private lemma c5Par5_flip3 (a0 a1 a2 a3 a4 : Fin 2) :
    c5Par5 a0 a1 a2 (flipBit a3) a4 =
      xor (c5Par5 a0 a1 a2 a3 a4) (xor (a2 == 1) (a4 == 1)) := by
  decide +revert

private lemma c5Par5_flip4 (a0 a1 a2 a3 a4 : Fin 2) :
    c5Par5 a0 a1 a2 a3 (flipBit a4) =
      xor (c5Par5 a0 a1 a2 a3 a4) (xor (a3 == 1) (a0 == 1)) := by
  decide +revert

private lemma c5Parity_flipAt (k : Fin 5) (w : Config 5 2) :
    c5Parity (flipAt k w) = xor (c5Parity w) (xor (w (k - 1) == 1) (w (k + 1) == 1)) := by
  fin_cases k
  · simpa [c5Parity, flipAt, show (-1 : Fin 5) = 4 from rfl] using
      c5Par5_flip0 (w 0) (w 1) (w 2) (w 3) (w 4)
  · simpa [c5Parity, flipAt] using c5Par5_flip1 (w 0) (w 1) (w 2) (w 3) (w 4)
  · simpa [c5Parity, flipAt] using c5Par5_flip2 (w 0) (w 1) (w 2) (w 3) (w 4)
  · simpa [c5Parity, flipAt] using c5Par5_flip3 (w 0) (w 1) (w 2) (w 3) (w 4)
  · simpa [c5Parity, flipAt] using c5Par5_flip4 (w 0) (w 1) (w 2) (w 3) (w 4)

private lemma bool_xor_rearrange (a b c d e f : Bool) :
    xor (xor a (xor b c)) (xor d (xor e f)) =
      xor (xor a d) (xor (xor b e) (xor c f)) := by
  decide +revert

private lemma fin2_xor_beq_one (a b : Fin 2) :
    xor (a == 1) (b == 1) = (a != b) := by
  decide +revert

private lemma exists_good_flip (u v : Fin 5) (huv : u ≠ v) (du dv : Bool)
    (h : du = true ∨ dv = true) :
    ∃ k : Fin 5, k ≠ u ∧ k ≠ v ∧
      xor (if k - 1 = u then du else if k - 1 = v then dv else false)
          (if k + 1 = u then du else if k + 1 = v then dv else false) = true := by
  revert u v huv du dv h
  decide

private def flipConfig3 (j : Fin 3) : Equiv.Perm (Config 3 2) where
  toFun z := Function.update z j (flipBit (z j))
  invFun z := Function.update z j (flipBit (z j))
  left_inv z := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [flipBit_flipBit]
    · simp [hi]
  right_inv z := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [flipBit_flipBit]
    · simp [hi]

private lemma permuteConfig_combineFirst_flipConfig3
    (π : Equiv.Perm (Fin 5)) (x : Config 2 2) (z : Config 3 2)
    (k : Fin 5) (hk0 : k ≠ π.symm 0) (hk1 : k ≠ π.symm 1) :
    let hge : 2 ≤ (π k).val := by
      have hne0 : π k ≠ 0 := fun h => hk0 (by simpa using congrArg π.symm h)
      have hne1 : π k ≠ 1 := fun h => hk1 (by simpa using congrArg π.symm h)
      have h0 : (π k).val ≠ 0 := fun h => hne0 (Fin.ext h)
      have h1 : (π k).val ≠ 1 := fun h => hne1 (Fin.ext h)
      omega
    let j : Fin 3 := ⟨(π k).val - 2, by omega⟩
    permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x (flipConfig3 j z)) =
      flipAt k (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) := by
  intro hge j
  funext i
  by_cases hik : i = k
  · subst hik
    have hnot : ¬ (π i).val < 2 := by omega
    simp [permuteConfig, combineFirst, flipAt, flipConfig3, hnot, j]
  · have hpi_ne : π i ≠ π k := fun h => hik (π.injective h)
    by_cases hlt : (π i).val < 2
    · simp [permuteConfig, combineFirst, flipAt, hik, hlt]
    · have hj_ne : (⟨(π i).val - 2, by omega⟩ : Fin 3) ≠ j := by
        intro hEq
        have hval : (π i).val - 2 = (π k).val - 2 := congrArg Fin.val hEq
        have hval_eq : (π i).val = (π k).val := by omega
        exact hpi_ne (Fin.ext hval_eq)
      simp [permuteConfig, combineFirst, flipAt, flipConfig3, hik, hlt, hj_ne]

private lemma c5GraphState_isNormalized : IsNormalized c5GraphState := by
  have hnorm_sq : ‖c5GraphState‖ ^ 2 = 1 := by
    calc
      ‖c5GraphState‖ ^ 2 = ∑ x : Config 5 2, ‖c5GraphState x‖ ^ 2 := by
        simpa using (EuclideanSpace.norm_sq_eq c5GraphState)
      _ = ∑ _x : Config 5 2, ((32 : ℝ)⁻¹) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [c5GraphState_apply, norm_mul, c5Sign_norm, one_mul, uniformCoeff_norm_sq]
        norm_num
      _ = (Fintype.card (Config 5 2) : ℝ) * ((32 : ℝ)⁻¹) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
        rw [card_config]
        norm_num
  exact (isNormalized_iff_norm_sq_eq_one c5GraphState).2 hnorm_sq

private lemma c5GraphState_reducedDensity_entry
    (π : Equiv.Perm (Fin 5)) (x y : Config 2 2) :
    reducedDensityFirst (n := 5) (d := 2) 2 (by decide) (permuteState π c5GraphState) x y =
      ((32 : ℂ)⁻¹) * ∑ z : Config 3 2,
        c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
          c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) y z)) := by
  rw [reducedDensityFirst, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [permuteState_apply, permuteState_apply, c5GraphState_apply, c5GraphState_apply]
  rw [star_mul', c5Sign_star]
  have hu : uniformCoeff 32 * star (uniformCoeff 32) = ((32 : ℂ)⁻¹) := by
    simpa using uniformCoeff_mul_star 32
  calc
    c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
        uniformCoeff 32 *
      (c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) y z)) *
        star (uniformCoeff 32))
        = (uniformCoeff 32 * star (uniformCoeff 32)) *
            (c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
              c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) y z))) := by
            ring
    _ = ((32 : ℂ)⁻¹) *
          (c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
            c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) y z))) := by
          rw [hu]

private lemma c5Sign_sum_eq_zero_of_ne
    (π : Equiv.Perm (Fin 5)) {x y : Config 2 2} (hxy : x ≠ y) :
    (∑ z : Config 3 2,
      c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
        c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) y z))) = 0 := by
  let u : Fin 5 := π.symm 0
  let v : Fin 5 := π.symm 1
  have huv : u ≠ v := by
    intro h
    have h01 : (0 : Fin 5) = 1 := by
      simpa [u, v] using congrArg π h
    exact absurd h01 (by decide)
  let du : Bool := (x 0 != y 0)
  let dv : Bool := (x 1 != y 1)
  have hdiff_ne : du = true ∨ dv = true := by
    by_contra h
    push Not at h
    apply hxy
    funext i
    fin_cases i
    · have h0 : (x 0 != y 0) = false := by
        cases hdu : (x 0 != y 0)
        · rfl
        · exact False.elim (h.1 hdu)
      simpa [bne_eq_false_iff_eq] using h0
    · have h1 : (x 1 != y 1) = false := by
        cases hdv : (x 1 != y 1)
        · rfl
        · exact False.elim (h.2 hdv)
      simpa [bne_eq_false_iff_eq] using h1
  rcases exists_good_flip u v huv du dv hdiff_ne with ⟨k, hku, hkv, hgood⟩
  have hge : 2 ≤ (π k).val := by
    have hne0 : π k ≠ 0 := fun h => hku (by simpa [u] using congrArg π.symm h)
    have hne1 : π k ≠ 1 := fun h => hkv (by simpa [v] using congrArg π.symm h)
    have h0 : (π k).val ≠ 0 := fun h => hne0 (Fin.ext h)
    have h1 : (π k).val ≠ 1 := fun h => hne1 (Fin.ext h)
    omega
  let j : Fin 3 := ⟨(π k).val - 2, by omega⟩
  let w1 : Config 3 2 → Config 5 2 :=
    fun z => permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)
  let w2 : Config 3 2 → Config 5 2 :=
    fun z => permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) y z)
  have hcoord : ∀ (z : Config 3 2) (i : Fin 5),
      xor ((w1 z i) == 1) ((w2 z i) == 1) =
        if i = u then du else if i = v then dv else false := by
    intro z i
    by_cases hiu : i = u
    · subst hiu
      have hpi : π u = 0 := by simp [u]
      have hw1 : w1 z u = x 0 := by
        simp [w1, permuteConfig, combineFirst, hpi]
      have hw2 : w2 z u = y 0 := by
        simp [w2, permuteConfig, combineFirst, hpi]
      simp [hw1, hw2, du, fin2_xor_beq_one]
    · by_cases hiv : i = v
      · subst hiv
        have hpi : π v = 1 := by simp [v]
        have hw1 : w1 z v = x 1 := by
          simp [w1, permuteConfig, combineFirst, hpi]
        have hw2 : w2 z v = y 1 := by
          simp [w2, permuteConfig, combineFirst, hpi]
        simp [hw1, hw2, hiu, dv, fin2_xor_beq_one]
      · have hne0 : π i ≠ 0 := fun h => hiu (by simpa [u] using congrArg π.symm h)
        have hne1 : π i ≠ 1 := fun h => hiv (by simpa [v] using congrArg π.symm h)
        have h0 : (π i).val ≠ 0 := fun h => hne0 (Fin.ext h)
        have h1 : (π i).val ≠ 1 := fun h => hne1 (Fin.ext h)
        have hnot : ¬ (π i).val < 2 := by omega
        have heq : w1 z i = w2 z i := by
          simp [w1, w2, permuteConfig, combineFirst, hnot]
        simp [hiu, hiv, heq]
  let f : Config 3 2 → ℂ := fun z => c5Sign (w1 z) * c5Sign (w2 z)
  have hneg : ∀ z : Config 3 2, f (flipConfig3 j z) = -f z := by
    intro z
    have hf1 : w1 (flipConfig3 j z) = flipAt k (w1 z) :=
      permuteConfig_combineFirst_flipConfig3 π x z k hku hkv
    have hf2 : w2 (flipConfig3 j z) = flipAt k (w2 z) :=
      permuteConfig_combineFirst_flipConfig3 π y z k hku hkv
    have hpar :
        xor (c5Parity (w1 (flipConfig3 j z))) (c5Parity (w2 (flipConfig3 j z))) =
          !(xor (c5Parity (w1 z)) (c5Parity (w2 z))) := by
      rw [hf1, hf2, c5Parity_flipAt, c5Parity_flipAt, bool_xor_rearrange,
        hcoord z (k - 1), hcoord z (k + 1), hgood]
      cases xor (c5Parity (w1 z)) (c5Parity (w2 z)) <;> rfl
    dsimp only [f]
    rw [c5Sign_mul, c5Sign_mul, hpar]
    cases xor (c5Parity (w1 z)) (c5Parity (w2 z)) <;> norm_num
  have hsum : (∑ z : Config 3 2, f z) = -(∑ z : Config 3 2, f z) := by
    calc
      ∑ z : Config 3 2, f z = ∑ z : Config 3 2, f (flipConfig3 j z) :=
        (Equiv.sum_comp (flipConfig3 j) f).symm
      _ = ∑ z : Config 3 2, (-f z) := Finset.sum_congr rfl (fun z _ => hneg z)
      _ = -(∑ z : Config 3 2, f z) := Finset.sum_neg_distrib (f := f)
  have h2 : (2 : ℂ) * (∑ z : Config 3 2, f z) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma c5GraphState_hasMaximallyMixedFirstReduction (π : Equiv.Perm (Fin 5)) :
    HasMaximallyMixedFirstReduction (n := 5) (d := 2) 2 (by decide)
      (permuteState π c5GraphState) := by
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [c5GraphState_reducedDensity_entry, maximallyMixed_apply]
  by_cases hxy : x = y
  · subst hxy
    have hsum :
        (∑ z : Config 3 2,
          c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
            c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z))) = 8 := by
      calc
        (∑ z : Config 3 2,
          c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)) *
            c5Sign (permuteConfig π (combineFirst (n := 5) (d := 2) 2 (by decide) x z)))
            = ∑ _z : Config 3 2, (1 : ℂ) := by
              refine Finset.sum_congr rfl ?_
              intro z _
              exact c5Sign_mul_self _
        _ = (Fintype.card (Config 3 2) : ℂ) := by
              simp [Finset.sum_const]
        _ = 8 := by
              rw [card_config]
              norm_num
    rw [hsum, if_pos rfl, card_config]
    norm_num
  · rw [c5Sign_sum_eq_zero_of_ne π hxy, if_neg hxy]
    simp

theorem ame_5_2_exists : ExistsAME 5 2 := by
  refine ⟨c5GraphState, c5GraphState_isNormalized, ?_⟩
  intro π
  exact c5GraphState_hasMaximallyMixedFirstReduction π

end OpenProofs.OpenQuantumProblem35
