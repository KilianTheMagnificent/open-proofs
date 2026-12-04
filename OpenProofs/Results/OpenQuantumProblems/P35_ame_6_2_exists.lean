import FormalConjectures.OpenQuantumProblems.«35»

/-!
# `OpenQuantumProblem35.ame_6_2_exists`

Upstream: `OpenQuantumProblem35.ame_6_2_exists` (category research solved), `FormalConjectures/OpenQuantumProblems/35.lean` line 733.
Proof idea: Construct the 6-qubit triangular prism graph state with edges `(0,1), (1,2), (2,0), (3,4), (4,5), (5,3), (0,3), (1,4), (2,5)`, whose computational-basis amplitudes are `± 1 / 8` (`± uniformCoeff 64`) with signs given by the parity of the sum of edge products. Every amplitude has squared norm `1 / 64` across all `64` basis strings, giving unit `L²` norm. For any permutation `π` of the six qubits, tracing out the last three qubits yields diagonal entries `8 / 64 = 1 / 8`, while for any two distinct 3-qubit configurations `x ≠ y`, the two corresponding 6-qubit configurations differ on a nonempty subset of `{π⁻¹ 0, π⁻¹ 1, π⁻¹ 2}`; since every 3-vs-3 cut of the triangular prism has an invertible biadjacency matrix over `GF(2)`, there is always a vertex `k ∉ {π⁻¹ 0, π⁻¹ 1, π⁻¹ 2}` with odd neighborhood overlap in that difference set, so flipping qubit `k` defines an involution on the traced-out 3-qubit configurations that negates every summand, forcing all off-diagonal entries to vanish.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OpenProofs.OpenQuantumProblem35

private def flipBit (b : Fin 2) : Fin 2 :=
  if b = 0 then 1 else 0

private lemma flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

private def flipAt (k : Fin 6) (w : Config 6 2) : Config 6 2 :=
  Function.update w k (flipBit (w k))

private def prismNbr1 (k : Fin 6) : Fin 6 :=
  if k = 0 then 1 else if k = 1 then 0 else if k = 2 then 0
  else if k = 3 then 0 else if k = 4 then 1 else 2

private def prismNbr2 (k : Fin 6) : Fin 6 :=
  if k = 0 then 2 else if k = 1 then 2 else if k = 2 then 1
  else if k = 3 then 4 else if k = 4 then 3 else 3

private def prismNbr3 (k : Fin 6) : Fin 6 :=
  if k = 0 then 3 else if k = 1 then 4 else if k = 2 then 5
  else if k = 3 then 5 else if k = 4 then 5 else 4

private def prismPar6 (a0 a1 a2 a3 a4 a5 : Fin 2) : Bool :=
  let b0 := a0 == 1
  let b1 := a1 == 1
  let b2 := a2 == 1
  let b3 := a3 == 1
  let b4 := a4 == 1
  let b5 := a5 == 1
  xor (xor (xor (xor (xor (xor (xor (xor
    (b0 && b1) (b1 && b2)) (b2 && b0))
    (b3 && b4)) (b4 && b5)) (b5 && b3))
    (b0 && b3)) (b1 && b4)) (b2 && b5)

private def prismParity (x : Config 6 2) : Bool :=
  prismPar6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private def prismSign (x : Config 6 2) : ℂ :=
  if prismParity x then -1 else 1

private noncomputable def prismGraphState : StateVector 6 2 :=
  mkStateVector fun x => prismSign x * uniformCoeff 64

private lemma prismGraphState_apply (x : Config 6 2) :
    prismGraphState x = prismSign x * uniformCoeff 64 := by
  rw [prismGraphState, mkStateVector_apply]

private lemma prismSign_norm (x : Config 6 2) : ‖prismSign x‖ = 1 := by
  unfold prismSign
  split_ifs <;> simp

private lemma prismSign_star (x : Config 6 2) : star (prismSign x) = prismSign x := by
  unfold prismSign
  split_ifs <;> simp

private lemma prismSign_mul_self (x : Config 6 2) : prismSign x * prismSign x = 1 := by
  unfold prismSign
  split_ifs <;> simp

private lemma prismSign_mul (x y : Config 6 2) :
    prismSign x * prismSign y = if xor (prismParity x) (prismParity y) then (-1 : ℂ) else 1 := by
  unfold prismSign
  cases prismParity x <;> cases prismParity y <;> norm_num

private lemma prismPar6_flip0 (a0 a1 a2 a3 a4 a5 : Fin 2) :
    prismPar6 (flipBit a0) a1 a2 a3 a4 a5 =
      xor (prismPar6 a0 a1 a2 a3 a4 a5) (xor (xor (a1 == 1) (a2 == 1)) (a3 == 1)) := by
  decide +revert

private lemma prismPar6_flip1 (a0 a1 a2 a3 a4 a5 : Fin 2) :
    prismPar6 a0 (flipBit a1) a2 a3 a4 a5 =
      xor (prismPar6 a0 a1 a2 a3 a4 a5) (xor (xor (a0 == 1) (a2 == 1)) (a4 == 1)) := by
  decide +revert

private lemma prismPar6_flip2 (a0 a1 a2 a3 a4 a5 : Fin 2) :
    prismPar6 a0 a1 (flipBit a2) a3 a4 a5 =
      xor (prismPar6 a0 a1 a2 a3 a4 a5) (xor (xor (a0 == 1) (a1 == 1)) (a5 == 1)) := by
  decide +revert

private lemma prismPar6_flip3 (a0 a1 a2 a3 a4 a5 : Fin 2) :
    prismPar6 a0 a1 a2 (flipBit a3) a4 a5 =
      xor (prismPar6 a0 a1 a2 a3 a4 a5) (xor (xor (a0 == 1) (a4 == 1)) (a5 == 1)) := by
  decide +revert

private lemma prismPar6_flip4 (a0 a1 a2 a3 a4 a5 : Fin 2) :
    prismPar6 a0 a1 a2 a3 (flipBit a4) a5 =
      xor (prismPar6 a0 a1 a2 a3 a4 a5) (xor (xor (a1 == 1) (a3 == 1)) (a5 == 1)) := by
  decide +revert

private lemma prismPar6_flip5 (a0 a1 a2 a3 a4 a5 : Fin 2) :
    prismPar6 a0 a1 a2 a3 a4 (flipBit a5) =
      xor (prismPar6 a0 a1 a2 a3 a4 a5) (xor (xor (a2 == 1) (a3 == 1)) (a4 == 1)) := by
  decide +revert

private lemma prismParity_flipAt (k : Fin 6) (w : Config 6 2) :
    prismParity (flipAt k w) =
      xor (prismParity w)
        (xor (xor (w (prismNbr1 k) == 1) (w (prismNbr2 k) == 1)) (w (prismNbr3 k) == 1)) := by
  fin_cases k
  · simpa [prismParity, flipAt, prismNbr1, prismNbr2, prismNbr3] using
      prismPar6_flip0 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  · simpa [prismParity, flipAt, prismNbr1, prismNbr2, prismNbr3] using
      prismPar6_flip1 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  · simpa [prismParity, flipAt, prismNbr1, prismNbr2, prismNbr3] using
      prismPar6_flip2 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  · simpa [prismParity, flipAt, prismNbr1, prismNbr2, prismNbr3] using
      prismPar6_flip3 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  · simpa [prismParity, flipAt, prismNbr1, prismNbr2, prismNbr3] using
      prismPar6_flip4 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  · simpa [prismParity, flipAt, prismNbr1, prismNbr2, prismNbr3] using
      prismPar6_flip5 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

private lemma bool_xor_rearrange2 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  decide +revert

private lemma bool_xor_rearrange3 (a b1 b2 b3 c d1 d2 d3 : Bool) :
    xor (xor a (xor (xor b1 b2) b3)) (xor c (xor (xor d1 d2) d3)) =
      xor (xor a c) (xor (xor (xor b1 d1) (xor b2 d2)) (xor b3 d3)) := by
  rw [bool_xor_rearrange2 a, bool_xor_rearrange2 (xor b1 b2), bool_xor_rearrange2 b1]

private lemma fin2_xor_beq_one (a b : Fin 2) :
    xor (a == 1) (b == 1) = (a != b) := by
  decide +revert

private def deltaAt (u v w : Fin 6) (du dv dw : Bool) (i : Fin 6) : Bool :=
  if i = u then du else if i = v then dv else if i = w then dw else false

private def flipEffect (u v w : Fin 6) (du dv dw : Bool) (k : Fin 6) : Bool :=
  xor (xor (deltaAt u v w du dv dw (prismNbr1 k))
           (deltaAt u v w du dv dw (prismNbr2 k)))
      (deltaAt u v w du dv dw (prismNbr3 k))

private lemma exists_good_flip (u v w : Fin 6)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (du dv dw : Bool) (h : du = true ∨ dv = true ∨ dw = true) :
    ∃ k : Fin 6, k ≠ u ∧ k ≠ v ∧ k ≠ w ∧
      flipEffect u v w du dv dw k = true := by
  revert u v w huv huw hvw du dv dw h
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
    (π : Equiv.Perm (Fin 6)) (x : Config 3 2) (z : Config 3 2)
    (k : Fin 6) (hk0 : k ≠ π.symm 0) (hk1 : k ≠ π.symm 1) (hk2 : k ≠ π.symm 2) :
    let hge : 3 ≤ (π k).val := by
      have hne0 : π k ≠ 0 := fun h => hk0 (by simpa using congrArg π.symm h)
      have hne1 : π k ≠ 1 := fun h => hk1 (by simpa using congrArg π.symm h)
      have hne2 : π k ≠ 2 := fun h => hk2 (by simpa using congrArg π.symm h)
      have h0 : (π k).val ≠ 0 := fun h => hne0 (Fin.ext h)
      have h1 : (π k).val ≠ 1 := fun h => hne1 (Fin.ext h)
      have h2 : (π k).val ≠ 2 := fun h => hne2 (Fin.ext h)
      omega
    let j : Fin 3 := ⟨(π k).val - 3, by omega⟩
    permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x (flipConfig3 j z)) =
      flipAt k (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) := by
  intro hge j
  funext i
  by_cases hik : i = k
  · subst hik
    have hnot : ¬ (π i).val < 3 := by omega
    simp [permuteConfig, combineFirst, flipAt, flipConfig3, hnot, j]
  · have hpi_ne : π i ≠ π k := fun h => hik (π.injective h)
    by_cases hlt : (π i).val < 3
    · simp [permuteConfig, combineFirst, flipAt, hik, hlt]
    · have hj_ne : (⟨(π i).val - 3, by omega⟩ : Fin 3) ≠ j := by
        intro hEq
        have hval : (π i).val - 3 = (π k).val - 3 := congrArg Fin.val hEq
        have hval_eq : (π i).val = (π k).val := by omega
        exact hpi_ne (Fin.ext hval_eq)
      simp [permuteConfig, combineFirst, flipAt, flipConfig3, hik, hlt, hj_ne]

private lemma prismGraphState_isNormalized : IsNormalized prismGraphState := by
  have hnorm_sq : ‖prismGraphState‖ ^ 2 = 1 := by
    calc
      ‖prismGraphState‖ ^ 2 = ∑ x : Config 6 2, ‖prismGraphState x‖ ^ 2 := by
        simpa using (EuclideanSpace.norm_sq_eq prismGraphState)
      _ = ∑ _x : Config 6 2, ((64 : ℝ)⁻¹) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [prismGraphState_apply, norm_mul, prismSign_norm, one_mul, uniformCoeff_norm_sq]
        norm_num
      _ = (Fintype.card (Config 6 2) : ℝ) * ((64 : ℝ)⁻¹) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
        rw [card_config]
        norm_num
  exact (isNormalized_iff_norm_sq_eq_one prismGraphState).2 hnorm_sq

private lemma prismGraphState_reducedDensity_entry
    (π : Equiv.Perm (Fin 6)) (x y : Config 3 2) :
    reducedDensityFirst (n := 6) (d := 2) 3 (by decide) (permuteState π prismGraphState) x y =
      ((64 : ℂ)⁻¹) * ∑ z : Config 3 2,
        prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
          prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) y z)) := by
  rw [reducedDensityFirst, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [permuteState_apply, permuteState_apply, prismGraphState_apply, prismGraphState_apply]
  rw [star_mul', prismSign_star]
  have hu : uniformCoeff 64 * star (uniformCoeff 64) = ((64 : ℂ)⁻¹) := by
    simpa using uniformCoeff_mul_star 64
  calc
    prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
        uniformCoeff 64 *
      (prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) y z)) *
        star (uniformCoeff 64))
        = (uniformCoeff 64 * star (uniformCoeff 64)) *
            (prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
              prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) y z))) := by
            ring
    _ = ((64 : ℂ)⁻¹) *
          (prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
            prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) y z))) := by
          rw [hu]

private lemma prismSign_sum_eq_zero_of_ne
    (π : Equiv.Perm (Fin 6)) {x y : Config 3 2} (hxy : x ≠ y) :
    (∑ z : Config 3 2,
      prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
        prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) y z))) = 0 := by
  let u : Fin 6 := π.symm 0
  let v : Fin 6 := π.symm 1
  let w : Fin 6 := π.symm 2
  have huv : u ≠ v := by
    intro h
    have h01 : (0 : Fin 6) = 1 := by
      simpa [u, v] using congrArg π h
    exact absurd h01 (by decide)
  have huw : u ≠ w := by
    intro h
    have h02 : (0 : Fin 6) = 2 := by
      simpa [u, w] using congrArg π h
    exact absurd h02 (by decide)
  have hvw : v ≠ w := by
    intro h
    have h12 : (1 : Fin 6) = 2 := by
      simpa [v, w] using congrArg π h
    exact absurd h12 (by decide)
  let du : Bool := (x 0 != y 0)
  let dv : Bool := (x 1 != y 1)
  let dw : Bool := (x 2 != y 2)
  have hdiff_ne : du = true ∨ dv = true ∨ dw = true := by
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
        · exact False.elim (h.2.1 hdv)
      simpa [bne_eq_false_iff_eq] using h1
    · have h2 : (x 2 != y 2) = false := by
        cases hdw : (x 2 != y 2)
        · rfl
        · exact False.elim (h.2.2 hdw)
      simpa [bne_eq_false_iff_eq] using h2
  rcases exists_good_flip u v w huv huw hvw du dv dw hdiff_ne with ⟨k, hku, hkv, hkw, hgood⟩
  have hge : 3 ≤ (π k).val := by
    have hne0 : π k ≠ 0 := fun h => hku (by simpa [u] using congrArg π.symm h)
    have hne1 : π k ≠ 1 := fun h => hkv (by simpa [v] using congrArg π.symm h)
    have hne2 : π k ≠ 2 := fun h => hkw (by simpa [w] using congrArg π.symm h)
    have h0 : (π k).val ≠ 0 := fun h => hne0 (Fin.ext h)
    have h1 : (π k).val ≠ 1 := fun h => hne1 (Fin.ext h)
    have h2 : (π k).val ≠ 2 := fun h => hne2 (Fin.ext h)
    omega
  let j : Fin 3 := ⟨(π k).val - 3, by omega⟩
  let w1 : Config 3 2 → Config 6 2 :=
    fun z => permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)
  let w2 : Config 3 2 → Config 6 2 :=
    fun z => permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) y z)
  have hcoord : ∀ (z : Config 3 2) (i : Fin 6),
      xor ((w1 z i) == 1) ((w2 z i) == 1) = deltaAt u v w du dv dw i := by
    intro z i
    unfold deltaAt
    by_cases hiu : i = u
    · subst hiu
      have hpi : π u = 0 := by simp [u]
      have hw1 : w1 z u = x 0 := by
        dsimp [w1, permuteConfig, combineFirst]; rw [hpi]; rfl
      have hw2 : w2 z u = y 0 := by
        dsimp [w2, permuteConfig, combineFirst]; rw [hpi]; rfl
      simp [hw1, hw2, du, fin2_xor_beq_one]
    · by_cases hiv : i = v
      · subst hiv
        have hpi : π v = 1 := by simp [v]
        have hw1 : w1 z v = x 1 := by
          dsimp [w1, permuteConfig, combineFirst]; rw [hpi]; rfl
        have hw2 : w2 z v = y 1 := by
          dsimp [w2, permuteConfig, combineFirst]; rw [hpi]; rfl
        simp [hw1, hw2, hiu, dv, fin2_xor_beq_one]
      · by_cases hiw : i = w
        · subst hiw
          have hpi : π w = 2 := by simp [w]
          have hw1 : w1 z w = x 2 := by
            dsimp [w1, permuteConfig, combineFirst]; rw [hpi]; rfl
          have hw2 : w2 z w = y 2 := by
            dsimp [w2, permuteConfig, combineFirst]; rw [hpi]; rfl
          simp [hw1, hw2, hiu, hiv, dw, fin2_xor_beq_one]
        · have hne0 : π i ≠ 0 := fun h => hiu (by simpa [u] using congrArg π.symm h)
          have hne1 : π i ≠ 1 := fun h => hiv (by simpa [v] using congrArg π.symm h)
          have hne2 : π i ≠ 2 := fun h => hiw (by simpa [w] using congrArg π.symm h)
          have h0 : (π i).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have h1 : (π i).val ≠ 1 := fun h => hne1 (Fin.ext h)
          have h2 : (π i).val ≠ 2 := fun h => hne2 (Fin.ext h)
          have hnot : ¬ (π i).val < 3 := by omega
          have heq : w1 z i = w2 z i := by
            simp [w1, w2, permuteConfig, combineFirst, hnot]
          simp [hiu, hiv, hiw, heq]
  let f : Config 3 2 → ℂ := fun z => prismSign (w1 z) * prismSign (w2 z)
  have hneg : ∀ z : Config 3 2, f (flipConfig3 j z) = -f z := by
    intro z
    have hf1 : w1 (flipConfig3 j z) = flipAt k (w1 z) :=
      permuteConfig_combineFirst_flipConfig3 π x z k hku hkv hkw
    have hf2 : w2 (flipConfig3 j z) = flipAt k (w2 z) :=
      permuteConfig_combineFirst_flipConfig3 π y z k hku hkv hkw
    have hpar :
        xor (prismParity (w1 (flipConfig3 j z))) (prismParity (w2 (flipConfig3 j z))) =
          !(xor (prismParity (w1 z)) (prismParity (w2 z))) := by
      rw [hf1, hf2, prismParity_flipAt, prismParity_flipAt, bool_xor_rearrange3,
        hcoord z (prismNbr1 k), hcoord z (prismNbr2 k), hcoord z (prismNbr3 k)]
      change xor (xor (prismParity (w1 z)) (prismParity (w2 z)))
          (flipEffect u v w du dv dw k) = _
      rw [hgood]
      cases xor (prismParity (w1 z)) (prismParity (w2 z)) <;> rfl
    dsimp only [f]
    rw [prismSign_mul, prismSign_mul, hpar]
    cases xor (prismParity (w1 z)) (prismParity (w2 z)) <;> norm_num
  have hsum : (∑ z : Config 3 2, f z) = -(∑ z : Config 3 2, f z) := by
    calc
      ∑ z : Config 3 2, f z = ∑ z : Config 3 2, f (flipConfig3 j z) :=
        (Equiv.sum_comp (flipConfig3 j) f).symm
      _ = ∑ z : Config 3 2, (-f z) := Finset.sum_congr rfl (fun z _ => hneg z)
      _ = -(∑ z : Config 3 2, f z) := Finset.sum_neg_distrib (f := f)
  have h2 : (2 : ℂ) * (∑ z : Config 3 2, f z) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma prismGraphState_hasMaximallyMixedFirstReduction (π : Equiv.Perm (Fin 6)) :
    HasMaximallyMixedFirstReduction (n := 6) (d := 2) 3 (by decide)
      (permuteState π prismGraphState) := by
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [prismGraphState_reducedDensity_entry, maximallyMixed_apply]
  by_cases hxy : x = y
  · subst hxy
    have hsum :
        (∑ z : Config 3 2,
          prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
            prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z))) = 8 := by
      calc
        (∑ z : Config 3 2,
          prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)) *
            prismSign (permuteConfig π (combineFirst (n := 6) (d := 2) 3 (by decide) x z)))
            = ∑ _z : Config 3 2, (1 : ℂ) := by
              refine Finset.sum_congr rfl ?_
              intro z _
              exact prismSign_mul_self _
        _ = (Fintype.card (Config 3 2) : ℂ) := by
              simp [Finset.sum_const]
        _ = 8 := by
              rw [card_config]
              norm_num
    rw [hsum, if_pos rfl, card_config]
    norm_num
  · rw [prismSign_sum_eq_zero_of_ne π hxy, if_neg hxy]
    simp

theorem ame_6_2_exists : ExistsAME 6 2 := by
  refine ⟨prismGraphState, prismGraphState_isNormalized, ?_⟩
  intro π
  exact prismGraphState_hasMaximallyMixedFirstReduction π

end OpenProofs.OpenQuantumProblem35
