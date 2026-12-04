import OpenProofs.Lib.PierceBirkhoffFrame

/-! A polynomial map on twenty real parameters and a dual frame at a regular parameter. -/
namespace OpenProofs.Lib.PierceBirkhoff

open Matrix MvPolynomial
noncomputable section

abbrev Parameters := Fin 4 × Fin 5

def pbAxis {R : Type*} [CommRing R] (i : Fin 5) : Fin 5 → R := Pi.single i 1

def projectedFourth {R : Type*} [CommRing R] (u v w z : Fin 5 → R) :=
  gramProject w z (gramProject u v (pbAxis 4))

def regularFactor {R : Type*} [CommRing R] (a : Parameters → R) : R :=
  let V (i : Fin 4) := fun j => a (i,j)
  let w := gramProject (V 0) (V 1) (V 2)
  let z := gramProject (V 0) (V 1) (V 3)
  let n := projectedFourth (V 0) (V 1) w z
  gramDet (V 0) (V 1) * gramDet w z * (n ⬝ᵥ n)

def gramImage {R : Type*} [CommRing R] (a : Parameters → R) : Fin 30 → R :=
  let V (i : Fin 4) := fun j => a (i,j)
  let p := gramPair (V 0) (V 1) (V 2) (V 3)
  packMatrices p.1 p.2

theorem gramProject_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u v w : Fin 5 → R) :
    f ∘ gramProject u v w = gramProject (f ∘ u) (f ∘ v) (f ∘ w) := by
  ext i
  simp [gramProject, gramDet, Function.comp_def, Pi.smul_apply, smul_eq_mul, dotProduct, map_sum]

theorem regularFactor_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Parameters → R) :
    f (regularFactor a) = regularFactor (f ∘ a) := by
  have ha (i : Fin 5) : f ∘ (pbAxis i : Fin 5 → R) = pbAxis i := by
    ext j
    by_cases h : j = i <;> simp [pbAxis, h]
  simp only [regularFactor, projectedFourth, gramDet, map_mul, map_sub, map_pow, f.map_dotProduct,
    gramProject_map, ha]
  rfl

theorem gramImage_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Parameters → R) :
    f ∘ gramImage a = gramImage (f ∘ a) := by
  have g (u v z : Fin 5 → R) (i : Fin 5) :
      f (gramProject u v z i) = gramProject (f ∘ u) (f ∘ v) (f ∘ z) i :=
    congrFun (gramProject_map f u v z) i
  ext k
  cases hk : (entryEquiv.symm k).1 <;>
    simp [Function.comp_apply, gramImage, gramPair, rankPair, packMatrices, hk,
      Matrix.vecMulVec_apply, g, Function.comp_def]

def axisParameter (k : Parameters) : ℝ := pbAxis k.1.castSucc k.2

theorem axis_dot (i j : Fin 5) : (pbAxis i : FiveVec) ⬝ᵥ pbAxis j = if i=j then 1 else 0 := by
  change Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j 1 = _
  rw [single_dotProduct]
  by_cases hij : i=j <;> simp [hij]

theorem regular_at_axes : regularFactor axisParameter = 1 := by
  have proj (i j k : Fin 5) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      gramProject (pbAxis i : FiveVec) (pbAxis j) (pbAxis k) = pbAxis k := by
    rw [project_perp _ _ _ (by simp [axis_dot, hik]) (by simp [axis_dot, hjk])]
    simp [gramDet, axis_dot, hij]
  let E := pbAxis (R := ℝ)
  change gramDet (E 0) (E 1) *
    gramDet (gramProject (E 0) (E 1) (E 2)) (gramProject (E 0) (E 1) (E 3)) *
    (projectedFourth (E 0) (E 1) (gramProject (E 0) (E 1) (E 2))
       (gramProject (E 0) (E 1) (E 3)) ⬝ᵥ projectedFourth (E 0) (E 1)
       (gramProject (E 0) (E 1) (E 2)) (gramProject (E 0) (E 1) (E 3))) = 1
  simp only [E, projectedFourth, proj 0 1 2 (by decide) (by decide) (by decide),
    proj 0 1 3 (by decide) (by decide) (by decide), proj 0 1 4 (by decide) (by decide) (by decide),
    proj 2 3 4 (by decide) (by decide) (by decide), gramDet, axis_dot]
  norm_num [show (2 : Fin 5) ≠ 3 by decide]

theorem genericGramPoint (s : Finset ThirtyPoly) :
    ∃ a : Parameters → ℝ, regularFactor a ≠ 0 ∧ ∀ p ∈ s,
       (∀ b : Parameters → ℝ, eval (gramImage b) p = 0) ∨ eval (gramImage a) p ≠ 0 := by
  classical
  let U : Parameters → MvPolynomial Parameters ℝ := MvPolynomial.X
  let f (p : ThirtyPoly) := bind₁ (gramImage U) p
  have evU (a : Parameters → ℝ) : (eval a : MvPolynomial Parameters ℝ →+* ℝ) ∘ U = a :=
    funext fun i => eval_X i
  have hv (a : Parameters → ℝ) (p : ThirtyPoly) : eval a (f p) = eval (gramImage a) p := by
    change aeval a (bind₁ _ p) = _
    rw [aeval_bind₁]
    change eval (eval a ∘ gramImage U) p = _
    rw [gramImage_map, evU]
  have hr (a : Parameters → ℝ) : eval a (regularFactor U) = regularFactor a := by
    rw [regularFactor_map, evU]
  have hr0 : regularFactor U ≠ 0 := fun h => by
    have h' := hr axisParameter
    rw [h, map_zero, regular_at_axes] at h'
    exact zero_ne_one h'
  let F := insert (regularFactor U) ((s.image f).erase 0)
  obtain ⟨a, h⟩ := simultaneousNonzero id F (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hr0
    · exact (Finset.mem_erase.mp hp).1)
  refine ⟨a, (hr a) ▸ h _ (Finset.mem_insert_self ..), fun p hp => ?_⟩
  by_cases hz : f p = 0
  · exact Or.inl fun b => by rw [← hv, hz, map_zero]
  · exact Or.inr ((hv a p) ▸ h _ (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hz, Finset.mem_image_of_mem f hp⟩)))

def dualFirst (u v : FiveVec) : FiveVec :=
  (gramDet u v)⁻¹ • ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v)

theorem dualFirst_dot (u v : FiveVec) (h : gramDet u v ≠ 0) :
    u ⬝ᵥ dualFirst u v = 1 ∧ v ⬝ᵥ dualFirst u v = 0 := by
  simp only [dualFirst, dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_comm v u]
  unfold gramDet at *
  constructor <;> field_simp
  ring

theorem gramFrame (a : Parameters → ℝ) (h : regularFactor a ≠ 0) :
    ∃ A B : FiveMat, A * Bᵀ = 1 ∧
      gramImage a = packMatrices (rankPair (A 0) (A 1)) (rankPair (B 2) (B 3)) := by
  let V (i : Fin 4) : FiveVec := fun j => a (i,j)
  let u := V 0
  let v := V 1
  let w := gramProject u v (V 2)
  let z := gramProject u v (V 3)
  let n := projectedFourth u v w z
  change gramDet u v * gramDet w z * (n ⬝ᵥ n) ≠ 0 at h
  obtain ⟨huv, hwz⟩ := mul_ne_zero_iff.mp (left_ne_zero_of_mul h)
  have hn := right_ne_zero_of_mul h
  have sw (x y : FiveVec) : gramDet x y = gramDet y x := by
    simp only [gramDet, dotProduct_comm y x]; ring
  have du := dualFirst_dot u v huv
  have dv := dualFirst_dot v u (sw u v ▸ huv)
  have dw := dualFirst_dot w z hwz
  have dz := dualFirst_dot z w (sw w z ▸ hwz)
  have uw := orthogonal_project u v (V 2)
  have uz := orthogonal_project u v (V 3)
  change u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 at uw
  change u ⬝ᵥ z = 0 ∧ v ⬝ᵥ z = 0 at uz
  have wn := orthogonal_project w z (gramProject u v (pbAxis 4))
  change w ⬝ᵥ n = 0 ∧ z ⬝ᵥ n = 0 at wn
  have un₀ : u ⬝ᵥ gramProject u v (pbAxis 4) = 0 ∧ v ⬝ᵥ gramProject u v (pbAxis 4) = 0 := orthogonal_project u v (pbAxis (R := ℝ) 4)
  have un : u ⬝ᵥ n = 0 ∧ v ⬝ᵥ n = 0 := by
    have orth (x : FiveVec) (hx : x ⬝ᵥ gramProject u v (pbAxis 4) = 0)
        (hw : x ⬝ᵥ w = 0) (hz : x ⬝ᵥ z = 0) : x ⬝ᵥ n = 0 := by
      change x ⬝ᵥ (_ • gramProject u v (pbAxis 4) - _ • w - _ • z) = 0
      simp [dotProduct_sub, dotProduct_smul, hx, hw, hz]
    exact ⟨orth u un₀.1 uw.1 uz.1, orth v un₀.2 uw.2 uz.2⟩
  let A : FiveMat := ![u, v, dualFirst w z, dualFirst z w, n]
  let B : FiveMat := ![dualFirst u v, dualFirst v u, w, z, (n ⬝ᵥ n)⁻¹ • n]
  refine ⟨A, B, ?_, rfl⟩
  have ortho (x y s t : FiveVec) (hxs : x ⬝ᵥ s = 0) (hxt : x ⬝ᵥ t = 0)
      (hys : y ⬝ᵥ s = 0) (hyt : y ⬝ᵥ t = 0) :
      dualFirst s t ⬝ᵥ dualFirst x y = 0 := by
    rw [dotProduct_comm]
    simp [dualFirst, smul_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_smul,
      hxs, hxt, hys, hyt]
  have perp (x y e : FiveVec) (hx : x ⬝ᵥ e = 0) (hy : y ⬝ᵥ e = 0) :
      dualFirst x y ⬝ᵥ e = 0 := by simp [dualFirst, smul_dotProduct, sub_dotProduct, hx, hy]
  ext i j
  change A i ⬝ᵥ B j = _
  fin_cases i <;> fin_cases j <;>
    simp [A, B, dotProduct_smul, smul_eq_mul, du, dv, uw, uz, un,
      ← dotProduct_comm w (dualFirst w z), ← dotProduct_comm z (dualFirst w z),
      ← dotProduct_comm w (dualFirst z w), ← dotProduct_comm z (dualFirst z w), dw, dz,
      ortho _ _ _ _ uw.1 uz.1 uw.2 uz.2, ortho _ _ _ _ uz.1 uw.1 uz.2 uw.2,
      ortho _ _ _ _ uw.2 uz.2 uw.1 uz.1, ortho _ _ _ _ uz.2 uw.2 uz.1 uw.1,
      perp w z n wn.1 wn.2, perp z w n wn.2 wn.1,
      dotProduct_comm n (dualFirst u v), dotProduct_comm n (dualFirst v u),
      perp u v n un.1 un.2, perp v u n un.2 un.1,
      dotProduct_comm n w, dotProduct_comm n z, wn, hn]

end
end OpenProofs.Lib.PierceBirkhoff
