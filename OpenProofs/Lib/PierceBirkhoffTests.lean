import OpenProofs.Lib.PierceBirkhoffFrame

/-! Rank-one tests on two distinct frame indices are limits of the polynomial Gram map. -/
namespace OpenProofs.Lib.PierceBirkhoff

open Matrix MvPolynomial Filter Topology
noncomputable section

def rankAtom (A B : FiveMat) (b : Bool) (i : Fin 5) : Fin 30 → ℝ :=
  if b then packMatrices 0 (vecMulVec (B i) (B i))
  else packMatrices (vecMulVec (A i) (A i)) 0

theorem frame_dot {A B : FiveMat} (h : A * Bᵀ = 1) (i j : Fin 5) :
    A i ⬝ᵥ B j = if i = j then 1 else 0 := congrFun (congrFun h i) j

theorem gramDet_frame_ne {A B : FiveMat} (h : A * Bᵀ = 1) {i j : Fin 5} (hij : i ≠ j) :
    gramDet (A i) (A j) ≠ 0 := by
  let u := A i
  let v := A j
  intro hz
  let r := (u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u
  have hr : r ⬝ᵥ r = (u ⬝ᵥ u) * gramDet u v := by
    simp only [r, gramDet, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_comm v u]
    ring
  rw [hz, mul_zero] at hr
  have hr0 := dotProduct_self_eq_zero.mp hr
  have hd := congrArg (fun r : FiveVec => r ⬝ᵥ B j) hr0
  simp [r, u, v, sub_dotProduct, smul_dotProduct, frame_dot h, hij] at hd
  have hi := frame_dot h i i
  simp [hd] at hi

theorem rankSampleZero (p : ThirtyPoly)
    (van : ∀ u v w z : FiveVec, eval (packMatrices (gramPair u v w z).1
      (gramPair u v w z).2) p = 0)
    (u v w z : FiveVec) (hg : gramDet u v ≠ 0)
    (hu : u ⬝ᵥ w = 0 ∧ u ⬝ᵥ z = 0) (hv : v ⬝ᵥ w = 0 ∧ v ⬝ᵥ z = 0)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    eval (packMatrices (rankPair (r • u) (s • v)) (rankPair w z)) p = 0 := by
  have nondeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : gramDet (a • u) (b • v) ≠ 0 := by
    have he : gramDet (a • u) (b • v) = a^2*b^2*gramDet u v := by
      simp only [gramDet, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne')) hg
  have exactPoint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      eval (packMatrices (rankPair (a • u) (b • v)) (rankPair w z)) p = 0 := by
    let d := gramDet (a • u) (b • v)
    have hd : d ≠ 0 := nondeg a b ha hb
    have project (y : FiveVec) (hy : u ⬝ᵥ y = 0) (hy' : v ⬝ᵥ y = 0) :
        gramProject (a • u) (b • v) (d⁻¹ • y) = y := by
      rw [project_perp _ _ _ (by simp [smul_dotProduct, dotProduct_smul, hy])
        (by simp [smul_dotProduct, dotProduct_smul, hy'])]
      change d • d⁻¹ • y = y
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    simpa only [gramPair, project w hu.1 hv.1, project z hu.2 hv.2] using
      van (a • u) (b • v) (d⁻¹ • w) (d⁻¹ • z)
  let g (t : ℝ) := eval (packMatrices (rankPair ((r+t) • u) ((s+t) • v)) (rankPair w z)) p
  have hc : Continuous g := by
    apply p.continuous_eval.comp
    apply continuous_pi
    intro k
    unfold packMatrices
    dsimp only
    split <;> simp only [rankPair, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    all_goals fun_prop
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g t = 0 :=
    htpos.mono
      fun t ht => exactPoint _ _ (add_pos_of_nonneg_of_pos hr ht) (add_pos_of_nonneg_of_pos hs ht)
  have h0 := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((tendsto_congr' hev).mpr tendsto_const_nhds)
  simpa [g] using h0

theorem pickRankIndices :
    ∀ (b c : Bool) (i j : Fin 5), i ≠ j → ∃ k l : Fin 5, k ≠ l ∧
      (b = false → k=i) ∧ (c = false → l=j) ∧
      (b = true → k≠i ∧ l≠i) ∧ (c = true → k≠j ∧ l≠j) := by decide

theorem rankAtom_tests (p : ThirtyPoly)
    (van : ∀ u v w z : FiveVec, eval (packMatrices (gramPair u v w z).1
      (gramPair u v w z).2) p = 0)
    {A B : FiveMat} (h : A * Bᵀ = 1) (b c : Bool) {i j : Fin 5} (hij : i ≠ j)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    eval (r^2 • rankAtom A B b i + s^2 • rankAtom A B c j) p = 0 := by
  obtain ⟨k,l,hkl,hk,hl,hki,hkj⟩ := pickRankIndices b c i j hij
  let w : FiveVec := if b then r • B i else 0
  let z : FiveVec := if c then s • B j else 0
  let a : ℝ := if b then 0 else r
  let d : ℝ := if c then 0 else s
  have hi (m : Fin 5) (hm : b = true → m≠i) : A m ⬝ᵥ w = 0 := by
    cases b <;> simp_all [w, dotProduct_smul, frame_dot h]
  have hj (m : Fin 5) (hm : c = true → m≠j) : A m ⬝ᵥ z = 0 := by
    cases c <;> simp_all [z, dotProduct_smul, frame_dot h]
  have htest := rankSampleZero p van (A k) (A l) w z (gramDet_frame_ne h hkl)
    ⟨hi k (fun hh => (hki hh).1), hj k (fun hh => (hkj hh).1)⟩
    ⟨hi l (fun hh => (hki hh).2), hj l (fun hh => (hkj hh).2)⟩ a d
    (by dsimp [a]; split <;> positivity) (by dsimp [d]; split <;> positivity)
  suffices he : r^2 • rankAtom A B b i + s^2 • rankAtom A B c j =
      packMatrices (rankPair (a • A k) (d • A l)) (rankPair w z) by rwa [he]
  ext m
  cases b <;> cases c <;> cases hm : (entryEquiv.symm m).1 <;>
    simp_all [a, d, w, z, rankAtom, rankPair, packMatrices, Matrix.add_apply, vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul] <;> ring

end
end OpenProofs.Lib.PierceBirkhoff
