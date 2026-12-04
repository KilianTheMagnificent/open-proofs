import OpenProofs.Lib.PierceBirkhoffTests
import OpenProofs.Lib.PierceBirkhoffRay

/-! Polarization along the last frame direction suffices to compare the two paths. -/
namespace OpenProofs.Lib.PierceBirkhoff

open Matrix MvPolynomial Finset
noncomputable section

def basePoint (A B : FiveMat) (t : ℝ) :=
  ∑ i : Fin 4, ((maskX 1 t i.castSucc) • rankAtom A B false i.castSucc +
    (maskY 1 t i.castSucc) • rankAtom A B true i.castSucc)

def lastPoint (A B : FiveMat) := rankAtom A B false 4 + rankAtom A B true 4

theorem framePath_split (A B : FiveMat) (η t : ℝ) :
    framePath A B η t = basePoint A B t + (η*t) • lastPoint A B := by
  ext k
  unfold framePath chart basePoint lastPoint rankAtom packMatrices
  cases hk : (entryEquiv.symm k).1 <;>
    simp [hk, weightedSquare_apply, Fin.sum_univ_succ, maskX, maskY, Pi.smul_apply,
      smul_eq_mul, vecMulVec_apply] <;> ring

def vanishesOnGram (p : ThirtyPoly) :=
  ∀ u v w z : FiveVec, eval (packMatrices (gramPair u v w z).1 (gramPair u v w z).2) p = 0

theorem rankAtom_zero (p : ThirtyPoly) (hv : vanishesOnGram p) {A B : FiveMat}
    (h : A * Bᵀ = 1) (b : Bool) (i : Fin 5) : eval (rankAtom A B b i) p = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, i ≠ j := exists_ne i |>.imp fun _ hj => hj.symm
  simpa using rankAtom_tests p hv h b false hj 1 0 zero_le_one le_rfl

theorem invariantLinear (p : ThirtyPoly) (hv : vanishesOnGram p) (L : RayLinear (Fin 30))
    (hp : ∀ x, eval x p = L x) {A B : FiveMat} (h : A * Bᵀ = 1) (t : ℝ) :
    eval (framePath A B 1 t) p = eval (framePath A B (-1) t) p := by
  have hlast : L (lastPoint A B) = 0 := by
    rw [lastPoint, map_add, ← hp, ← hp, rankAtom_zero p hv h, rankAtom_zero p hv h, add_zero]
  simp [hp, framePath_split, hlast]

theorem invariantQuadratic (p : ThirtyPoly) (hv : vanishesOnGram p) (Q : RayBilinear (Fin 30))
    (hp : ∀ x, eval x p = Q x x) {A B : FiveMat} (h : A * Bᵀ = 1) (t : ℝ) :
    eval (framePath A B 1 t) p = eval (framePath A B (-1) t) p := by
  let v := lastPoint A B
  let cross : RayLinear (Fin 30) := Q v + Q.flip v
  have pair (b c : Bool) {i j : Fin 5} (hij : i ≠ j) :
      Q (rankAtom A B b i) (rankAtom A B c j) + Q (rankAtom A B c j) (rankAtom A B b i) = 0 := by
    have hx := rankAtom_tests p hv h b c hij 1 1 zero_le_one zero_le_one
    simp only [one_pow, one_smul, hp, map_add, LinearMap.add_apply] at hx
    have hi := (hp _).symm.trans (rankAtom_zero p hv h b i)
    have hj := (hp _).symm.trans (rankAtom_zero p hv h c j)
    linarith
  have hc (b : Bool) (i : Fin 4) : cross (rankAtom A B b i.castSucc) = 0 := by
    simp only [cross, v, lastPoint, LinearMap.add_apply, LinearMap.flip_apply, map_add]
    have hij : i.castSucc ≠ 4 := Fin.castSucc_ne_last i
    linarith [pair b false hij, pair b true hij]
  have hb : cross (basePoint A B t) = 0 := by simp [basePoint, map_sum, hc]
  change Q v (basePoint A B t) + Q (basePoint A B t) v = 0 at hb
  simp only [hp, framePath_split, ← show v = lastPoint A B from rfl, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, one_mul, neg_one_mul]
  linear_combination 2*t * hb

end
end OpenProofs.Lib.PierceBirkhoff
