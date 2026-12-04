import Mathlib.Algebra.FreeAlgebra
import OpenProofs.Lib.KoethePoint

/-!
# The generated ring and its augmentation ideal

Keep the constant coefficient alongside the action on the point module. The kernel
of projection onto that first component is then a two-sided ideal by construction.
-/

noncomputable section

namespace OpenProofs.Lib.KoetheAlgebra

open KoetheTransfer KoethePoint

variable {F : Type} [Field F]

abbrev WordPoly (F : Type) [Field F] := FreeAlgebra F (Fin 3)

def constantPart : WordPoly F →ₐ[F] F := FreeAlgebra.lift F (fun _ => 0)

def shiftAction (p : ℕ → Fin 3 → F) : WordPoly F →ₐ[F] Module.End F (PointSpace F) :=
  FreeAlgebra.lift F (fun i => pointShift (fun n => p n i))

/-- Points solving the countably many nilpotence conditions suffice. -/
theorem witness_of_points (p : ℕ → Fin 3 → F) (hp : ∀ n, p n ≠ 0)
    (hn : ∀ f : WordPoly F, constantPart f = 0 → IsNilpotent (shiftAction p f)) :
    KoetheTransfer.SmallWitness := by
  let joint : WordPoly F →ₐ[F] F × Module.End F (PointSpace F) := constantPart.prod (shiftAction p)
  let jring : WordPoly F →+* F × Module.End F (PointSpace F) := joint.toRingHom
  let S := RingHom.range (R := WordPoly F) (S := F × Module.End F (PointSpace F)) jring
  let aug : S →+* F := (RingHom.fst F (Module.End F (PointSpace F))).comp S.subtype
  let act : S →+* Module.End F (PointSpace F) := (RingHom.snd F (Module.End F (PointSpace F))).comp S.subtype
  let I := TwoSidedIdeal.ker aug
  have nilI : ElementwiseNil I := by
    intro x hx
    obtain ⟨f, hf⟩ := x.property
    have hfun : aug x = constantPart f := congrArg Prod.fst hf.symm
    have hact : act x = shiftAction p f := congrArg Prod.snd hf.symm
    change aug x = aug 0 at hx
    have hzero : aug x = 0 := hx.trans (map_zero aug)
    obtain ⟨k, hk⟩ := hn f (hfun.symm.trans hzero)
    refine ⟨k + 1, Subtype.ext ?_⟩
    apply Prod.ext
    · change aug x ^ (k+1) = 0
      simp [hzero]
    · change act x ^ (k+1) = 0
      rw [hact, pow_succ, hk, zero_mul]
  refine ⟨S, inferInstance, I, nilI, ?_⟩
  let g (i : Fin 3) : S := RingHom.rangeRestrict (R := WordPoly F) (S := F × Module.End F (PointSpace F)) jring (FreeAlgebra.ι F i)
  have hg (i : Fin 3) : g i ∈ I := by
    change aug (g i) = aug 0
    rw [map_zero]
    exact FreeAlgebra.lift_ι_apply _ _
  have he (i : Fin 3) : act (g i) = pointShift (fun n => p n i) :=
    FreeAlgebra.lift_ι_apply _ _
  apply not_nil_matrix act nilI (g 0) (g 1) (g 2) (hg 0) (hg 1) (hg 2)
    (fun n => p n 0) (fun n => p n 1) (fun n => p n 2) _ (he 0) (he 1) (he 2)
  intro n
  by_contra! h
  apply hp n
  funext i
  fin_cases i <;> simp_all

end OpenProofs.Lib.KoetheAlgebra
