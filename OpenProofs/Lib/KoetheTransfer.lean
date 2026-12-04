import FormalConjectures.Wikipedia.Koethe
import OpenProofs.Lib.KoetheWitness

/-! Transfer a single small-ring counterexample to the five universe-polymorphic statements. -/

namespace OpenProofs.Lib.KoetheTransfer

open Koethe Koethe.KotherConjecture.variants

theorem refuteTwo.{u} (h : SmallWitness) : ¬ (type_of% @two_by_two_matrix.{u}) := by
  classical
  obtain ⟨R, _, I, hI, hM⟩ := h
  intro hall
  let e : ULift.{u} R ≃+* R := ULift.ringEquiv
  let J := I.comap e
  have hJ : IsNil J := by
    intro x hx
    simpa using (hI (e x) ((TwoSidedIdeal.mem_comap e).mp hx)).map e.symm
  apply hM
  intro A hA
  let B : Matrix (Fin 2) (Fin 2) (ULift.{u} R) := e.symm.mapMatrix A
  have hB : B ∈ TwoSidedIdeal.matrix (Fin 2) J := by
    intro i j
    apply (TwoSidedIdeal.mem_comap e).mpr
    change e (e.symm (A i j)) ∈ I
    rw [e.apply_symm_apply]; exact hA i j
  have hAB : e.mapMatrix B = A := by
    ext i j
    exact e.apply_symm_apply _
  exact hAB ▸ (hall hJ B hB).map e.mapMatrix

theorem refuteGeneral.{u,v} (h : SmallWitness) :
    ¬ (type_of% @general_matrix.{u,v}) := by
  classical
  intro hall
  apply refuteTwo.{u} h
  intro R _ I hI
  apply isNil_matrix_of_equiv (m := ULift.{v} (Fin 2)) Equiv.ulift
  convert! hall hI (ULift.{v} (Fin 2))

theorem refuteSum.{u} (h : SmallWitness) : ¬ (type_of% @KotheConjecture.{u}) := by
  intro hall
  exact refuteGeneral.{u,0} h (general_matrix_of_KotheConjecture hall)

theorem refuteInclusion.{u} (h : SmallWitness) : ¬ (type_of% @le_KotherRadical.{u}) := by
  intro hall
  exact refuteSum.{u} h (KotheConjecture_of_le_KotherRadical hall)

theorem refuteRadicalMatrix.{u,v} (h : SmallWitness) :
    ¬ (type_of% @matrixOver_KotherRadical.{u,v}) := by
  intro hall
  exact refuteGeneral.{u,v} h (general_matrix_of_matrixOver_KotherRadical hall)

end OpenProofs.Lib.KoetheTransfer
