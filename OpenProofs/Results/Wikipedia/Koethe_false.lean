import OpenProofs.Lib.KoetheSchedule
import OpenProofs.Lib.KoetheTransfer

/-! A nil two-sided ideal whose two-by-two matrix ideal contains a
non-nilpotent element gives counterexamples to all five Köthe formulations. -/

namespace OpenProofs.KoetheNeg

open OpenProofs.Lib

private theorem nilIdealWitness : KoetheTransfer.SmallWitness :=
  KoetheSchedule.smallWitness_of_windows (fun _ _ h => KoetheWindow.finite_window h)

theorem two_by_two_matrix_false.{u} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.two_by_two_matrix.{u}) :=
  KoetheTransfer.refuteTwo nilIdealWitness

theorem general_matrix_false.{u, v} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.general_matrix.{u, v}) :=
  KoetheTransfer.refuteGeneral nilIdealWitness

theorem KotheConjecture_false.{u} :
    ¬ (type_of% @Koethe.KotheConjecture.{u}) :=
  KoetheTransfer.refuteSum nilIdealWitness

theorem le_KotherRadical_false.{u} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.le_KotherRadical.{u}) :=
  KoetheTransfer.refuteInclusion nilIdealWitness

theorem matrixOver_KotherRadical_false.{u, v} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.matrixOver_KotherRadical.{u, v}) :=
  KoetheTransfer.refuteRadicalMatrix nilIdealWitness

end OpenProofs.KoetheNeg
