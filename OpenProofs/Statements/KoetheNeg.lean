import FormalConjectures.Wikipedia.Koethe

/-!
# Negations of the five Köthe formulations

Mathematical attribution: Adamczewski–Böhmler–Marczinzik (arXiv:2609.07996)
and Greenfeld–King–Vendramin (arXiv:2609.15080), September 2026.
-/

namespace OpenProofs.Statements.KoetheNeg

theorem two_by_two_matrix_false.{u} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.two_by_two_matrix.{u}) := by sorry

theorem general_matrix_false.{u, v} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.general_matrix.{u, v}) := by sorry

theorem KotheConjecture_false.{u} :
    ¬ (type_of% @Koethe.KotheConjecture.{u}) := by sorry

theorem le_KotherRadical_false.{u} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.le_KotherRadical.{u}) := by sorry

theorem matrixOver_KotherRadical_false.{u, v} :
    ¬ (type_of% @Koethe.KotherConjecture.variants.matrixOver_KotherRadical.{u, v}) := by sorry

end OpenProofs.Statements.KoetheNeg
