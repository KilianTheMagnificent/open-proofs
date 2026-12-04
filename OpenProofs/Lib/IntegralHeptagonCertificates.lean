import OpenProofs.Lib.IntegralHeptagonGeometry

/-!
Kreisel and Kurz (2008), Figure 1, https://arxiv.org/pdf/0804.1303.
Coordinates are multiplied by 2227, preserving general position and integrality.
All finite certificates below are checked by kernel reduction.
-/
namespace OpenProofs.Lib.IntegralHeptagon
open EuclideanGeometry
open scoped Classical

def ih_coordinates : Fin 7 → ℤ × ℤ := ![(0, 0), (49595290, 0), (26127018, 932064), (32142553, 411864), (17615968, 238464), (7344908, 411864), (19079044, -54168)]
def ih_distance : Fin 7 → Fin 7 → ℤ := ![![0, 49595290, 49212246, 37050599, 20595296, 19838116, 19232372],
    ![49595290, 0, 47853776, 25381119, 33712326, 46094446, 30612342],
    ![49212246, 47853776, 0, 24040465, 32180150, 29908610, 44686982],
    ![37050599, 25381119, 24040465, 0, 16468665, 24797645, 24606123],
    ![20595296, 33712326, 32180150, 16468665, 0, 12872060, 13174932],
    ![19838116, 46094446, 29908610, 24797645, 12872060, 0, 23926888],
    ![19232372, 30612342, 44686982, 24606123, 13174932, 23926888, 0]]

lemma ih_coordinates_injective : Function.Injective ih_coordinates := by decide

lemma ih_distance_nonneg : ∀ i j : Fin 7, 0 ≤ ih_distance i j := by decide

lemma ih_distance_certificate : ∀ i j : Fin 7,
    ((ih_coordinates i).1 - (ih_coordinates j).1) ^ 2 +
      2002 * ((ih_coordinates i).2 - (ih_coordinates j).2) ^ 2 = ih_distance i j ^ 2 := by decide

lemma ih_line_certificate : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
    ih_area (ih_coordinates i) (ih_coordinates j) (ih_coordinates k) ≠ 0 := by decide

lemma ih_circle_certificate_0 : ∀ j k l : Fin 7,
    0 ≠ j → 0 ≠ k → 0 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 0) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate_1 : ∀ j k l : Fin 7,
    1 ≠ j → 1 ≠ k → 1 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 1) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate_2 : ∀ j k l : Fin 7,
    2 ≠ j → 2 ≠ k → 2 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 2) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate_3 : ∀ j k l : Fin 7,
    3 ≠ j → 3 ≠ k → 3 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 3) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate_4 : ∀ j k l : Fin 7,
    4 ≠ j → 4 ≠ k → 4 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 4) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate_5 : ∀ j k l : Fin 7,
    5 ≠ j → 5 ≠ k → 5 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 5) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate_6 : ∀ j k l : Fin 7,
    6 ≠ j → 6 ≠ k → 6 ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates 6) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by decide

lemma ih_circle_certificate : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ih_circle (ih_coordinates i) (ih_coordinates j) (ih_coordinates k) (ih_coordinates l) ≠ 0 := by
  intro i
  fin_cases i
  · exact ih_circle_certificate_0
  · exact ih_circle_certificate_1
  · exact ih_circle_certificate_2
  · exact ih_circle_certificate_3
  · exact ih_circle_certificate_4
  · exact ih_circle_certificate_5
  · exact ih_circle_certificate_6

end OpenProofs.Lib.IntegralHeptagon
