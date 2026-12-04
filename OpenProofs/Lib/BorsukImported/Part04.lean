import Mathlib
import OpenProofs.Lib.BorsukImported.Part03

/-!
Proof sources adapted from openai/math, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, under Apache 2.0.
Individual source links and notices are retained below.

The original files are grouped in dependency order, with a section around each
file to preserve command scope. Local aliases are expanded, conditional lemma
names are updated, and the signed-vertex equivalence has a distinct name.
The sphere rotation homeomorphism is constructed directly.
-/

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases075
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases075.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c29004 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 2, 4} → ¬ T {0, 4, 5} → ¬ T {0, 4, 6} → False := by
  intro a315 n10 n22 n23
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {0, 4} {2, 5, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)
  · exact n23 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) ht)

theorem c29025 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 6} → False := by
  intro a315 a1 a38 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {1, 2} {0, 4, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c29027 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 6} → False := by
  intro a315 a1 a39 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {1, 2} {0, 5, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c29032 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {1, 2, 4} → ¬ T {1, 4, 6} → False := by
  intro a315 n3 n38 n51
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {1, 4} {0, 2, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) ht)
  · exact n38 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) ht)
  · exact n51 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) ht)

theorem c29035 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 4} → T {1, 4, 5} → T {1, 4, 6} → False := by
  intro a315 a3 a50 a51
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {1, 4} {0, 5, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)

theorem c29057 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 2, 4} → T {1, 2, 4} → T {2, 4, 6} → False := by
  intro a315 a10 a38 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {2, 4} {0, 1, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)

theorem c29064 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 2, 5} → ¬ T {1, 2, 5} → ¬ T {2, 5, 6} → False := by
  intro a315 n11 n39 n76
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {2, 5} {0, 1, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 5} = {0, 2, 5} by decide)) ht)
  · exact n39 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 5} = {1, 2, 5} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) ht)

theorem c29067 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 2, 5} → T {2, 4, 5} → T {2, 5, 6} → False := by
  intro a315 a11 a71 a76
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {2, 5} {0, 4, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 5} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)

theorem c29071 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 2, 6} → T {1, 2, 6} → T {2, 4, 6} → False := by
  intro a315 a12 a40 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {2, 6} {0, 1, 4} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)

theorem c29074 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 2, 6} → ¬ T {2, 4, 6} → ¬ T {2, 5, 6} → False := by
  intro a315 n12 n72 n76
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {2, 6} {0, 4, 5} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) ht)

theorem c29077 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {1, 2, 6} → T {2, 4, 6} → T {2, 5, 6} → False := by
  intro a315 a40 a72 a76
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {2, 6} {1, 4, 5} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)

theorem c29080 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ T {1, 4, 5} → ¬ T {4, 5, 6} → False := by
  intro a315 n22 n50 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {4, 5} {0, 1, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n50 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)

theorem c29082 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 6} → False := by
  intro a315 n22 n71 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {4, 5} {0, 2, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)

theorem c29087 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 4, 6} → T {1, 4, 6} → T {2, 4, 6} → False := by
  intro a315 a23 a51 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {4, 6} {0, 1, 2} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)

theorem c29095 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 5, 6} → T {1, 5, 6} → T {2, 5, 6} → False := by
  intro a315 a27 a55 a76
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {5, 6} {0, 1, 2} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)

theorem c29098 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 5, 6} → ¬ T {2, 5, 6} → ¬ T {4, 5, 6} → False := by
  intro a315 n27 n76 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {5, 6} {0, 2, 4} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) ht)

theorem c29100 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {1, 5, 6} → ¬ T {2, 5, 6} → ¬ T {4, 5, 6} → False := by
  intro a315 n55 n76 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {5, 6} {1, 2, 4} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n55 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) ht)

theorem c29123 (h : TenSystem T Q) :
    Q {4, 5, 6, 7} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 8} → False := by
  intro a316 a1 a2 a7
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 7} {0, 1} {2, 3, 8} a316 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)

theorem c29131 (h : TenSystem T Q) :
    Q {4, 5, 6, 7} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 8} → False := by
  intro a316 a1 a9 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 7} {0, 2} {1, 3, 8} a316 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c29139 (h : TenSystem T Q) :
    Q {4, 5, 6, 7} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 8} → False := by
  intro a316 a2 a9 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 7} {0, 3} {1, 2, 8} a316 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c29146 (h : TenSystem T Q) :
    Q {4, 5, 6, 7} → ¬ T {0, 1, 8} → ¬ T {0, 2, 8} → ¬ T {0, 3, 8} → False := by
  intro a316 n7 n14 n20
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 5, 6, 7} {0, 8} {1, 2, 3} a316 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n7 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 8} = {0, 1, 8} by decide)) ht)
  · exact n14 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 8} = {0, 2, 8} by decide)) ht)
  · exact n20 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 8} = {0, 3, 8} by decide)) ht)

theorem c29263 (h : TenSystem T Q) :
    Q {4, 5, 6, 8} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 7} → False := by
  intro a317 a1 a2 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 8} {0, 1} {2, 3, 7} a317 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c29271 (h : TenSystem T Q) :
    Q {4, 5, 6, 8} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 7} → False := by
  intro a317 a1 a9 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 8} {0, 2} {1, 3, 7} a317 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c29279 (h : TenSystem T Q) :
    Q {4, 5, 6, 8} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 7} → False := by
  intro a317 a2 a9 a19
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 8} {0, 3} {1, 2, 7} a317 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)

theorem c29286 (h : TenSystem T Q) :
    Q {4, 5, 6, 8} → ¬ T {0, 1, 7} → ¬ T {0, 2, 7} → ¬ T {0, 3, 7} → False := by
  intro a317 n6 n13 n19
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 5, 6, 8} {0, 7} {1, 2, 3} a317 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n6 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 7} = {0, 1, 7} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 7} = {0, 2, 7} by decide)) ht)
  · exact n19 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 7} = {0, 3, 7} by decide)) ht)

theorem c29403 (h : TenSystem T Q) :
    Q {4, 5, 6, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 7} → False := by
  intro a318 a1 a2 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 9} {0, 1} {2, 3, 7} a318 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c29411 (h : TenSystem T Q) :
    Q {4, 5, 6, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 7} → False := by
  intro a318 a1 a9 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 9} {0, 2} {1, 3, 7} a318 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c29419 (h : TenSystem T Q) :
    Q {4, 5, 6, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 7} → False := by
  intro a318 a2 a9 a19
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 6, 9} {0, 3} {1, 2, 7} a318 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)

theorem c29426 (h : TenSystem T Q) :
    Q {4, 5, 6, 9} → ¬ T {0, 1, 7} → ¬ T {0, 2, 7} → ¬ T {0, 3, 7} → False := by
  intro a318 n6 n13 n19
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 5, 6, 9} {0, 7} {1, 2, 3} a318 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n6 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 7} = {0, 1, 7} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 7} = {0, 2, 7} by decide)) ht)
  · exact n19 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 7} = {0, 3, 7} by decide)) ht)

theorem c29543 (h : TenSystem T Q) :
    Q {4, 5, 7, 8} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 6} → False := by
  intro a319 a1 a2 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 7, 8} {0, 1} {2, 3, 6} a319 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c29551 (h : TenSystem T Q) :
    Q {4, 5, 7, 8} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 6} → False := by
  intro a319 a1 a9 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 7, 8} {0, 2} {1, 3, 6} a319 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c29559 (h : TenSystem T Q) :
    Q {4, 5, 7, 8} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 6} → False := by
  intro a319 a2 a9 a18
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 7, 8} {0, 3} {1, 2, 6} a319 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)

theorem c29566 (h : TenSystem T Q) :
    Q {4, 5, 7, 8} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 3, 6} → False := by
  intro a319 n5 n12 n18
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 5, 7, 8} {0, 6} {1, 2, 3} a319 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)

theorem c29683 (h : TenSystem T Q) :
    Q {4, 5, 7, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 6} → False := by
  intro a320 a1 a2 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 7, 9} {0, 1} {2, 3, 6} a320 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c29691 (h : TenSystem T Q) :
    Q {4, 5, 7, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 6} → False := by
  intro a320 a1 a9 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 7, 9} {0, 2} {1, 3, 6} a320 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c29699 (h : TenSystem T Q) :
    Q {4, 5, 7, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 6} → False := by
  intro a320 a2 a9 a18
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 7, 9} {0, 3} {1, 2, 6} a320 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)

theorem c29706 (h : TenSystem T Q) :
    Q {4, 5, 7, 9} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 3, 6} → False := by
  intro a320 n5 n12 n18
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 5, 7, 9} {0, 6} {1, 2, 3} a320 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)

theorem c29823 (h : TenSystem T Q) :
    Q {4, 5, 8, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 6} → False := by
  intro a321 a1 a2 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 8, 9} {0, 1} {2, 3, 6} a321 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c29831 (h : TenSystem T Q) :
    Q {4, 5, 8, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 6} → False := by
  intro a321 a1 a9 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 8, 9} {0, 2} {1, 3, 6} a321 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c29839 (h : TenSystem T Q) :
    Q {4, 5, 8, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 6} → False := by
  intro a321 a2 a9 a18
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 5, 8, 9} {0, 3} {1, 2, 6} a321 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)

theorem c29846 (h : TenSystem T Q) :
    Q {4, 5, 8, 9} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 3, 6} → False := by
  intro a321 n5 n12 n18
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 5, 8, 9} {0, 6} {1, 2, 3} a321 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)

theorem c29963 (h : TenSystem T Q) :
    Q {4, 6, 7, 8} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 5} → False := by
  intro a322 a1 a2 a4
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 7, 8} {0, 1} {2, 3, 5} a322 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases001
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases001.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}
theorem c3 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {0, 1, 2} → False := by
  intro a121 n1
  exact n1 (h.down {0, 1, 2, 3} {0, 1, 2} a121 (by decide) (by decide))

theorem c4 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ Q {0, 1, 2, 4} → ¬ Q {0, 1, 2, 5} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 1, 2, 9} → False := by
  intro a121 n122 n123 n124 n125 n126 n127
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 3} {0, 1, 2} a121 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 2} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n122 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 2} = {0, 1, 2, 4} by decide)) hS)
  · exact n123 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 2} = {0, 1, 2, 5} by decide)) hS)
  · exact n124 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 1, 2} = {0, 1, 2, 6} by decide)) hS)
  · exact n125 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 2} = {0, 1, 2, 7} by decide)) hS)
  · exact n126 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 2} = {0, 1, 2, 8} by decide)) hS)
  · exact n127 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 2} = {0, 1, 2, 9} by decide)) hS)

theorem c18 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {0, 1, 3} → False := by
  intro a121 n2
  exact n2 (h.down {0, 1, 2, 3} {0, 1, 3} a121 (by decide) (by decide))

theorem c19 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ Q {0, 1, 3, 4} → ¬ Q {0, 1, 3, 5} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 1, 3, 8} → ¬ Q {0, 1, 3, 9} → False := by
  intro a121 n128 n129 n130 n131 n132 n133
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 3} {0, 1, 3} a121 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 3} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n128 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 3} = {0, 1, 3, 4} by decide)) hS)
  · exact n129 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 3} = {0, 1, 3, 5} by decide)) hS)
  · exact n130 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 1, 3} = {0, 1, 3, 6} by decide)) hS)
  · exact n131 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 3} = {0, 1, 3, 7} by decide)) hS)
  · exact n132 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 3} = {0, 1, 3, 8} by decide)) hS)
  · exact n133 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 3} = {0, 1, 3, 9} by decide)) hS)

theorem c33 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {0, 1, 4} → False := by
  intro a122 n3
  exact n3 (h.down {0, 1, 2, 4} {0, 1, 4} a122 (by decide) (by decide))

theorem c35 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → ¬ T {0, 1, 4} → False := by
  intro a128 n3
  exact n3 (h.down {0, 1, 3, 4} {0, 1, 4} a128 (by decide) (by decide))

theorem c39 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ T {0, 1, 4} → False := by
  intro a135 n3
  exact n3 (h.down {0, 1, 4, 6} {0, 1, 4} a135 (by decide) (by decide))

theorem c40 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ Q {0, 1, 2, 4} → ¬ Q {0, 1, 3, 4} → ¬ Q {0, 1, 4, 5} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 1, 4, 9} → False := by
  intro a135 n122 n128 n134 n136 n137 n138
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 4, 6} {0, 1, 4} a135 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n122 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 4} = {0, 1, 2, 4} by decide)) hS)
  · exact n128 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n134 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 4} = {0, 1, 4, 5} by decide)) hS)
  · exact hne (by decide)
  · exact n136 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 4} = {0, 1, 4, 7} by decide)) hS)
  · exact n137 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 4} = {0, 1, 4, 8} by decide)) hS)
  · exact n138 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 4} = {0, 1, 4, 9} by decide)) hS)

theorem c41 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {0, 1, 4} → False := by
  intro a136 n3
  exact n3 (h.down {0, 1, 4, 7} {0, 1, 4} a136 (by decide) (by decide))

theorem c48 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → ¬ T {0, 1, 5} → False := by
  intro a123 n4
  exact n4 (h.down {0, 1, 2, 5} {0, 1, 5} a123 (by decide) (by decide))

theorem c50 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → ¬ T {0, 1, 5} → False := by
  intro a129 n4
  exact n4 (h.down {0, 1, 3, 5} {0, 1, 5} a129 (by decide) (by decide))

theorem c52 (h : TenSystem T Q) :
    Q {0, 1, 4, 5} → ¬ T {0, 1, 5} → False := by
  intro a134 n4
  exact n4 (h.down {0, 1, 4, 5} {0, 1, 5} a134 (by decide) (by decide))

theorem c54 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → ¬ T {0, 1, 5} → False := by
  intro a139 n4
  exact n4 (h.down {0, 1, 5, 6} {0, 1, 5} a139 (by decide) (by decide))

theorem c56 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → ¬ T {0, 1, 5} → False := by
  intro a140 n4
  exact n4 (h.down {0, 1, 5, 7} {0, 1, 5} a140 (by decide) (by decide))

theorem c58 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {0, 1, 5} → False := by
  intro a141 n4
  exact n4 (h.down {0, 1, 5, 8} {0, 1, 5} a141 (by decide) (by decide))

theorem c60 (h : TenSystem T Q) :
    Q {0, 1, 5, 9} → ¬ T {0, 1, 5} → False := by
  intro a142 n4
  exact n4 (h.down {0, 1, 5, 9} {0, 1, 5} a142 (by decide) (by decide))

theorem c62 (h : TenSystem T Q) :
    T {0, 1, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 1, 6, 9} → False := by
  intro a5 n124 n130 n135 n139 n143 n144 n145
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 1, 6} a5
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n124 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact n130 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact n135 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n139 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 6} = {0, 1, 6, 7} by decide)) hS)
  · exact n144 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 6} = {0, 1, 6, 8} by decide)) hS)
  · exact n145 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 6} = {0, 1, 6, 9} by decide)) hS)

theorem c63 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ T {0, 1, 6} → False := by
  intro a124 n5
  exact n5 (h.down {0, 1, 2, 6} {0, 1, 6} a124 (by decide) (by decide))

theorem c65 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {0, 1, 6} → False := by
  intro a130 n5
  exact n5 (h.down {0, 1, 3, 6} {0, 1, 6} a130 (by decide) (by decide))

theorem c66 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 1, 6, 9} → False := by
  intro a130 n124 n135 n139 n143 n144 n145
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 3, 6} {0, 1, 6} a130 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n124 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n135 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n139 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 6} = {0, 1, 6, 7} by decide)) hS)
  · exact n144 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 6} = {0, 1, 6, 8} by decide)) hS)
  · exact n145 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 6} = {0, 1, 6, 9} by decide)) hS)

theorem c67 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ T {0, 1, 6} → False := by
  intro a135 n5
  exact n5 (h.down {0, 1, 4, 6} {0, 1, 6} a135 (by decide) (by decide))

theorem c68 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 1, 6, 9} → False := by
  intro a135 n124 n130 n139 n143 n144 n145
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 4, 6} {0, 1, 6} a135 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n124 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact n130 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n139 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 6} = {0, 1, 6, 7} by decide)) hS)
  · exact n144 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 6} = {0, 1, 6, 8} by decide)) hS)
  · exact n145 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 6} = {0, 1, 6, 9} by decide)) hS)

theorem c69 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → ¬ T {0, 1, 6} → False := by
  intro a139 n5
  exact n5 (h.down {0, 1, 5, 6} {0, 1, 6} a139 (by decide) (by decide))

theorem c73 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → ¬ T {0, 1, 6} → False := by
  intro a144 n5
  exact n5 (h.down {0, 1, 6, 8} {0, 1, 6} a144 (by decide) (by decide))

theorem c76 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 6, 8} → False := by
  intro a145 n124 n130 n135 n139 n143 n144
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 6, 9} {0, 1, 6} a145 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n124 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact n130 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact n135 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n139 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 6} = {0, 1, 6, 7} by decide)) hS)
  · exact n144 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 6} = {0, 1, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c78 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → ¬ T {0, 1, 7} → False := by
  intro a125 n6
  exact n6 (h.down {0, 1, 2, 7} {0, 1, 7} a125 (by decide) (by decide))

theorem c80 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → ¬ T {0, 1, 7} → False := by
  intro a131 n6
  exact n6 (h.down {0, 1, 3, 7} {0, 1, 7} a131 (by decide) (by decide))

theorem c81 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 7, 8} → ¬ Q {0, 1, 7, 9} → False := by
  intro a131 n125 n136 n140 n143 n146 n147
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 3, 7} {0, 1, 7} a131 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n125 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n136 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 7} = {0, 1, 4, 7} by decide)) hS)
  · exact n140 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact n143 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 1, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n146 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 7} = {0, 1, 7, 8} by decide)) hS)
  · exact n147 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 1, 7} = {0, 1, 7, 9} by decide)) hS)

theorem c82 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {0, 1, 7} → False := by
  intro a136 n6
  exact n6 (h.down {0, 1, 4, 7} {0, 1, 7} a136 (by decide) (by decide))

theorem c84 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → ¬ T {0, 1, 7} → False := by
  intro a140 n6
  exact n6 (h.down {0, 1, 5, 7} {0, 1, 7} a140 (by decide) (by decide))

theorem c95 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → ¬ T {0, 1, 8} → False := by
  intro a132 n7
  exact n7 (h.down {0, 1, 3, 8} {0, 1, 8} a132 (by decide) (by decide))

theorem c97 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → ¬ T {0, 1, 8} → False := by
  intro a137 n7
  exact n7 (h.down {0, 1, 4, 8} {0, 1, 8} a137 (by decide) (by decide))

theorem c99 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {0, 1, 8} → False := by
  intro a141 n7
  exact n7 (h.down {0, 1, 5, 8} {0, 1, 8} a141 (by decide) (by decide))

theorem c105 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → ¬ T {0, 1, 8} → False := by
  intro a148 n7
  exact n7 (h.down {0, 1, 8, 9} {0, 1, 8} a148 (by decide) (by decide))

theorem c107 (h : TenSystem T Q) :
    T {0, 1, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 1, 4, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {0, 1, 8, 9} → False := by
  intro a8 n127 n133 n138 n142 n145 n147 n148
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 1, 9} a8
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n127 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact n133 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact n138 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 9} = {0, 1, 4, 9} by decide)) hS)
  · exact n142 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact n145 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 1, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact n147 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact n148 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c108 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {0, 1, 9} → False := by
  intro a127 n8
  exact n8 (h.down {0, 1, 2, 9} {0, 1, 9} a127 (by decide) (by decide))

theorem c110 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {0, 1, 9} → False := by
  intro a133 n8
  exact n8 (h.down {0, 1, 3, 9} {0, 1, 9} a133 (by decide) (by decide))

theorem c113 (h : TenSystem T Q) :
    Q {0, 1, 4, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {0, 1, 8, 9} → False := by
  intro a138 n127 n133 n142 n145 n147 n148
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 4, 9} {0, 1, 9} a138 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n127 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact n133 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n142 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact n145 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 1, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact n147 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 1, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact n148 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c119 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 1, 4, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 1, 8, 9} → False := by
  intro a147 n127 n133 n138 n142 n145 n148
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 7, 9} {0, 1, 9} a147 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 1, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n127 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 1, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact n133 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 1, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact n138 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 1, 9} = {0, 1, 4, 9} by decide)) hS)
  · exact n142 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 1, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact n145 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 1, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n148 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 1, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c123 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {0, 2, 3} → False := by
  intro a121 n9
  exact n9 (h.down {0, 1, 2, 3} {0, 2, 3} a121 (by decide) (by decide))

theorem c124 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ Q {0, 2, 3, 4} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 2, 3, 6} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 3, 9} → False := by
  intro a121 n149 n150 n151 n152 n153 n154
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 3} {0, 2, 3} a121 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 3} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n149 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 3} = {0, 2, 3, 4} by decide)) hS)
  · exact n150 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 3} = {0, 2, 3, 5} by decide)) hS)
  · exact n151 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 3} = {0, 2, 3, 6} by decide)) hS)
  · exact n152 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 3} = {0, 2, 3, 7} by decide)) hS)
  · exact n153 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 3} = {0, 2, 3, 8} by decide)) hS)
  · exact n154 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 3} = {0, 2, 3, 9} by decide)) hS)

theorem c137 (h : TenSystem T Q) :
    T {0, 2, 4} → ¬ Q {0, 1, 2, 4} → ¬ Q {0, 2, 3, 4} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 4, 9} → False := by
  intro a10 n122 n149 n155 n156 n157 n158 n159
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 2, 4} a10
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n122 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 4} = {0, 1, 2, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n149 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n155 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 4} = {0, 2, 4, 5} by decide)) hS)
  · exact n156 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 4} = {0, 2, 4, 6} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 4} = {0, 2, 4, 7} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 4} = {0, 2, 4, 8} by decide)) hS)
  · exact n159 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 4} = {0, 2, 4, 9} by decide)) hS)

theorem c138 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {0, 2, 4} → False := by
  intro a122 n10
  exact n10 (h.down {0, 1, 2, 4} {0, 2, 4} a122 (by decide) (by decide))

theorem c140 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ T {0, 2, 4} → False := by
  intro a149 n10
  exact n10 (h.down {0, 2, 3, 4} {0, 2, 4} a149 (by decide) (by decide))

theorem c141 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ Q {0, 1, 2, 4} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 4, 9} → False := by
  intro a149 n122 n155 n156 n157 n158 n159
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 4} {0, 2, 4} a149 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n122 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 4} = {0, 1, 2, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n155 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 4} = {0, 2, 4, 5} by decide)) hS)
  · exact n156 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 4} = {0, 2, 4, 6} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 4} = {0, 2, 4, 7} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 4} = {0, 2, 4, 8} by decide)) hS)
  · exact n159 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 4} = {0, 2, 4, 9} by decide)) hS)

theorem c142 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → ¬ T {0, 2, 4} → False := by
  intro a155 n10
  exact n10 (h.down {0, 2, 4, 5} {0, 2, 4} a155 (by decide) (by decide))

theorem c144 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {0, 2, 4} → False := by
  intro a156 n10
  exact n10 (h.down {0, 2, 4, 6} {0, 2, 4} a156 (by decide) (by decide))

theorem c146 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {0, 2, 4} → False := by
  intro a157 n10
  exact n10 (h.down {0, 2, 4, 7} {0, 2, 4} a157 (by decide) (by decide))

theorem c148 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → ¬ T {0, 2, 4} → False := by
  intro a158 n10
  exact n10 (h.down {0, 2, 4, 8} {0, 2, 4} a158 (by decide) (by decide))

theorem c150 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {0, 2, 4} → False := by
  intro a159 n10
  exact n10 (h.down {0, 2, 4, 9} {0, 2, 4} a159 (by decide) (by decide))

theorem c152 (h : TenSystem T Q) :
    T {0, 2, 5} → ¬ Q {0, 1, 2, 5} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 2, 5, 6} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 5, 9} → False := by
  intro a11 n123 n150 n155 n160 n161 n162 n163
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 2, 5} a11
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n123 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 5} = {0, 1, 2, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n150 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 5} = {0, 2, 3, 5} by decide)) hS)
  · exact n155 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 5} = {0, 2, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n160 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 5} = {0, 2, 5, 6} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 5} = {0, 2, 5, 7} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 5} = {0, 2, 5, 8} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 5} = {0, 2, 5, 9} by decide)) hS)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases006
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases006.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c475 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 8, 9} → False := by
  intro a190 n144 n165 n180 n196 n201 n203
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 8} {0, 6, 8} a190 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n144 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 8} = {0, 1, 6, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 6, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n203 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 8} = {0, 6, 8, 9} by decide)) hS)

theorem c476 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {0, 6, 8} → False := by
  intro a196 n32
  exact n32 (h.down {0, 5, 6, 8} {0, 6, 8} a196 (by decide) (by decide))

theorem c481 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 6, 7, 8} → False := by
  intro a203 n144 n165 n180 n190 n196 n201
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 6, 8, 9} {0, 6, 8} a203 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n144 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 8} = {0, 1, 6, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n196 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 6, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c482 (h : TenSystem T Q) :
    T {0, 6, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {0, 6, 8, 9} → False := by
  intro a33 n145 n166 n181 n191 n197 n202 n203
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 6, 9} a33
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n145 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 9} = {0, 4, 6, 9} by decide)) hS)
  · exact n197 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 9} = {0, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n202 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 6, 9} = {0, 6, 7, 9} by decide)) hS)
  · exact n203 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 6, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c485 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {0, 6, 9} → False := by
  intro a166 n33
  exact n33 (h.down {0, 2, 6, 9} {0, 6, 9} a166 (by decide) (by decide))

theorem c491 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → ¬ T {0, 6, 9} → False := by
  intro a197 n33
  exact n33 (h.down {0, 5, 6, 9} {0, 6, 9} a197 (by decide) (by decide))

theorem c494 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {0, 6, 8, 9} → False := by
  intro a202 n145 n166 n181 n191 n197 n203
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 6, 7, 9} {0, 6, 9} a202 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n145 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 9} = {0, 4, 6, 9} by decide)) hS)
  · exact n197 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 9} = {0, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n203 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 6, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c495 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ T {0, 6, 9} → False := by
  intro a203 n33
  exact n33 (h.down {0, 6, 8, 9} {0, 6, 9} a203 (by decide) (by decide))

theorem c497 (h : TenSystem T Q) :
    T {0, 7, 8} → ¬ Q {0, 1, 7, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 7, 8, 9} → False := by
  intro a34 n146 n167 n182 n192 n198 n201 n204
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 7, 8} a34
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n146 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 7, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact n182 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 7, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact n192 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 7, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact n201 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 7, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 7, 8} = {0, 7, 8, 9} by decide)) hS)

theorem c501 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → ¬ Q {0, 1, 7, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 7, 8, 9} → False := by
  intro a167 n146 n182 n192 n198 n201 n204
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 7, 8} {0, 7, 8} a167 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n146 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n182 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 7, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact n192 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 7, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact n201 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 7, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 7, 8} = {0, 7, 8, 9} by decide)) hS)

theorem c503 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → ¬ Q {0, 1, 7, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 7, 8, 9} → False := by
  intro a182 n146 n167 n192 n198 n201 n204
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 7, 8} {0, 7, 8} a182 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n146 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 7, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n192 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 7, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact n201 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 7, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 7, 8} = {0, 7, 8, 9} by decide)) hS)

theorem c506 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {0, 7, 8} → False := by
  intro a198 n34
  exact n34 (h.down {0, 5, 7, 8} {0, 7, 8} a198 (by decide) (by decide))

theorem c509 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → ¬ Q {0, 1, 7, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 7, 8, 9} → False := by
  intro a201 n146 n167 n182 n192 n198 n204
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 6, 7, 8} {0, 7, 8} a201 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n146 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 7, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact n182 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 7, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact n192 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 7, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 7, 8} = {0, 7, 8, 9} by decide)) hS)

theorem c517 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {0, 7, 9} → False := by
  intro a183 n35
  exact n35 (h.down {0, 3, 7, 9} {0, 7, 9} a183 (by decide) (by decide))

theorem c519 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {0, 7, 9} → False := by
  intro a193 n35
  exact n35 (h.down {0, 4, 7, 9} {0, 7, 9} a193 (by decide) (by decide))

theorem c520 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {0, 2, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 5, 7, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {0, 7, 8, 9} → False := by
  intro a193 n147 n168 n183 n199 n202 n204
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 7, 9} {0, 7, 9} a193 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n147 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 7, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 7, 9} = {0, 2, 7, 9} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n199 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 7, 9} = {0, 5, 7, 9} by decide)) hS)
  · exact n202 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 7, 9} = {0, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 7, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c522 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {0, 2, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 4, 7, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {0, 7, 8, 9} → False := by
  intro a199 n147 n168 n183 n193 n202 n204
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 7, 9} {0, 7, 9} a199 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n147 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 7, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 7, 9} = {0, 2, 7, 9} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n193 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 7, 9} = {0, 4, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n202 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 7, 9} = {0, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 7, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c523 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ T {0, 7, 9} → False := by
  intro a202 n35
  exact n35 (h.down {0, 6, 7, 9} {0, 7, 9} a202 (by decide) (by decide))

theorem c525 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → ¬ T {0, 7, 9} → False := by
  intro a204 n35
  exact n35 (h.down {0, 7, 8, 9} {0, 7, 9} a204 (by decide) (by decide))

theorem c527 (h : TenSystem T Q) :
    T {0, 8, 9} → ¬ Q {0, 1, 8, 9} → ¬ Q {0, 2, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {0, 4, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {0, 7, 8, 9} → False := by
  intro a36 n148 n169 n184 n194 n200 n203 n204
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 8, 9} a36
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n148 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 8, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact n169 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 8, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact n184 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n194 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 8, 9} = {0, 4, 8, 9} by decide)) hS)
  · exact n200 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 8, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact n203 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 8, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact n204 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 8, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c532 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {0, 8, 9} → False := by
  intro a184 n36
  exact n36 (h.down {0, 3, 8, 9} {0, 8, 9} a184 (by decide) (by decide))

theorem c534 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ T {0, 8, 9} → False := by
  intro a194 n36
  exact n36 (h.down {0, 4, 8, 9} {0, 8, 9} a194 (by decide) (by decide))

theorem c536 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {0, 8, 9} → False := by
  intro a200 n36
  exact n36 (h.down {0, 5, 8, 9} {0, 8, 9} a200 (by decide) (by decide))

theorem c538 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ T {0, 8, 9} → False := by
  intro a203 n36
  exact n36 (h.down {0, 6, 8, 9} {0, 8, 9} a203 (by decide) (by decide))

theorem c539 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ Q {0, 1, 8, 9} → ¬ Q {0, 2, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {0, 4, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {0, 7, 8, 9} → False := by
  intro a203 n148 n169 n184 n194 n200 n204
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 6, 8, 9} {0, 8, 9} a203 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n148 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 8, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact n169 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 8, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact n184 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n194 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 8, 9} = {0, 4, 8, 9} by decide)) hS)
  · exact n200 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 8, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n204 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 8, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c540 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → ¬ T {0, 8, 9} → False := by
  intro a204 n36
  exact n36 (h.down {0, 7, 8, 9} {0, 8, 9} a204 (by decide) (by decide))

theorem c543 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {1, 2, 3} → False := by
  intro a121 n37
  exact n37 (h.down {0, 1, 2, 3} {1, 2, 3} a121 (by decide) (by decide))

theorem c544 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ Q {1, 2, 3, 4} → ¬ Q {1, 2, 3, 5} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 3, 7} → ¬ Q {1, 2, 3, 8} → ¬ Q {1, 2, 3, 9} → False := by
  intro a121 n205 n206 n207 n208 n209 n210
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 3} {1, 2, 3} a121 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 3} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n205 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 3} = {1, 2, 3, 4} by decide)) hS)
  · exact n206 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 3} = {1, 2, 3, 5} by decide)) hS)
  · exact n207 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 3} = {1, 2, 3, 6} by decide)) hS)
  · exact n208 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 3} = {1, 2, 3, 7} by decide)) hS)
  · exact n209 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 3} = {1, 2, 3, 8} by decide)) hS)
  · exact n210 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 3} = {1, 2, 3, 9} by decide)) hS)

theorem c557 (h : TenSystem T Q) :
    T {1, 2, 4} → ¬ Q {0, 1, 2, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 2, 4, 7} → ¬ Q {1, 2, 4, 8} → ¬ Q {1, 2, 4, 9} → False := by
  intro a38 n122 n205 n211 n212 n213 n214 n215
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 2, 4} a38
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n122 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 4} = {0, 1, 2, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n205 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n211 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 4} = {1, 2, 4, 5} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 4} = {1, 2, 4, 6} by decide)) hS)
  · exact n213 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 4} = {1, 2, 4, 7} by decide)) hS)
  · exact n214 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 4} = {1, 2, 4, 8} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 4} = {1, 2, 4, 9} by decide)) hS)

theorem c558 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {1, 2, 4} → False := by
  intro a122 n38
  exact n38 (h.down {0, 1, 2, 4} {1, 2, 4} a122 (by decide) (by decide))

theorem c560 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {1, 2, 4} → False := by
  intro a205 n38
  exact n38 (h.down {1, 2, 3, 4} {1, 2, 4} a205 (by decide) (by decide))

theorem c562 (h : TenSystem T Q) :
    Q {1, 2, 4, 5} → ¬ T {1, 2, 4} → False := by
  intro a211 n38
  exact n38 (h.down {1, 2, 4, 5} {1, 2, 4} a211 (by decide) (by decide))

theorem c564 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → ¬ T {1, 2, 4} → False := by
  intro a212 n38
  exact n38 (h.down {1, 2, 4, 6} {1, 2, 4} a212 (by decide) (by decide))

theorem c565 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → ¬ Q {0, 1, 2, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 2, 4, 7} → ¬ Q {1, 2, 4, 8} → ¬ Q {1, 2, 4, 9} → False := by
  intro a212 n122 n205 n211 n213 n214 n215
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 4, 6} {1, 2, 4} a212 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n122 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 4} = {0, 1, 2, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n205 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n211 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 4} = {1, 2, 4, 5} by decide)) hS)
  · exact hne (by decide)
  · exact n213 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 4} = {1, 2, 4, 7} by decide)) hS)
  · exact n214 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 4} = {1, 2, 4, 8} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 4} = {1, 2, 4, 9} by decide)) hS)

theorem c566 (h : TenSystem T Q) :
    Q {1, 2, 4, 7} → ¬ T {1, 2, 4} → False := by
  intro a213 n38
  exact n38 (h.down {1, 2, 4, 7} {1, 2, 4} a213 (by decide) (by decide))

theorem c570 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → ¬ T {1, 2, 4} → False := by
  intro a215 n38
  exact n38 (h.down {1, 2, 4, 9} {1, 2, 4} a215 (by decide) (by decide))

theorem c572 (h : TenSystem T Q) :
    T {1, 2, 5} → ¬ Q {0, 1, 2, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 2, 5, 9} → False := by
  intro a39 n123 n206 n211 n216 n217 n218 n219
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 2, 5} a39
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n123 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 5} = {0, 1, 2, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n206 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact n211 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 5} = {1, 2, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 5} = {1, 2, 5, 6} by decide)) hS)
  · exact n217 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 5} = {1, 2, 5, 7} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 5} = {1, 2, 5, 8} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 5} = {1, 2, 5, 9} by decide)) hS)

theorem c573 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → ¬ T {1, 2, 5} → False := by
  intro a123 n39
  exact n39 (h.down {0, 1, 2, 5} {1, 2, 5} a123 (by decide) (by decide))

theorem c575 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → ¬ T {1, 2, 5} → False := by
  intro a206 n39
  exact n39 (h.down {1, 2, 3, 5} {1, 2, 5} a206 (by decide) (by decide))

theorem c576 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → ¬ Q {0, 1, 2, 5} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 2, 5, 9} → False := by
  intro a206 n123 n211 n216 n217 n218 n219
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 3, 5} {1, 2, 5} a206 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n123 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 5} = {0, 1, 2, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n211 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 5} = {1, 2, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 5} = {1, 2, 5, 6} by decide)) hS)
  · exact n217 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 5} = {1, 2, 5, 7} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 5} = {1, 2, 5, 8} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 5} = {1, 2, 5, 9} by decide)) hS)

theorem c579 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → ¬ T {1, 2, 5} → False := by
  intro a216 n39
  exact n39 (h.down {1, 2, 5, 6} {1, 2, 5} a216 (by decide) (by decide))

theorem c581 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {1, 2, 5} → False := by
  intro a217 n39
  exact n39 (h.down {1, 2, 5, 7} {1, 2, 5} a217 (by decide) (by decide))

theorem c583 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → ¬ T {1, 2, 5} → False := by
  intro a218 n39
  exact n39 (h.down {1, 2, 5, 8} {1, 2, 5} a218 (by decide) (by decide))

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases076
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases076.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c29971 (h : TenSystem T Q) :
    Q {4, 6, 7, 8} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 5} → False := by
  intro a322 a1 a9 a11
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 7, 8} {0, 2} {1, 3, 5} a322 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)

theorem c29979 (h : TenSystem T Q) :
    Q {4, 6, 7, 8} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 5} → False := by
  intro a322 a2 a9 a17
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 7, 8} {0, 3} {1, 2, 5} a322 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)

theorem c29986 (h : TenSystem T Q) :
    Q {4, 6, 7, 8} → ¬ T {0, 1, 5} → ¬ T {0, 2, 5} → ¬ T {0, 3, 5} → False := by
  intro a322 n4 n11 n17
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 6, 7, 8} {0, 5} {1, 2, 3} a322 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) ht)

theorem c30103 (h : TenSystem T Q) :
    Q {4, 6, 7, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 5} → False := by
  intro a323 a1 a2 a4
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 7, 9} {0, 1} {2, 3, 5} a323 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)

theorem c30111 (h : TenSystem T Q) :
    Q {4, 6, 7, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 5} → False := by
  intro a323 a1 a9 a11
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 7, 9} {0, 2} {1, 3, 5} a323 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)

theorem c30119 (h : TenSystem T Q) :
    Q {4, 6, 7, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 5} → False := by
  intro a323 a2 a9 a17
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 7, 9} {0, 3} {1, 2, 5} a323 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)

theorem c30126 (h : TenSystem T Q) :
    Q {4, 6, 7, 9} → ¬ T {0, 1, 5} → ¬ T {0, 2, 5} → ¬ T {0, 3, 5} → False := by
  intro a323 n4 n11 n17
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 6, 7, 9} {0, 5} {1, 2, 3} a323 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) ht)

theorem c30243 (h : TenSystem T Q) :
    Q {4, 6, 8, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 5} → False := by
  intro a324 a1 a2 a4
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 8, 9} {0, 1} {2, 3, 5} a324 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)

theorem c30251 (h : TenSystem T Q) :
    Q {4, 6, 8, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 5} → False := by
  intro a324 a1 a9 a11
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 8, 9} {0, 2} {1, 3, 5} a324 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)

theorem c30259 (h : TenSystem T Q) :
    Q {4, 6, 8, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 5} → False := by
  intro a324 a2 a9 a17
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 6, 8, 9} {0, 3} {1, 2, 5} a324 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)

theorem c30266 (h : TenSystem T Q) :
    Q {4, 6, 8, 9} → ¬ T {0, 1, 5} → ¬ T {0, 2, 5} → ¬ T {0, 3, 5} → False := by
  intro a324 n4 n11 n17
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 6, 8, 9} {0, 5} {1, 2, 3} a324 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) ht)

theorem c30383 (h : TenSystem T Q) :
    Q {4, 7, 8, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 5} → False := by
  intro a325 a1 a2 a4
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 7, 8, 9} {0, 1} {2, 3, 5} a325 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)

theorem c30391 (h : TenSystem T Q) :
    Q {4, 7, 8, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 5} → False := by
  intro a325 a1 a9 a11
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 7, 8, 9} {0, 2} {1, 3, 5} a325 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)

theorem c30399 (h : TenSystem T Q) :
    Q {4, 7, 8, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 5} → False := by
  intro a325 a2 a9 a17
  obtain ⟨w, hw, ht⟩ := three_neg h {4, 7, 8, 9} {0, 3} {1, 2, 5} a325 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)

theorem c30406 (h : TenSystem T Q) :
    Q {4, 7, 8, 9} → ¬ T {0, 1, 5} → ¬ T {0, 2, 5} → ¬ T {0, 3, 5} → False := by
  intro a325 n4 n11 n17
  obtain ⟨w, hw, ht⟩ := three_pos h {4, 7, 8, 9} {0, 5} {1, 2, 3} a325 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) ht)

theorem c30523 (h : TenSystem T Q) :
    Q {5, 6, 7, 8} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 4} → False := by
  intro a326 a1 a2 a3
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 7, 8} {0, 1} {2, 3, 4} a326 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)

theorem c30531 (h : TenSystem T Q) :
    Q {5, 6, 7, 8} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 4} → False := by
  intro a326 a1 a9 a10
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 7, 8} {0, 2} {1, 3, 4} a326 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)

theorem c30539 (h : TenSystem T Q) :
    Q {5, 6, 7, 8} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 4} → False := by
  intro a326 a2 a9 a16
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 7, 8} {0, 3} {1, 2, 4} a326 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)

theorem c30546 (h : TenSystem T Q) :
    Q {5, 6, 7, 8} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → False := by
  intro a326 n3 n10 n16
  obtain ⟨w, hw, ht⟩ := three_pos h {5, 6, 7, 8} {0, 4} {1, 2, 3} a326 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)

theorem c30663 (h : TenSystem T Q) :
    Q {5, 6, 7, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 4} → False := by
  intro a327 a1 a2 a3
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 7, 9} {0, 1} {2, 3, 4} a327 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)

theorem c30671 (h : TenSystem T Q) :
    Q {5, 6, 7, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 4} → False := by
  intro a327 a1 a9 a10
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 7, 9} {0, 2} {1, 3, 4} a327 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)

theorem c30679 (h : TenSystem T Q) :
    Q {5, 6, 7, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 4} → False := by
  intro a327 a2 a9 a16
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 7, 9} {0, 3} {1, 2, 4} a327 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)

theorem c30686 (h : TenSystem T Q) :
    Q {5, 6, 7, 9} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → False := by
  intro a327 n3 n10 n16
  obtain ⟨w, hw, ht⟩ := three_pos h {5, 6, 7, 9} {0, 4} {1, 2, 3} a327 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)

theorem c30803 (h : TenSystem T Q) :
    Q {5, 6, 8, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 4} → False := by
  intro a328 a1 a2 a3
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 8, 9} {0, 1} {2, 3, 4} a328 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)

theorem c30811 (h : TenSystem T Q) :
    Q {5, 6, 8, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 4} → False := by
  intro a328 a1 a9 a10
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 8, 9} {0, 2} {1, 3, 4} a328 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)

theorem c30819 (h : TenSystem T Q) :
    Q {5, 6, 8, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 4} → False := by
  intro a328 a2 a9 a16
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 6, 8, 9} {0, 3} {1, 2, 4} a328 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)

theorem c30826 (h : TenSystem T Q) :
    Q {5, 6, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → False := by
  intro a328 n3 n10 n16
  obtain ⟨w, hw, ht⟩ := three_pos h {5, 6, 8, 9} {0, 4} {1, 2, 3} a328 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)

private theorem c30943 (h : TenSystem T Q) :
    Q {5, 7, 8, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 4} → False := by
  intro a329 a1 a2 a3
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 7, 8, 9} {0, 1} {2, 3, 4} a329 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)

private theorem c30951 (h : TenSystem T Q) :
    Q {5, 7, 8, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 4} → False := by
  intro a329 a1 a9 a10
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 7, 8, 9} {0, 2} {1, 3, 4} a329 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)

private theorem c30959 (h : TenSystem T Q) :
    Q {5, 7, 8, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 4} → False := by
  intro a329 a2 a9 a16
  obtain ⟨w, hw, ht⟩ := three_neg h {5, 7, 8, 9} {0, 3} {1, 2, 4} a329 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)

private theorem c30966 (h : TenSystem T Q) :
    Q {5, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → False := by
  intro a329 n3 n10 n16
  obtain ⟨w, hw, ht⟩ := three_pos h {5, 7, 8, 9} {0, 4} {1, 2, 3} a329 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)

private theorem c31083 (h : TenSystem T Q) :
    Q {6, 7, 8, 9} → T {0, 1, 2} → T {0, 1, 3} → T {0, 1, 4} → False := by
  intro a330 a1 a2 a3
  obtain ⟨w, hw, ht⟩ := three_neg h {6, 7, 8, 9} {0, 1} {2, 3, 4} a330 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)

private theorem c31091 (h : TenSystem T Q) :
    Q {6, 7, 8, 9} → T {0, 1, 2} → T {0, 2, 3} → T {0, 2, 4} → False := by
  intro a330 a1 a9 a10
  obtain ⟨w, hw, ht⟩ := three_neg h {6, 7, 8, 9} {0, 2} {1, 3, 4} a330 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)

private theorem c31099 (h : TenSystem T Q) :
    Q {6, 7, 8, 9} → T {0, 1, 3} → T {0, 2, 3} → T {0, 3, 4} → False := by
  intro a330 a2 a9 a16
  obtain ⟨w, hw, ht⟩ := three_neg h {6, 7, 8, 9} {0, 3} {1, 2, 4} a330 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)

private theorem c31106 (h : TenSystem T Q) :
    Q {6, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → False := by
  intro a330 n3 n10 n16
  obtain ⟨w, hw, ht⟩ := three_pos h {6, 7, 8, 9} {0, 4} {1, 2, 3} a330 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)

theorem c31202 (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 1, 2, 3} → False := by
  intro n121
  exact n121 h0
theorem c31203 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 1, 2} → False := by
  classical
  intro n1
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c3 h u0_121 n1

theorem c31204 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 1, 3} → False := by
  classical
  intro n2
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c18 h u0_121 n2

theorem c31205 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 2, 3} → False := by
  classical
  intro n9
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c123 h u0_121 n9

theorem c31206 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 3} → False := by
  classical
  intro n37
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c543 h u0_121 n37

theorem c31207 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {6, 7, 8, 9} → False := by
  classical
  intro a330
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c31083 h a330 u0_1 u1_2 hv
  have u4_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c31091 h a330 u0_1 u2_9 hv
  have u5_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c31099 h a330 u1_2 u2_9 hv
  exact c31106 h a330 u3_3 u4_10 u5_16

theorem c31208 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {5, 7, 8, 9} → False := by
  classical
  intro a329
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c30943 h a329 u0_1 u1_2 hv
  have u4_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c30951 h a329 u0_1 u2_9 hv
  have u5_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c30959 h a329 u1_2 u2_9 hv
  exact c30966 h a329 u3_3 u4_10 u5_16

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases077
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases077.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31209 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {5, 6, 8, 9} → False := by
  classical
  intro a328
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c30803 h a328 u0_1 u1_2 hv
  have u4_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c30811 h a328 u0_1 u2_9 hv
  have u5_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c30819 h a328 u1_2 u2_9 hv
  exact c30826 h a328 u3_3 u4_10 u5_16

theorem c31210 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {5, 6, 7, 9} → False := by
  classical
  intro a327
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c30663 h a327 u0_1 u1_2 hv
  have u4_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c30671 h a327 u0_1 u2_9 hv
  have u5_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c30679 h a327 u1_2 u2_9 hv
  exact c30686 h a327 u3_3 u4_10 u5_16

theorem c31211 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {5, 6, 7, 8} → False := by
  classical
  intro a326
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c30523 h a326 u0_1 u1_2 hv
  have u4_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c30531 h a326 u0_1 u2_9 hv
  have u5_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c30539 h a326 u1_2 u2_9 hv
  exact c30546 h a326 u3_3 u4_10 u5_16

theorem c31212 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 7, 8, 9} → False := by
  classical
  intro a325
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c30383 h a325 u0_1 u1_2 hv
  have u4_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c30391 h a325 u0_1 u2_9 hv
  have u5_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c30399 h a325 u1_2 u2_9 hv
  exact c30406 h a325 u3_4 u4_11 u5_17

theorem c31213 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 6, 8, 9} → False := by
  classical
  intro a324
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c30243 h a324 u0_1 u1_2 hv
  have u4_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c30251 h a324 u0_1 u2_9 hv
  have u5_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c30259 h a324 u1_2 u2_9 hv
  exact c30266 h a324 u3_4 u4_11 u5_17

theorem c31214 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 6, 7, 9} → False := by
  classical
  intro a323
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c30103 h a323 u0_1 u1_2 hv
  have u4_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c30111 h a323 u0_1 u2_9 hv
  have u5_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c30119 h a323 u1_2 u2_9 hv
  exact c30126 h a323 u3_4 u4_11 u5_17

theorem c31215 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 6, 7, 8} → False := by
  classical
  intro a322
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c29963 h a322 u0_1 u1_2 hv
  have u4_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c29971 h a322 u0_1 u2_9 hv
  have u5_17 : ¬ T {0, 3, 5} := by
    intro hv
    exact c29979 h a322 u1_2 u2_9 hv
  exact c29986 h a322 u3_4 u4_11 u5_17

theorem c31216 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 5, 8, 9} → False := by
  classical
  intro a321
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c29823 h a321 u0_1 u1_2 hv
  have u4_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c29831 h a321 u0_1 u2_9 hv
  have u5_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c29839 h a321 u1_2 u2_9 hv
  exact c29846 h a321 u3_5 u4_12 u5_18

theorem c31217 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 5, 7, 9} → False := by
  classical
  intro a320
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c29683 h a320 u0_1 u1_2 hv
  have u4_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c29691 h a320 u0_1 u2_9 hv
  have u5_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c29699 h a320 u1_2 u2_9 hv
  exact c29706 h a320 u3_5 u4_12 u5_18

theorem c31218 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 5, 7, 8} → False := by
  classical
  intro a319
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c29543 h a319 u0_1 u1_2 hv
  have u4_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c29551 h a319 u0_1 u2_9 hv
  have u5_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c29559 h a319 u1_2 u2_9 hv
  exact c29566 h a319 u3_5 u4_12 u5_18

theorem c31219 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 5, 6, 9} → False := by
  classical
  intro a318
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c29403 h a318 u0_1 u1_2 hv
  have u4_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c29411 h a318 u0_1 u2_9 hv
  have u5_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c29419 h a318 u1_2 u2_9 hv
  exact c29426 h a318 u3_6 u4_13 u5_19

theorem c31220 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 5, 6, 8} → False := by
  classical
  intro a317
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c29263 h a317 u0_1 u1_2 hv
  have u4_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c29271 h a317 u0_1 u2_9 hv
  have u5_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c29279 h a317 u1_2 u2_9 hv
  exact c29286 h a317 u3_6 u4_13 u5_19

theorem c31221 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {4, 5, 6, 7} → False := by
  classical
  intro a316
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c29123 h a316 u0_1 u1_2 hv
  have u4_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c29131 h a316 u0_1 u2_9 hv
  have u5_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c29139 h a316 u1_2 u2_9 hv
  exact c29146 h a316 u3_7 u4_14 u5_20

theorem c31226 (h : TenSystem T Q) :
    ¬ Q {2, 4, 6, 8} → ¬ Q {2, 4, 6, 9} → ¬ Q {0, 2, 4, 6} → T {2, 4, 6} →
      ¬ Q {2, 4, 5, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {2, 3, 4, 6} → False := by
  classical
  intro n281 n282 n156 a72 n276 n212 n262
  have u0_280 : Q {2, 4, 6, 7} := by
    by_contra hv
    exact c1067 h a72 n156 n212 n262 n276 hv n281 n282
  exact c1077 h u0_280 n156 n212 n262 n276 n281 n282

private theorem c31227 (h : TenSystem T Q) :
    T {3, 5, 7} → ¬ Q {2, 3, 4, 6} → T {1, 5, 7} → T {0, 5, 7} →
      ¬ Q {0, 2, 4, 6} → ¬ Q {1, 2, 4, 6} → T {2, 4, 6} → ¬ Q {2, 4, 5, 6} → False := by
  classical
  intro a92 n262 a56 a28 n156 n212 a72 n276
  have u0_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24319 h hv a28 a56 a92
  have u1_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24459 h hv a28 a56 a92
  exact c31226 h u0_281 u1_282 n156 a72 n276 n212 n262

theorem c31228 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 8, 9} → Q {3, 7, 8, 9} → T {0, 1, 4} → False := by
  classical
  intro a314 a315 a3
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u4_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u5_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u6_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u1_1 hv
  have u7_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c28965 h a315 a3 hv
  have u8_55 : T {1, 5, 6} := by
    by_contra hv
    exact c29100 h a315 hv u7_76 u6_101
  have u9_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28971 h a315 hv u8_55
  have u10_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c144 h hv u9_10
  have u11_27 : T {0, 5, 6} := by
    by_contra hv
    exact c29098 h a315 hv u7_76 u6_101
  have u12_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28981 h a315 u11_27 hv
  have u13_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c564 h hv u12_38
  have u14_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28985 h a315 u1_1 a3 hv
  have u15_71 : T {2, 4, 5} := by
    by_contra hv
    exact c28968 h a315 u14_5 hv
  have u16_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c65 h hv u14_5
  have u17_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28983 h a315 u1_1 a3 hv
  have u18_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28966 h a315 u17_4 hv
  have u19_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c50 h hv u17_4
  have u20_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u21_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23503 h hv u0_2 u20_120
  have u22_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1779 h a314 hv
  have u23_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c28845 h a314 u1_1 a3 hv
  have u24_73 : T {2, 4, 7} := by
    by_contra hv
    exact c28826 h a314 u17_4 hv
  have u25_28 : T {0, 5, 7} := by
    by_contra hv
    exact c28840 h a314 hv u12_38
  have u26_56 : T {1, 5, 7} := by
    by_contra hv
    exact c28830 h a314 u9_10 hv
  have u27_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1941 h u2_121 hv u22_119 u20_120
  have u28_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3203 h hv u15_71 u22_119
  have u29_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21544 h hv u23_6 u27_116
  have u30_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3363 h hv u15_71 u18_72 u24_73
  have u31_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3503 h hv u15_71 u18_72 u24_73
  have u32_128 : Q {0, 1, 3, 4} := by
    by_contra hv
    exact c19 h u2_121 hv u19_129 u16_130 u28_131 u30_132 u31_133
  have u33_16 : T {0, 3, 4} := by
    by_contra hv
    exact c228 h u32_128 hv
  have u34_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26031 h hv u33_16 u26_56
  have u35_92 : ¬ T {3, 5, 7} := by
    intro hv
    exact c31227 h hv u29_262 u26_56 u25_28 u10_156 u13_212 u18_72 u21_276
  have u36_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21124 h hv u9_10 u35_92
  have u37_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13284 h hv u12_38 u35_92
  exact c1780 h a314 u37_203 u36_259 u34_294 u5_324 u4_328 u3_330

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases078
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases078.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31229 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 7} → ¬ Q {3, 5, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ T {2, 5, 6} → Q {3, 7, 8, 9} → False := by
  classical
  intro n111 n311 n305 n275 n314 n76 a315
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u2_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10744 h hv n76 u1_101 n111
  have u3_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18584 h hv n76 u1_101 n111
  exact c1501 h a315 u2_184 u3_240 n275 n305 n311 n314

theorem c31230 (h : TenSystem T Q) :
    ¬ Q {1, 3, 4, 5} → ¬ Q {1, 4, 5, 9} → ¬ Q {0, 1, 4, 5} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 4, 5, 7} → T {1, 4, 5} → False := by
  classical
  intro n226 n244 n134 n211 n241 n242 a50
  have u0_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c737 h a50 n134 n211 n226 n241 n242 hv n244
  exact c749 h u0_243 n134 n211 n226 n241 n242 n244

theorem c31231 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 8, 9} → ¬ Q {1, 3, 5, 9} → T {6, 8, 9} → ¬ T {2, 3, 4} → T {4, 6, 7} → ¬ Q {1, 5, 8, 9} → ¬ Q {1, 2, 4, 5} → ¬ T {0, 2, 4} → T {2, 4, 6} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 1, 4, 5} → T {1, 5, 6} → ¬ T {4, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a184 n234 a119 n65 a105 n256 n211 n10 a72 n142 n134 a55 n101 a120
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_242 : ¬ Q {1, 4, 5, 7} := by
    intro hv
    exact c18743 h hv u1_9 a119
  have u3_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c1805 h u0_121 hv a119
  have u4_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18603 h hv u1_9 a120
  have u5_20 : T {0, 3, 8} := by
    by_contra hv
    exact c300 h a184 hv
  have u6_36 : T {0, 8, 9} := by
    by_contra hv
    exact c532 h a184 hv
  have u7_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c10637 h a184 a55 hv
  have u8_50 : T {1, 4, 5} := by
    by_contra hv
    exact c10718 h a184 hv n101 u3_102
  have u9_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15529 h hv u5_20 a105
  have u10_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c20575 h hv u5_20 a72
  have u11_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16639 h hv u6_36 a119 a120
  have u12_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20350 h hv n10 n65 u7_73
  have u13_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c865 h hv n142 u9_219 n234 u12_253 u10_255 n256
  exact c31230 h u11_226 u13_244 n134 n211 u4_241 u2_242 u8_50

private theorem c31232 (h : TenSystem T Q) :
    ¬ Q {0, 3, 4, 5} → ¬ Q {0, 4, 5, 9} → ¬ Q {0, 1, 4, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 5, 7} → T {0, 4, 5} → False := by
  classical
  intro n170 n188 n134 n155 n185 n186 a22
  have u0_187 : Q {0, 4, 5, 8} := by
    by_contra hv
    exact c317 h a22 n134 n155 n170 n185 n186 hv n188
  exact c329 h u0_187 n134 n155 n170 n185 n186 n188

private theorem c31233 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {2, 3, 4, 8} → ¬ T {0, 1, 7} → ¬ Q {3, 6, 8, 9} → T {2, 4, 6} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 1, 4, 5} → ¬ T {0, 1, 6} → ¬ T {2, 5, 6} → Q {3, 7, 8, 9} → False := by
  classical
  intro n116 n305 n265 n264 n6 n314 a72 n142 n134 n5 n76 a315
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := h0
  have u2_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u3_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u4_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23368 h hv n6 u3_101
  have u5_55 : T {1, 5, 6} := by
    by_contra hv
    exact c29100 h a315 hv n76 u3_101
  have u6_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28971 h a315 hv u5_55
  have u7_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c142 h hv u6_10
  have u8_27 : T {0, 5, 6} := by
    by_contra hv
    exact c29098 h a315 hv n76 u3_101
  have u9_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28981 h a315 u8_27 hv
  have u10_211 : ¬ Q {1, 2, 4, 5} := by
    intro hv
    exact c562 h hv u9_38
  have u11_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u12_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5723 h hv u5_55 u11_120
  have u13_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13563 h hv u8_27 u11_120
  have u14_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10763 h hv u2_37 u11_120
  have u15_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv n116
  have u16_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c1730 h hv n116
  have u17_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1734 h hv n116
  have u18_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u1_121 hv n116
  have u19_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21684 h hv n5 n116
  have u20_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21544 h hv n6 n116
  have u21_111 : T {5, 6, 7} := by
    by_contra hv
    exact c31229 h h0 hv u17_311 n305 u4_275 n314 n76 a315
  have u22_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c968 h hv u12_149 u13_205 u20_262 u19_263 n264 n265
  have u23_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1821 h u1_121 hv u21_111
  have u24_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1895 h u1_121 u18_105 u21_111 hv
  have u25_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c962 h hv u12_149 u13_205 u22_261 u20_262 u19_263 n264 n265
  have u26_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1934 h u1_121 u23_110 n116 hv
  have u27_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9782 h hv u9_38 u24_117
  have u28_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17622 h hv u6_10 u24_117
  have u29_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c10903 h hv u2_37 u26_119
  have u30_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c31231 h h0 hv u28_234 u26_119 u25_65 u18_105 u16_256 u10_211 u6_10 a72 n142 n134 u5_55 u3_101 u11_120
  have u31_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 u30_184 hv u4_275 n305 u17_311 n314
  have u32_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u31_240 hv
  have u33_64 : T {1, 8, 9} := by
    by_contra hv
    exact c952 h u31_240 hv
  have u34_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c18465 h u31_240 hv u18_105
  have u35_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c18477 h u31_240 u8_27 hv
  have u36_28 : ¬ T {0, 5, 7} := by
    intro hv
    exact c18479 h u31_240 hv a72
  have u37_22 : T {0, 4, 5} := by
    by_contra hv
    exact c18500 h u31_240 u34_11 hv u36_28
  have u38_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7689 h hv u32_48 u18_105
  have u39_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12735 h hv u32_48 a72
  have u40_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8799 h hv u33_64 u26_119 u11_120
  have u41_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12510 h hv u9_38 u25_65 u35_73
  have u42_188 : ¬ Q {0, 4, 5, 9} := by
    intro hv
    exact c445 h hv n142 u38_163 u27_178 u41_197 u39_199 u15_200
  exact c31232 h u40_170 u42_188 n134 u7_155 u14_185 u29_186 u37_22

private theorem c31234 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → ¬ T {0, 4, 5} → ¬ T {0, 1, 7} → Q {3, 7, 8, 9} → T {0, 1, 4} → False := by
  classical
  intro n311 n22 n6 a315 a3
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := h0
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u3_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u4_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u5_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u6_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c28965 h a315 a3 hv
  have u7_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28985 h a315 u0_1 a3 hv
  have u8_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28983 h a315 u0_1 a3 hv
  have u9_134 : ¬ Q {0, 1, 4, 5} := by
    intro hv
    exact c52 h hv u8_4
  have u10_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c60 h hv u8_4
  have u11_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28966 h a315 u8_4 hv
  have u12_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c31228 h h0 hv a315 a3
  have u13_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21842 h hv u8_4 u7_5 n6
  have u14_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21982 h hv u8_4 u7_5 n6
  have u15_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27588 h hv u8_4 u7_5 n6
  have u16_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31233 h h0 hv u15_305 u14_265 u13_264 n6 u12_314 u11_72 u10_142 u9_134 u7_5 u6_76 a315
  have u17_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1941 h u1_121 u16_116 hv u5_120
  have u18_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u1_121 hv u17_119
  have u19_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u20_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10627 h hv u19_40 u18_102
  have u21_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u22_55 : T {1, 5, 6} := by
    by_contra hv
    exact c29100 h a315 hv u6_76 u21_101
  have u23_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28971 h a315 hv u22_55
  have u24_23 : T {0, 4, 6} := by
    by_contra hv
    exact c29004 h a315 u23_10 n22 hv
  have u25_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21682 h hv u8_4 u17_119
  have u26_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21404 h hv n6 u17_119
  have u27_27 : T {0, 5, 6} := by
    by_contra hv
    exact c29098 h a315 hv u6_76 u21_101
  have u28_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13563 h hv u27_27 u5_120
  have u29_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5723 h hv u22_55 u5_120
  have u30_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c970 h hv u29_149 u28_205 u26_261 u25_263 u13_264 u14_265
  have u31_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c962 h hv u29_149 u28_205 u26_261 u30_262 u25_263 u13_264 u14_265
  have u32_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23368 h hv n6 u21_101
  have u33_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28981 h a315 u27_27 hv
  have u34_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 u20_184 hv u32_275 u15_305 n311 u12_314
  have u35_24 : T {0, 4, 7} := by
    by_contra hv
    exact c18474 h u34_240 hv u6_76
  have u36_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c18477 h u34_240 u27_27 hv
  have u37_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25643 h hv a3 u24_23 u35_24
  have u38_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20772 h hv u23_10 u31_65 u36_73
  have u39_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12932 h hv u33_38 u31_65 u36_73
  exact c1727 h u16_116 u39_200 u38_256 u37_291 n311 u4_321 u3_328 u2_329

theorem c31235 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 5} → ¬ T {0, 1, 7} → Q {3, 7, 8, 9} → T {0, 1, 4} → False := by
  classical
  intro n22 n6 a315 a3
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := h0
  have u2_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28985 h a315 u0_1 a3 hv
  have u3_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28983 h a315 u0_1 a3 hv
  have u4_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21982 h hv u3_4 u2_5 n6
  have u5_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21842 h hv u3_4 u2_5 n6
  have u6_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u7_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c28965 h a315 a3 hv
  have u8_134 : ¬ Q {0, 1, 4, 5} := by
    intro hv
    exact c52 h hv u3_4
  have u9_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c60 h hv u3_4
  have u10_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28966 h a315 u3_4 hv
  have u11_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c31228 h h0 hv a315 a3
  have u12_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27588 h hv u3_4 u2_5 n6
  have u13_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31233 h h0 hv u12_305 u4_265 u5_264 n6 u11_314 u10_72 u9_142 u8_134 u2_5 u7_76 a315
  have u14_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1941 h u1_121 u13_116 hv u6_120
  have u15_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21682 h hv u3_4 u14_119
  have u16_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u17_55 : T {1, 5, 6} := by
    by_contra hv
    exact c29100 h a315 hv u7_76 u16_101
  have u18_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5723 h hv u17_55 u6_120
  have u19_27 : T {0, 5, 6} := by
    by_contra hv
    exact c29098 h a315 hv u7_76 u16_101
  have u20_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13563 h hv u19_27 u6_120
  have u21_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21404 h hv n6 u14_119
  have u22_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c970 h hv u18_149 u20_205 u21_261 u15_263 u5_264 u4_265
  have u23_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22663 h hv a3 u13_116
  have u24_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28971 h a315 hv u17_55
  have u25_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28981 h a315 u19_27 hv
  have u26_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22103 h hv a3 u6_120
  have u27_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u28_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u16_101
  have u29_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c13982 h hv n22 u14_119
  have u30_23 : T {0, 4, 6} := by
    by_contra hv
    exact c29004 h a315 u24_10 n22 hv
  have u31_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c29071 h a315 hv u27_40 u10_72
  have u32_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6003 h hv u28_50 u6_120
  have u33_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13703 h hv u30_23 u6_120
  have u34_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31234 h h0 hv n22 n6 a315 a3
  have u35_52 : T {1, 4, 7} := by
    by_contra hv
    exact c28412 h u34_311 u31_12 hv
  have u36_31 : T {0, 6, 7} := by
    by_contra hv
    exact c28420 h u34_311 hv u25_38
  have u37_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22863 h hv a3 u28_50 u35_52
  have u38_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23003 h hv a3 u28_50 u35_52
  have u39_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14159 h hv u30_23 u19_27 u36_31
  have u40_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c14299 h hv u30_23 u19_27 u36_31
  have u41_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c996 h hv u32_151 u22_262 u26_266 u23_270 u37_271 u38_272
  exact c544 h u1_121 u20_205 u33_206 u41_207 u29_208 u39_209 u40_210

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases079
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases079.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31236 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 3, 8} → ¬ Q {1, 2, 3, 6} → T {4, 5, 7} → T {0, 2, 5} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 8, 9} → ¬ T {0, 2, 6} → ¬ T {0, 1, 6} → ¬ T {1, 2, 5} → T {0, 5, 6} → T {0, 1, 4} → T {0, 4, 6} → T {2, 4, 5} → T {1, 4, 5} → T {1, 2, 6} → ¬ T {4, 5, 6} → ¬ T {1, 2, 4} → ¬ T {0, 4, 5} → False := by
  classical
  intro a209 n207 a102 a11 n307 n311 n12 n5 n39 a27 a3 a23 a71 a50 a40 n101 n38 n22
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10155 h hv a50 a71 a102
  have u2_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10627 h hv a40 a102
  have u3_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c63 h hv n5
  have u4_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c579 h hv n39
  have u5_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c564 h hv n38
  have u6_118 : T {6, 7, 9} := by
    by_contra hv
    exact c14122 h a209 n22 hv
  have u7_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c14125 h a209 a23 hv
  have u8_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c14131 h a209 a27 hv
  have u9_33 : ¬ T {0, 6, 9} := by
    intro hv
    exact c14139 h a209 hv a102
  have u10_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c14159 h a209 a23 a27 hv
  have u11_104 : T {4, 5, 9} := by
    by_contra hv
    exact c14184 h a209 n22 n101 hv
  have u12_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26583 h hv u0_1 u6_118
  have u13_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22383 h hv a3 u6_118
  have u14_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3343 h hv a71 u6_118
  have u15_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6283 h hv a50 u6_118
  have u16_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16923 h hv a11 u6_118
  have u17_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21824 h hv n5 u7_115
  have u18_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17484 h hv n12 u8_109
  have u19_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27300 h hv u9_33 n39
  have u20_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28140 h hv u9_33 n38
  have u21_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27580 h hv u10_31 n39
  have u22_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10347 h hv a40 u11_104
  have u23_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c1384 h hv u18_233 u13_268 u12_298 n307 u20_309 n311
  have u24_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c293 h hv u14_132 u15_153 u23_177 u1_180 u22_182 u2_184
  have u25_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c287 h hv u14_132 u15_153 u24_173 u23_177 u1_180 u22_182 u2_184
  have u26_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1332 h hv u24_173 u16_229 u17_264 u12_298 u19_303 u21_305
  have u27_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv u23_177 u18_233 u13_268 u12_298 n307 u20_309 n311
  have u28_89 : ¬ T {3, 4, 8} := by
    intro hv
    exact c1322 h hv u24_173 u16_229 u17_264 u12_298 u26_301 u19_303 u21_305
  have u29_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15738 h hv u25_20 u28_89 u27_93
  have u30_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c16026 h hv u25_20 u28_89 u27_93
  have u31_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c599 h hv u3_124 n207 u5_212 u4_216 u29_220 u30_222
  exact c587 h a40 u3_124 n207 u5_212 u4_216 u29_220 u31_221 u30_222

private theorem c31237 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 3, 9} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 4, 7} → T {4, 5, 7} → ¬ Q {3, 5, 6, 8} → ¬ T {0, 2, 6} → ¬ T {0, 1, 6} → ¬ Q {2, 5, 6, 8} → T {2, 4, 6} → T {0, 5, 6} → T {0, 1, 7} → T {0, 4, 6} → T {1, 4, 5} → ¬ T {4, 5, 6} → T {7, 8, 9} → T {3, 7, 9} → ¬ T {1, 2, 4} → ¬ T {0, 4, 5} → ¬ Q {0, 2, 3, 4} → ¬ Q {0, 1, 4, 5} → False := by
  classical
  intro a210 n262 n263 a102 n307 n12 n5 n287 a72 a27 a6 a23 a50 n101 a120 a99 n38 n22 n149 n134
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u3_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u4_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u5_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4611 h hv a72 a99
  have u6_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15391 h hv a23 a99
  have u7_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18603 h hv u0_9 a120
  have u8_211 : ¬ Q {1, 2, 4, 5} := by
    intro hv
    exact c562 h hv n38
  have u9_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv n38
  have u10_49 : T {1, 3, 9} := by
    by_contra hv
    exact c725 h a210 hv
  have u11_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h a210 hv
  have u12_117 : T {6, 7, 8} := by
    by_contra hv
    exact c14262 h a210 n22 hv
  have u13_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c14265 h a210 a23 hv
  have u14_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c14271 h a210 a27 hv
  have u15_32 : ¬ T {0, 6, 8} := by
    intro hv
    exact c14279 h a210 hv a102
  have u16_34 : T {0, 7, 8} := by
    by_contra hv
    exact c14280 h a210 hv n101
  have u17_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c14299 h a210 a23 a27 hv
  have u18_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12413 h hv u10_49 u11_70 a99
  have u19_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20437 h hv a23 u11_70
  have u20_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c19023 h hv u0_9 u12_117
  have u21_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u1_121 hv u13_114
  have u22_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21964 h hv n5 u13_114
  have u23_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1816 h u1_121 u14_108 hv
  have u24_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16530 h hv n12 u17_31 u15_32
  have u25_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21523 h hv u16_34 u12_117 a120
  have u26_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c1671 h hv u18_196 n287 n307 u4_317 u3_326 u2_328
  have u27_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c31230 h u24_226 u20_244 n134 u8_211 u7_241 hv a50
  have u28_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17577 h hv a23 a72 u21_107
  have u29_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21827 h hv a6 u23_113
  have u30_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c962 h hv n149 u9_205 u25_261 n262 n263 u29_264 u22_265
  have u31_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c747 h u27_242 n134 u8_211 u24_226 u7_241 hv u20_244
  have u32_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20720 h hv u17_31 u30_65
  exact c850 h u31_243 u5_141 u6_218 u28_233 u26_252 u19_254 u32_256

private theorem c31238 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 6, 7} → ¬ T {0, 1, 5} → ¬ Q {0, 2, 3, 6} → ¬ T {1, 4, 6} → T {0, 1, 4} → T {1, 4, 5} → ¬ T {0, 4, 5} → ¬ Q {0, 2, 3, 4} → False := by
  classical
  intro a270 n4 n151 n51 a3 a50 n22 n149
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c22663 h a270 a3 hv
  have u2_110 : T {4, 8, 9} := by
    by_contra hv
    exact c22664 h a270 n4 hv
  have u3_64 : T {1, 8, 9} := by
    by_contra hv
    exact c22670 h a270 n22 hv
  have u4_53 : ¬ T {1, 4, 8} := by
    intro hv
    exact c22723 h a270 a3 a50 hv
  have u5_54 : ¬ T {1, 4, 9} := by
    intro hv
    exact c22725 h a270 a3 a50 hv
  have u6_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u0_121 hv u1_116
  have u7_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6144 h hv n51 u1_116
  have u8_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u0_121 u2_110 hv
  have u9_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5881 h hv u3_64 u6_105
  have u10_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6428 h hv u4_53 u8_111
  have u11_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6288 h hv u5_54 u8_111
  exact c124 h u0_121 n149 u9_150 n151 u7_152 u11_153 u10_154

private theorem c31239 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 4, 7} → ¬ T {0, 1, 5} → T {0, 1, 7} → ¬ T {0, 4, 5} → False := by
  classical
  intro a271 a24 n4 a6 n22
  have u0_28 : T {0, 5, 7} := by
    by_contra hv
    exact c22838 h a271 n4 n22 hv
  exact c22847 h a271 a6 a24 u0_28

private theorem c31240 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 3, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 6, 7} → T {2, 4, 6} → ¬ Q {2, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ T {0, 1, 5} → ¬ Q {0, 2, 3, 6} → ¬ Q {2, 3, 5, 6} → T {0, 1, 7} → T {1, 2, 6} → ¬ T {0, 4, 5} → False := by
  classical
  intro a207 n262 n270 a72 n291 n311 n4 n151 n266 a6 a40 n22
  have u0_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u3_67 : T {2, 3, 6} := by
    by_contra hv
    exact c995 h a207 hv
  have u4_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12939 h hv a40 u3_67 a72
  have u5_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c1731 h hv u4_200 n291 n311 u2_321 u1_328 u0_329
  have u6_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1727 h hv u4_200 u5_256 n291 n311 u2_321 u1_328 u0_329
  have u7_24 : T {0, 4, 7} := by
    by_contra hv
    exact c13844 h a207 hv u6_116
  have u8_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c31239 h hv u7_24 n4 a6 n22
  have u9_272 : Q {2, 3, 6, 9} := by
    by_contra hv
    exact c996 h a207 n151 n262 n266 n270 u8_271 hv
  have u10_28 : T {0, 5, 7} := by
    by_contra hv
    exact c22978 h u9_272 n4 n22 hv
  exact c22987 h u9_272 a6 u7_24 u10_28

private theorem c31242 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 7} → ¬ Q {2, 3, 4, 6} → T {0, 1, 4} → Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ Q {0, 1, 4, 5} → False := by
  classical
  intro a102 n262 a3 a315 n22 n134
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u4_6 : T {0, 1, 7} := by
    by_contra hv
    exact c31235 h h0 n22 hv a315 a3
  have u5_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u6_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22103 h hv a3 u5_120
  have u7_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u1_1 hv
  have u8_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u7_101
  have u9_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6003 h hv u8_50 u5_120
  have u10_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28983 h a315 u1_1 a3 hv
  have u11_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28425 h hv u1_1 a3 u4_6
  have u12_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25625 h hv u0_2 a3 u4_6
  have u13_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28975 h a315 hv u8_50
  have u14_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c28965 h a315 a3 hv
  have u15_72 : T {2, 4, 6} := by
    by_contra hv
    exact c29074 h a315 u13_12 hv u14_76
  have u16_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c29035 h a315 a3 u8_50 hv
  have u17_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u1_1 hv u3_40
  have u18_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28978 h a315 hv u17_39
  have u19_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c29001 h a315 a3 hv u18_23
  have u20_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c140 h hv u19_10
  have u21_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c31238 h h0 hv u10_4 u9_151 u16_51 a3 u8_50 n22 u20_149
  have u22_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c31240 h h0 hv n262 u21_270 u15_72 u12_291 u11_311 u10_4 u9_151 u6_266 u4_6 u3_40 n22
  have u23_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27863 h hv u1_1 a3 u4_6
  have u24_11 : T {0, 2, 5} := by
    by_contra hv
    exact c29064 h a315 hv u17_39 u14_76
  have u25_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1485 h a315 hv
  have u26_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25045 h hv a3 u25_99
  have u27_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u17_39
  have u28_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u1_1 hv u3_40
  have u29_27 : T {0, 5, 6} := by
    by_contra hv
    exact c28980 h a315 hv u28_38
  have u30_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv u28_38
  have u31_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u7_101
  have u32_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u31_71
  have u33_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1805 h u2_121 a102 hv
  have u34_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c31236 h h0 hv u22_207 a102 u24_11 u23_307 u11_311 u13_12 u32_5 u17_39 u29_27 a3 u18_23 u31_71 u8_50 u3_40 u7_101 u28_38 n22
  have u35_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21682 h hv u10_4 u33_119
  have u36_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c13982 h hv n22 u33_119
  have u37_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c544 h u2_121 u30_205 u27_206 u22_207 u36_208 u34_209 hv
  exact c31237 h h0 u37_210 n262 u35_263 a102 u23_307 u13_12 u32_5 u26_287 u15_72 u29_27 u4_6 u18_23 u8_50 u7_101 u5_120 u25_99 u28_38 n22 u20_149 n134

theorem c31243 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 3, 4, 6} → T {0, 1, 4} → Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ Q {0, 1, 4, 5} → False := by
  classical
  intro n262 a3 a315 n22 n134
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u3_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv u2_40
  have u4_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28978 h a315 hv u3_39
  have u5_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c29001 h a315 a3 hv u4_23
  have u6_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c140 h hv u5_10
  have u7_6 : T {0, 1, 7} := by
    by_contra hv
    exact c31235 h h0 n22 hv a315 a3
  have u8_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28425 h hv u0_1 a3 u7_6
  have u9_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28983 h a315 u0_1 a3 hv
  have u10_142 : ¬ Q {0, 1, 5, 9} := by
    intro hv
    exact c60 h hv u9_4
  have u11_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u12_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u11_101
  have u13_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28975 h a315 hv u12_50
  have u14_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c28965 h a315 a3 hv
  have u15_72 : T {2, 4, 6} := by
    by_contra hv
    exact c29074 h a315 u13_12 hv u14_76
  have u16_55 : T {1, 5, 6} := by
    by_contra hv
    exact c29100 h a315 hv u14_76 u11_101
  have u17_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c31228 h h0 hv a315 a3
  have u18_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u0_1 hv u2_40
  have u19_211 : ¬ Q {1, 2, 4, 5} := by
    intro hv
    exact c562 h hv u18_38
  have u20_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv u18_38
  have u21_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u11_101
  have u22_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u21_71
  have u23_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u24_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31242 h h0 hv n262 a3 a315 n22 n134
  have u25_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u1_121 u24_102 hv
  have u26_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1822 h u1_121 u11_101 u24_102 hv
  have u27_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1824 h u1_121 u11_101 u24_102 hv
  have u28_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23366 h hv u22_5 u24_102
  have u29_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18558 h hv n22 u11_101 u24_102
  have u30_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1939 h u1_121 hv u25_119 u23_120
  have u31_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1941 h u1_121 hv u25_119 u23_120
  have u32_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21405 h hv u7_6 u25_119
  have u33_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u1_121 u26_103 hv
  have u34_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1809 h u1_121 u27_104 hv
  have u35_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1644 h hv u30_110
  have u36_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c1730 h hv u31_116
  have u37_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u1_121 hv u31_116
  have u38_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21684 h hv u22_5 u31_116
  have u39_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21822 h hv u9_4 u33_118
  have u40_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c21962 h hv u9_4 u34_117
  have u41_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17622 h hv u5_10 u34_117
  have u42_184 : Q {0, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 hv u29_240 u28_275 u35_305 u8_311 u17_314
  have u43_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c962 h hv u6_149 u20_205 u32_261 n262 u38_263 u39_264 u40_265
  exact c31231 h h0 u42_184 u41_234 u25_119 u43_65 u37_105 u36_256 u19_211 u5_10 u15_72 u10_142 n134 u16_55 u11_101 u23_120

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases080
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases080.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31244 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 1, 4} → Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 1, 4, 5} → False := by
  classical
  intro a3 a315 n22 n186 n134
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u4_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u5_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u6_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u7_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u8_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u9_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u10_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u11_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u12_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u13_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv u12_40
  have u14_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28978 h a315 hv u13_39
  have u15_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c581 h hv u13_39
  have u16_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u0_1 hv u12_40
  have u17_27 : T {0, 5, 6} := by
    by_contra hv
    exact c28980 h a315 hv u16_38
  have u18_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u19_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u18_101
  have u20_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u19_71
  have u21_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1500 h a315 hv
  have u22_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4891 h hv u19_71 u21_100
  have u23_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u18_101
  have u24_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28975 h a315 hv u23_50
  have u25_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c28965 h a315 a3 hv
  have u26_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28983 h a315 u0_1 a3 hv
  have u27_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c31228 h h0 hv a315 a3
  have u28_6 : T {0, 1, 7} := by
    by_contra hv
    exact c31235 h h0 n22 hv a315 a3
  have u29_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c29035 h a315 a3 u23_50 hv
  have u30_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c29001 h a315 a3 hv u14_23
  have u31_11 : T {0, 2, 5} := by
    by_contra hv
    exact c29064 h a315 hv u13_39 u25_76
  have u32_72 : T {2, 4, 6} := by
    by_contra hv
    exact c29074 h a315 u24_12 hv u25_76
  have u33_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c56 h hv u26_4
  have u34_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26045 h hv u1_2 a3 u28_6
  have u35_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv u29_51
  have u36_262 : Q {2, 3, 4, 6} := by
    by_contra hv
    exact c31243 h h0 hv a3 a315 n22 n134
  have u37_65 : T {2, 3, 4} := by
    by_contra hv
    exact c969 h u36_262 hv
  have u38_67 : T {2, 3, 6} := by
    by_contra hv
    exact c997 h u36_262 hv
  have u39_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1297 h u36_262 hv
  have u40_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c21545 h u36_262 u28_6 hv
  have u41_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5611 h hv u37_65 u19_71 u32_72
  have u42_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c13497 h hv u37_65 u19_71 u32_72
  have u43_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c21337 h hv u37_65 u19_71 u32_72
  have u44_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20483 h hv u2_9 u37_65 u38_67
  have u45_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c20623 h hv u2_9 u37_65 u38_67
  have u46_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20763 h hv u2_9 u37_65 u38_67
  have u47_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u8_121 hv u40_116
  have u48_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17762 h hv u30_10 u40_116
  have u49_295 : Q {2, 7, 8, 9} := by
    by_contra hv
    exact c1795 h a315 u42_204 u43_260 hv u4_325 u3_329 u5_330
  have u50_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18565 h hv u14_23 u32_72 u47_105
  have u51_225 : ¬ Q {1, 2, 8, 9} := by
    intro hv
    exact c16465 h hv u14_23 u39_87 u47_105
  have u52_85 : T {2, 8, 9} := by
    by_contra hv
    exact c1275 h u49_295 hv
  have u53_86 : T {3, 4, 5} := by
    by_contra hv
    exact c26168 h u49_295 u20_5 hv
  have u54_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c26259 h u49_295 hv u53_86 u39_87
  have u55_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c26175 h u49_295 hv u23_50
  have u56_17 : T {0, 3, 5} := by
    by_contra hv
    exact c26172 h u49_295 hv u29_51
  have u57_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17351 h hv u14_23 u52_85
  have u58_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13399 h hv u23_50 u19_71 u53_86
  have u59_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15662 h hv u54_16 u40_116
  have u60_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20878 h hv u30_10 u54_16 n22
  have u61_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c21018 h hv u30_10 u54_16 n22
  have u62_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21158 h hv u30_10 u54_16 n22
  have u63_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19899 h hv u31_11 u56_17 u17_27
  have u64_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c882 h hv u22_143 u59_220 u48_235 u35_245 u60_257 u61_258
  have u65_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1772 h hv u58_203 u62_259 u34_294 u27_314 u7_324 u6_328 u5_330
  have u66_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c947 h hv u41_148 u51_225 u50_240 u63_250 u46_256 u62_259 u43_260
  have u67_242 : ¬ Q {1, 4, 5, 7} := by
    intro hv
    exact c835 h hv u33_140 u15_217 u57_232 u64_251 u44_254 u45_255
  have u68_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u8_121 hv u65_119
  have u69_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c26450 h hv u24_12 u66_64
  have u70_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c23650 h hv u55_18 u66_64
  exact c1517 h u68_102 n186 u67_242 u70_277 u69_297 u11_316 u10_319 u9_320

private theorem c31245 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ Q {2, 3, 5, 7} → ¬ Q {0, 3, 8, 9} → ¬ T {6, 8, 9} →
      ¬ Q {2, 4, 8, 9} → T {0, 1, 7} → T {1, 4, 6} → T {2, 5, 6} → ¬ T {0, 2, 6} →
      T {2, 4, 5} → T {1, 2, 6} → Q {3, 7, 8, 9} → False := by
  classical
  intro n116 n267 n184 n119 n285 a6 a51 a76 n12 a71 a40 a315
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u3_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u4_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u5_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28829 h hv a6 a71
  have u6_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27569 h hv a6 a76
  have u7_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u8_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv a51 u7_120
  have u9_72 : ¬ T {2, 4, 6} := by
    intro hv
    exact c29077 h a315 a40 hv a76
  have u10_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv a40
  have u11_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28978 h a315 hv u10_39
  have u12_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u10_39
  have u13_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1734 h hv n116
  have u14_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u1_121 hv n116
  have u15_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1934 h u1_121 hv n116 n119
  have u16_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22475 h hv u11_23 a51 u14_105
  have u17_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22615 h hv u11_23 a51 u14_105
  have u18_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23465 h hv u11_23 a51 u14_105
  have u19_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22105 h hv a6 u15_110
  have u20_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 n184 hv u18_275 u6_305 u13_311 u5_314
  have u21_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c983 h hv u8_150 u12_206 u19_266 n267 u16_268 u17_269
  have u22_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c18481 h u20_240 hv a71
  have u23_80 : T {2, 6, 7} := by
    by_contra hv
    exact c18540 h u20_240 n12 u9_72 hv
  have u24_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c977 h hv u8_150 u12_206 u21_261 u19_266 n267 u16_268 u17_269
  have u25_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19880 h hv u22_31 u24_66
  have u26_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12103 h hv a40 a76 u23_80
  exact c1637 h u15_110 u26_194 u25_250 n285 u6_305 u4_321 u3_324 u2_325

private theorem c31246 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → ¬ Q {1, 3, 8, 9} → T {5, 8, 9} → ¬ Q {0, 3, 8, 9} →
      ¬ Q {3, 6, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ T {1, 5, 6} → T {1, 4, 6} →
      T {0, 2, 4} → Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → False := by
  classical
  intro n311 n240 a116 n184 n314 n305 n55 a51 a10 a315 n22
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u3_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u4_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u5_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv u4_40
  have u6_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28978 h a315 hv u5_39
  have u7_275 : Q {2, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 n184 n240 hv n305 n311 n314
  have u8_59 : T {1, 6, 7} := by
    by_contra hv
    exact c23370 h u7_275 n22 hv
  have u9_24 : T {0, 4, 7} := by
    by_contra hv
    exact c23374 h u7_275 hv n55
  have u10_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12911 h hv u4_40 a51 u8_59
  have u11_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20743 h hv a10 u6_23 u9_24
  have u12_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c1733 h hv u10_200 u11_256 n311 u3_321 u2_328 u1_329
  exact c1727 h a116 u10_200 u11_256 u12_291 n311 u3_321 u2_328 u1_329

theorem c31247 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 7} → T {0, 1, 7} → ¬ T {0, 1, 4} → Q {3, 7, 8, 9} →
      ¬ T {0, 4, 5} → ¬ Q {0, 3, 4, 5} → False := by
  classical
  intro a102 a6 n3 a315 n22 n170
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u1_1 hv
  have u4_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u3_101
  have u5_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u4_71
  have u6_4 : T {0, 1, 5} := by
    by_contra hv
    exact c28988 h a315 n3 hv u5_5
  have u7_285 : ¬ Q {2, 4, 8, 9} := by
    intro hv
    exact c24785 h hv u0_2 u6_4 a6
  have u8_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28829 h hv a6 u4_71
  have u9_76 : T {2, 5, 6} := by
    by_contra hv
    exact c28964 h a315 n3 hv
  have u10_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27569 h hv a6 u9_76
  have u11_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u12_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u13_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u1_1 hv u12_40
  have u14_51 : T {1, 4, 6} := by
    by_contra hv
    exact c29032 h a315 n3 u13_38 hv
  have u15_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv u14_51 u11_120
  have u16_72 : ¬ T {2, 4, 6} := by
    intro hv
    exact c29077 h a315 u12_40 hv u9_76
  have u17_27 : T {0, 5, 6} := by
    by_contra hv
    exact c28980 h a315 hv u13_38
  have u18_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c29095 h a315 u17_27 hv u9_76
  have u19_10 : T {0, 2, 4} := by
    by_contra hv
    exact c28998 h a315 n3 hv n22
  have u20_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c35 h hv n3
  have u21_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u1_1 hv u12_40
  have u22_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28978 h a315 hv u21_39
  have u23_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3063 h hv u4_71 u11_120
  have u24_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u3_101
  have u25_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28975 h a315 hv u24_50
  have u26_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6003 h hv u24_50 u11_120
  have u27_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1805 h u2_121 a102 hv
  have u28_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10627 h hv u12_40 a102
  have u29_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10155 h hv u24_50 u4_71 a102
  have u30_181 : ¬ Q {0, 3, 6, 9} := by
    intro hv
    exact c10295 h hv u24_50 u4_71 a102
  have u31_267 : ¬ Q {2, 3, 5, 7} := by
    intro hv
    exact c22242 h hv n3 u27_119
  have u32_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8942 h hv u21_39 u27_119
  have u33_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31245 h h0 hv u31_267 u28_184 u27_119 u7_285 a6 u14_51 u9_76 u25_12 u4_71 u12_40 a315
  have u34_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u2_121 hv u33_116
  have u35_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1937 h u2_121 hv u33_116 u11_120
  have u36_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6145 h hv u14_51 u33_116
  have u37_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18568 h hv u16_72 u3_101 u34_105
  have u38_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9924 h hv u21_39 u35_110
  have u39_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31246 h h0 hv u37_240 u33_116 u28_184 u8_314 u10_305 u18_55 u14_51 u19_10 a315 n22
  have u40_80 : T {2, 6, 7} := by
    by_contra hv
    exact c28404 h u39_311 n3 hv
  have u41_52 : T {1, 4, 7} := by
    by_contra hv
    exact c28412 h u39_311 u25_12 hv
  have u42_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c28417 h u39_311 u22_23 hv
  have u43_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9151 h hv u12_40 u9_76 u40_80
  have u44_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9291 h hv u12_40 u9_76 u40_80
  have u45_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6303 h hv u24_50 u14_51 u41_52
  have u46_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6443 h hv u24_50 u14_51 u41_52
  have u47_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9364 h hv u42_41 u35_110
  have u48_149 : Q {0, 2, 3, 4} := by
    by_contra hv
    exact c124 h u2_121 hv u15_150 u26_151 u36_152 u45_153 u46_154
  have u49_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c263 h hv u23_130 u26_151 u47_175 u38_179 u29_180 u30_181
  exact c231 h u48_149 u20_128 n170 u49_171 u32_172 u43_173 u44_174

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases081
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases081.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31248 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 1, 7} → ¬ T {0, 1, 4} → Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ Q {0, 3, 4, 5} → False := by
  classical
  intro a6 n3 a315 n22 n170
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := h0
  have u3_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u4_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u5_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u6_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u7_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u8_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u0_1 hv u7_40
  have u9_51 : T {1, 4, 6} := by
    by_contra hv
    exact c29032 h a315 n3 u8_38 hv
  have u10_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv u9_51 u6_120
  have u11_27 : T {0, 5, 6} := by
    by_contra hv
    exact c28980 h a315 hv u8_38
  have u12_76 : T {2, 5, 6} := by
    by_contra hv
    exact c28964 h a315 n3 hv
  have u13_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c29095 h a315 u11_27 hv u12_76
  have u14_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u15_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u14_101
  have u16_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u15_71
  have u17_4 : T {0, 1, 5} := by
    by_contra hv
    exact c28988 h a315 n3 hv u16_5
  have u18_10 : T {0, 2, 4} := by
    by_contra hv
    exact c28998 h a315 n3 hv n22
  have u19_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv u7_40
  have u20_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u19_39
  have u21_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27569 h hv a6 u12_76
  have u22_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28829 h hv a6 u15_71
  have u23_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26047 h hv u1_2 u17_4 a6
  have u24_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31247 h h0 hv a6 n3 a315 n22 n170
  have u25_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u2_121 u24_102 hv
  have u26_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1822 h u2_121 u14_101 u24_102 hv
  have u27_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1824 h u2_121 u14_101 u24_102 hv
  have u28_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23366 h hv u16_5 u24_102
  have u29_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18558 h hv n22 u14_101 u24_102
  have u30_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1939 h u2_121 hv u25_119 u6_120
  have u31_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1941 h u2_121 hv u25_119 u6_120
  have u32_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21405 h hv a6 u25_119
  have u33_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u2_121 u26_103 hv
  have u34_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1809 h u2_121 u27_104 hv
  have u35_267 : ¬ Q {2, 3, 5, 7} := by
    intro hv
    exact c22244 h hv u16_5 u30_110
  have u36_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1734 h hv u31_116
  have u37_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22382 h hv n3 u33_118
  have u38_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22522 h hv n3 u34_117
  have u39_184 : Q {0, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 hv u29_240 u28_275 u21_305 u36_311 u22_314
  have u40_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c985 h hv u10_150 u20_206 u32_261 u35_267 u37_268 u38_269
  have u41_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c10635 h u39_184 hv u12_76
  have u42_73 : T {2, 4, 7} := by
    by_contra hv
    exact c10636 h u39_184 u13_55 hv
  have u43_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c977 h hv u10_150 u20_206 u32_261 u40_266 u35_267 u37_268 u38_269
  have u44_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13298 h hv u41_52 u43_66
  have u45_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21195 h hv u18_10 u15_71 u42_73
  exact c1772 h u25_119 u44_203 u45_259 u23_294 u22_314 u5_324 u4_328 u3_330

private theorem c31249 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 6, 8, 9} → ¬ T {2, 3, 5} → ¬ Q {1, 3, 8, 9} → T {6, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ T {2, 4, 6} → ¬ T {1, 5, 6} → T {0, 1, 5} → T {0, 2, 4} → T {2, 5, 6} → T {2, 4, 5} → T {1, 4, 5} → Q {3, 7, 8, 9} → False := by
  classical
  intro n314 n66 n240 a119 n311 n275 n72 n55 a4 a10 a76 a71 a50 a315
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u3_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u4_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u5_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1939 h u0_121 hv a119 u4_120
  have u6_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1644 h hv u5_110
  have u7_184 : Q {0, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 hv n240 n275 u6_305 n311 n314
  have u8_52 : ¬ T {1, 4, 7} := by
    intro hv
    exact c10635 h u7_184 hv a76
  have u9_73 : T {2, 4, 7} := by
    by_contra hv
    exact c10636 h u7_184 n55 hv
  have u10_56 : T {1, 5, 7} := by
    by_contra hv
    exact c10638 h u7_184 hv n72
  have u11_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13298 h hv u8_52 n66
  have u12_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c21195 h hv a10 a71 u9_73
  have u13_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26103 h hv a4 a50 u10_56
  exact c1772 h a119 u11_203 u12_259 u13_294 n314 u3_324 u2_328 u1_330

private theorem c31250 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → False := by
  classical
  intro n102 a315 n22
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := h0
  have u2_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u3_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u2_101
  have u4_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u3_71
  have u5_134 : ¬ Q {0, 1, 4, 5} := by
    intro hv
    exact c318 h hv n22
  have u6_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c326 h hv n22
  have u7_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c31244 h h0 hv a315 n22 u6_186 u5_134
  have u8_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c322 h hv n22
  have u9_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c31248 h h0 hv u7_3 a315 n22 u8_170
  have u10_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28428 h hv u7_3 u4_5 u9_6
  have u11_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22542 h hv u7_3 u4_5 u9_6
  have u12_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22402 h hv u7_3 u4_5 u9_6
  have u13_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23368 h hv u9_6 u2_101
  have u14_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c80 h hv u9_6
  have u15_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u16_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u17_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u0_1 hv u16_40
  have u18_51 : T {1, 4, 6} := by
    by_contra hv
    exact c29032 h a315 u7_3 u17_38 hv
  have u19_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv u18_51 u15_120
  have u20_10 : T {0, 2, 4} := by
    by_contra hv
    exact c28998 h a315 u7_3 hv n22
  have u21_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17203 h hv u20_10 u15_120
  have u22_76 : T {2, 5, 6} := by
    by_contra hv
    exact c28964 h a315 u7_3 hv
  have u23_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c29067 h a315 hv u3_71 u22_76
  have u24_72 : ¬ T {2, 4, 6} := by
    intro hv
    exact c29077 h a315 u16_40 hv u22_76
  have u25_27 : T {0, 5, 6} := by
    by_contra hv
    exact c28980 h a315 hv u17_38
  have u26_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c29095 h a315 u25_27 hv u22_76
  have u27_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv u16_40
  have u28_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u27_39
  have u29_4 : T {0, 1, 5} := by
    by_contra hv
    exact c28988 h a315 u7_3 hv u4_5
  have u30_23 : T {0, 4, 6} := by
    by_contra hv
    exact c29002 h a315 u7_3 n22 hv
  have u31_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c35 h hv u7_3
  have u32_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3063 h hv u3_71 u15_120
  have u33_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26303 h hv u0_1 u15_120
  have u34_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u2_101
  have u35_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c1524 h hv n102
  have u36_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u1_121 n102 hv
  have u37_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18558 h hv n22 u2_101 n102
  have u38_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1939 h u1_121 hv u36_119 u15_120
  have u39_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17343 h hv u20_10 u36_119
  have u40_267 : ¬ Q {2, 3, 5, 7} := by
    intro hv
    exact c22244 h hv u4_5 u38_110
  have u41_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22104 h hv u9_6 u38_110
  have u42_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c983 h hv u19_150 u28_206 u41_266 u40_267 u12_268 u11_269
  have u43_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c977 h hv u19_150 u28_206 u42_261 u41_266 u40_267 u12_268 u11_269
  have u44_314 : Q {3, 6, 8, 9} := by
    by_contra hv
    exact c31249 h h0 hv u43_66 u37_240 u36_119 u10_311 u13_275 u24_72 u26_55 u29_4 u20_10 u22_76 u3_71 u34_50 a315
  have u45_41 : T {1, 2, 7} := by
    by_contra hv
    exact c28836 h u44_314 n22 hv
  have u46_24 : T {0, 4, 7} := by
    by_contra hv
    exact c28838 h u44_314 hv u27_39
  have u47_77 : T {2, 5, 7} := by
    by_contra hv
    exact c28924 h u44_314 u23_11 u27_39 hv
  have u48_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26783 h hv u0_1 u16_40 u45_41
  have u49_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26643 h hv u0_1 u16_40 u45_41
  have u50_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17511 h hv u20_10 u30_23 u46_24
  have u51_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17651 h hv u20_10 u30_23 u46_24
  have u52_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3511 h hv u3_71 u22_76 u47_77
  have u53_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3371 h hv u3_71 u22_76 u47_77
  have u54_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c1281 h hv u8_170 u42_261 u33_296 u35_297 u49_298 u48_299
  have u55_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c664 h hv u28_206 u54_226 u21_231 u39_232 u50_233 u51_234
  exact c19 h u1_121 u31_128 u55_129 u32_130 u14_131 u53_132 u52_133

private theorem c31251 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 8, 9} → ¬ Q {2, 3, 5, 6} → ¬ Q {1, 2, 3, 7} → ¬ Q {2, 3, 4, 6} → T {0, 5, 6} → ¬ Q {1, 2, 3, 4} → T {0, 1, 5} → T {0, 4, 6} → ¬ T {0, 2, 6} → ¬ Q {0, 2, 3, 6} → ¬ T {1, 2, 5} → T {1, 4, 5} → False := by
  classical
  intro a305 n266 n208 n262 a27 n205 a4 a23 n12 n151 n39 a50
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv n39
  have u2_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1644 h a305 hv
  have u3_56 : T {1, 5, 7} := by
    by_contra hv
    exact c27572 h a305 n12 hv
  have u4_31 : T {0, 6, 7} := by
    by_contra hv
    exact c27580 h a305 hv n39
  have u5_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22665 h hv a4 u2_110
  have u6_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22871 h hv a4 a50 u3_56
  have u7_272 : ¬ Q {2, 3, 6, 9} := by
    intro hv
    exact c23011 h hv a4 a50 u3_56
  have u8_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14159 h hv a23 a27 u4_31
  have u9_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c14299 h hv a23 a27 u4_31
  have u10_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c996 h hv n151 n262 n266 u5_270 u6_271 u7_272
  exact c544 h u0_121 n205 u1_206 u10_207 n208 u8_209 u9_210

theorem c31252 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → False := by
  classical
  intro a315 n22
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := h0
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u3_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u4_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u5_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c326 h hv n22
  have u6_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c322 h hv n22
  have u7_134 : ¬ Q {0, 1, 4, 5} := by
    intro hv
    exact c318 h hv n22
  have u8_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1794 h a315 hv
  have u9_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c28963 h a315 u0_1 hv
  have u10_40 : T {1, 2, 6} := by
    by_contra hv
    exact c28976 h a315 n22 hv
  have u11_50 : T {1, 4, 5} := by
    by_contra hv
    exact c29080 h a315 n22 hv u9_101
  have u12_71 : T {2, 4, 5} := by
    by_contra hv
    exact c29082 h a315 n22 hv u9_101
  have u13_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c31244 h h0 hv a315 n22 u5_186 u7_134
  have u14_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c29025 h a315 u0_1 hv u10_40
  have u15_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c29027 h a315 u0_1 hv u10_40
  have u16_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6003 h hv u11_50 u8_120
  have u17_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c28975 h a315 hv u11_50
  have u18_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c28969 h a315 hv u12_71
  have u19_76 : T {2, 5, 6} := by
    by_contra hv
    exact c28964 h a315 u13_3 hv
  have u20_10 : T {0, 2, 4} := by
    by_contra hv
    exact c28998 h a315 u13_3 hv n22
  have u21_23 : T {0, 4, 6} := by
    by_contra hv
    exact c29002 h a315 u13_3 n22 hv
  have u22_51 : T {1, 4, 6} := by
    by_contra hv
    exact c29032 h a315 u13_3 u14_38 hv
  have u23_4 : T {0, 1, 5} := by
    by_contra hv
    exact c28988 h a315 u13_3 hv u18_5
  have u24_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c31248 h h0 hv u13_3 a315 n22 u6_170
  have u25_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv u14_38
  have u26_27 : T {0, 5, 6} := by
    by_contra hv
    exact c28980 h a315 hv u14_38
  have u27_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u15_39
  have u28_72 : ¬ T {2, 4, 6} := by
    intro hv
    exact c29077 h a315 u10_40 hv u19_76
  have u29_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv u22_51 u8_120
  have u30_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21543 h hv u23_4 u8_120
  have u31_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23368 h hv u24_6 u9_101
  have u32_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22402 h hv u13_3 u18_5 u24_6
  have u33_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c22542 h hv u13_3 u18_5 u24_6
  have u34_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28428 h hv u13_3 u18_5 u24_6
  have u35_102 : T {4, 5, 7} := by
    by_contra hv
    exact c31250 h h0 hv a315 n22
  have u36_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1805 h u1_121 u35_102 hv
  have u37_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28823 h hv u0_1 u35_102
  have u38_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10627 h hv u10_40 u35_102
  have u39_267 : ¬ Q {2, 3, 5, 7} := by
    intro hv
    exact c22242 h hv u13_3 u36_119
  have u40_261 : ¬ Q {2, 3, 4, 5} := by
    intro hv
    exact c21404 h hv u24_6 u36_119
  have u41_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c13982 h hv n22 u36_119
  have u42_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c985 h hv u29_150 u27_206 u40_261 u39_267 u32_268 u33_269
  have u43_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c977 h hv u29_150 u27_206 u40_261 u42_266 u39_267 u32_268 u33_269
  have u44_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c31251 h h0 hv u42_266 u41_208 u30_262 u26_27 u25_205 u23_4 u21_23 u17_12 u16_151 u15_39 u11_50
  have u45_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c1501 h a315 u38_184 hv u31_275 u44_305 u34_311 u37_314
  have u46_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c18463 h u45_240 u20_10 hv
  have u47_28 : T {0, 5, 7} := by
    by_contra hv
    exact c18478 h u45_240 hv u28_72
  have u48_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c18481 h u45_240 hv u12_71
  have u49_77 : ¬ T {2, 5, 7} := by
    intro hv
    exact c18537 h u45_240 u12_71 u19_76 hv
  have u50_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1820 h u1_121 hv u46_111
  have u51_285 : ¬ Q {2, 4, 8, 9} := by
    intro hv
    exact c24803 h hv u23_4 u26_27 u47_28
  have u52_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19880 h hv u48_31 u43_66
  have u53_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12092 h hv u15_39 u43_66 u49_77
  exact c1637 h u50_110 u53_194 u52_250 u51_285 u44_305 u4_321 u3_324 u2_325

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases082
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases082.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31253 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → T {4, 5, 7} → ¬ Q {0, 4, 5, 7} → False := by
  classical
  intro n242 n277 a102 n186
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u2_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u3_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c1525 h hv n186 n242 n277 u2_316 u1_319 u0_320
  exact c1517 h a102 n186 n242 n277 u3_297 u2_316 u1_319 u0_320

theorem c31254 (h : TenSystem T Q) :
    T {0, 1, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 6, 8} → False := by
  classical
  intro a5 n139 n124 n130 n145 n143 n144
  have u0_135 : Q {0, 1, 4, 6} := by
    by_contra hv
    exact c62 h a5 n124 n130 hv n139 n143 n144 n145
  exact c68 h u0_135 n124 n130 n139 n143 n144 n145

private theorem c31255 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 1, 3, 6} → ¬ T {2, 5, 7} → T {3, 4, 7} → ¬ Q {0, 1, 2, 6} → False := by
  classical
  intro a305 n145 n144 n143 n130 n77 a88 n124
  have u0_89 : T {3, 4, 8} := by
    by_contra hv
    exact c1335 h a305 hv
  have u1_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1350 h a305 hv
  have u2_5 : T {0, 1, 6} := by
    by_contra hv
    exact c27566 h a305 hv n77
  have u3_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4389 h hv a88 u0_89 u1_90
  exact c31254 h u2_5 u3_139 n124 n130 n145 n143 n144

private theorem c31256 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 6} → ¬ Q {3, 5, 8, 9} → Q {1, 3, 8, 9} → ¬ T {6, 8, 9} → ¬ T {0, 4, 5} → False := by
  classical
  intro n101 n311 a240 n119 n22
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_49 : T {1, 3, 9} := by
    by_contra hv
    exact c735 h a240 hv
  have u6_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h a240 hv
  have u7_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c23707 h hv u0_2 u6_48 u5_49
  have u8_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c326 h hv n22
  have u9_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u4_121 hv n119
  have u10_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c31253 h h0 hv u7_277 u9_102 u8_186
  have u11_297 : Q {3, 4, 5, 7} := by
    by_contra hv
    exact c1521 h u10_242 u8_186 u7_277 hv u1_316 u2_319 u3_320
  have u12_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1314 h u11_297 hv
  have u13_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1286 h u11_297 hv
  have u14_52 : T {1, 4, 7} := by
    by_contra hv
    exact c774 h u10_242 hv
  have u15_50 : T {1, 4, 5} := by
    by_contra hv
    exact c746 h u10_242 hv
  have u16_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h a240 hv
  have u17_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2241 h hv u16_100 u9_102
  have u18_80 : T {2, 6, 7} := by
    by_contra hv
    exact c18470 h a240 n22 hv
  have u19_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1779 h hv n119
  have u20_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c31252 h h0 hv n22
  have u21_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1802 h u4_121 n101 hv
  have u22_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18468 h a240 hv n101
  have u23_71 : T {2, 4, 5} := by
    by_contra hv
    exact c18554 h a240 n22 hv n101
  have u24_73 : ¬ T {2, 4, 7} := by
    intro hv
    exact c18549 h a240 u22_13 hv u18_80
  have u25_77 : ¬ T {2, 5, 7} := by
    intro hv
    exact c18551 h a240 u22_13 hv u18_80
  have u26_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3063 h hv u23_71 u21_120
  have u27_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4891 h hv u23_71 u16_100
  have u28_27 : T {0, 5, 6} := by
    by_contra hv
    exact c18476 h a240 hv u24_73
  have u29_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10717 h hv u15_50 u23_71 u9_102
  have u30_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5115 h hv u23_71 u13_86 u9_102
  have u31_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5255 h hv u23_71 u13_86 u9_102
  have u32_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c31255 h hv u31_145 u30_144 u27_143 u26_130 u25_77 u12_88 u17_124
  have u33_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23377 h hv u28_27 u14_52
  exact c1491 h a240 u29_184 u33_275 u32_305 n311 u19_314 u20_315

private theorem c31257 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → Q {1, 3, 8, 9} → ¬ T {6, 8, 9} → ¬ T {0, 4, 5} → False := by
  classical
  intro n311 a240 n119 n22
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_49 : T {1, 3, 9} := by
    by_contra hv
    exact c735 h a240 hv
  have u6_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h a240 hv
  have u7_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c23707 h hv u0_2 u6_48 u5_49
  have u8_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c326 h hv n22
  have u9_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u4_121 hv n119
  have u10_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c31253 h h0 hv u7_277 u9_102 u8_186
  have u11_297 : Q {3, 4, 5, 7} := by
    by_contra hv
    exact c1521 h u10_242 u8_186 u7_277 hv u1_316 u2_319 u3_320
  have u12_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1314 h u11_297 hv
  have u13_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1286 h u11_297 hv
  have u14_50 : T {1, 4, 5} := by
    by_contra hv
    exact c746 h u10_242 hv
  have u15_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h a240 hv
  have u16_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2241 h hv u15_100 u9_102
  have u17_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c18467 h a240 hv u9_102
  have u18_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1779 h hv n119
  have u19_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c31252 h h0 hv n22
  have u20_101 : T {4, 5, 6} := by
    by_contra hv
    exact c31256 h h0 hv n311 a240 n119 n22
  have u21_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10719 h hv u14_50 u20_101 u9_102
  have u22_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23461 h hv u14_50 u20_101 u9_102
  have u23_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1803 h u4_121 u20_101 hv
  have u24_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1823 h u4_121 u20_101 u9_102 hv
  have u25_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1825 h u4_121 u20_101 u9_102 hv
  have u26_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c18469 h a240 hv u20_101
  have u27_71 : ¬ T {2, 4, 5} := by
    intro hv
    exact c18561 h a240 hv u20_101 u9_102
  have u28_305 : Q {3, 4, 8, 9} := by
    by_contra hv
    exact c1491 h a240 u21_184 u22_275 hv n311 u18_314 u19_315
  have u29_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13842 h hv n22 u23_120
  have u30_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15758 h hv n22 u24_103 u25_104
  have u31_11 : T {0, 2, 5} := by
    by_contra hv
    exact c18488 h a240 hv u17_12 u26_13
  have u32_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3062 h hv u27_71 u23_120
  have u33_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c4978 h hv u27_71 u24_103 u25_104
  have u34_89 : T {3, 4, 8} := by
    by_contra hv
    exact c1335 h u28_305 hv
  have u35_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1350 h u28_305 hv
  have u36_59 : ¬ T {1, 6, 7} := by
    intro hv
    exact c27571 h u28_305 u31_11 hv
  have u37_145 : ¬ Q {0, 1, 6, 9} := by
    intro hv
    exact c5229 h hv u13_86 u12_88 u34_89
  have u38_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4389 h hv u12_88 u34_89 u35_90
  have u39_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15169 h hv u12_88 u34_89 u35_90
  have u40_222 : ¬ Q {1, 2, 6, 9} := by
    intro hv
    exact c16009 h hv u13_86 u12_88 u34_89
  have u41_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5089 h hv u13_86 u12_88 u35_90
  have u42_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c15869 h hv u13_86 u12_88 u35_90
  have u43_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c31254 h hv u38_139 u16_124 u32_130 u37_145 u33_143 u41_144
  have u44_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c593 h hv u16_124 u29_207 u39_216 u30_220 u42_221 u40_222
  have u45_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c587 h hv u16_124 u29_207 u44_212 u39_216 u30_220 u42_221 u40_222
  exact c27640 h u28_305 u43_5 u45_40 u36_59

theorem c31258 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 8, 9} → ¬ T {2, 4, 5} → ¬ T {7, 8, 9} → T {4, 5, 7} → False := by
  classical
  intro a240 n71 n120 a102
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u1_121 hv n120
  have u3_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1825 h u1_121 u2_101 a102 hv
  have u4_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1823 h u1_121 u2_101 a102 hv
  have u5_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17860 h hv n71 u4_103 u3_104
  have u6_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c10020 h hv n71 u4_103 u3_104
  have u7_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c1053 h hv n71
  have u8_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u1_121 u4_103 hv
  have u9_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1805 h u1_121 a102 hv
  have u10_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1940 h u1_121 hv u9_119 n120
  have u11_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26863 h hv u0_1 u10_116
  have u12_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1938 h u1_121 hv u9_119 n120
  have u13_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c27703 h hv u0_1 u12_110
  have u14_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u1_121 u12_110 hv
  have u15_64 : T {1, 8, 9} := by
    by_contra hv
    exact c952 h a240 hv
  have u16_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h a240 hv
  have u17_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c18559 h a240 hv u2_101 a102
  have u18_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31257 h h0 hv a240 u9_119 u17_22
  have u19_10 : T {0, 2, 4} := by
    by_contra hv
    exact c18462 h a240 hv u14_111
  have u20_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22801 h hv u15_64 u12_110 u10_116
  have u21_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6975 h hv u15_64 u16_100 u10_116
  have u22_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6835 h hv u15_64 u16_100 u10_116
  have u23_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c28662 h hv u17_22 n71 u3_104
  have u24_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28802 h hv u17_22 n71 u4_103
  have u25_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h u18_311 hv
  have u26_59 : ¬ T {1, 6, 7} := by
    intro hv
    exact c28411 h u18_311 u19_10 hv
  have u27_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c1412 h hv u6_179 u5_235 u20_270 u11_300 u13_306 u23_312 u24_313
  have u28_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1947 h hv u25_93 u8_118
  have u29_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7098 h hv u26_59 u27_95 u14_111
  have u30_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7238 h hv u26_59 u27_95 u14_111
  have u31_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c141 h hv u28_122 u7_155 u22_156 u21_157 u29_158 u30_159
  exact c137 h u19_10 u28_122 u31_149 u7_155 u22_156 u21_157 u29_158 u30_159

theorem c31261 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 4, 5, 6} → ¬ Q {1, 4, 5, 6} → T {4, 5, 6} → ¬ Q {2, 4, 5, 6} → False := by
  classical
  intro n185 n241 a101 n276
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u3_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1502 h a101 n185 n241 n276 hv u0_316 u1_317 u2_318
  exact c1510 h u3_296 n185 n241 n276 u0_316 u1_317 u2_318

theorem c31262 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 8, 9} → ¬ Q {2, 4, 5, 6} → T {4, 5, 6} → False := by
  classical
  intro a275 n276 a101
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_69 : T {2, 3, 8} := by
    by_contra hv
    exact c1035 h a275 hv
  have u3_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1050 h a275 hv
  have u4_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10827 h hv u0_37 u2_69 u3_70
  have u5_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18667 h hv u1_9 u2_69 u3_70
  exact c31261 h h0 u4_185 u5_241 a101 n276

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases083
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases083.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31263 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → ¬ Q {0, 1, 2, 7} → T {6, 7, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 3, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {3, 6, 8, 9} → T {3, 4, 5} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  classical
  intro a311 n125 a118 n127 n126 n184 n240 n314 a86 n275 n315
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h a311 hv
  have u2_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1410 h a311 hv
  have u3_305 : Q {3, 4, 8, 9} := by
    by_contra hv
    exact c1497 h a311 n184 n240 n275 hv n314 n315
  have u4_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1947 h hv u1_93 a118
  have u5_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2255 h hv a86 u1_93 u2_94
  have u6_89 : T {3, 4, 8} := by
    by_contra hv
    exact c1335 h u3_305 hv
  have u7_123 : Q {0, 1, 2, 5} := by
    by_contra hv
    exact c4 h u0_121 u4_122 hv u5_124 n125 n126 n127
  exact c2087 h u7_123 u6_89 a118

theorem c31264 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 7} → ¬ Q {0, 4, 5, 6} → ¬ T {2, 4, 5} → ¬ T {7, 8, 9} → False := by
  classical
  intro a102 n185 n71 n120
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := h0
  have u5_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u4_121 hv n120
  have u6_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c1059 h hv n71
  have u7_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 n185 hv u5_101 u6_276
  have u8_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h u7_241 hv
  have u9_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1506 h u7_241 n185 u6_276 hv u0_316 u1_317 u2_318
  have u10_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h u9_296 hv
  have u11_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8475 h hv u8_50 u10_86 u5_101
  have u12_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8335 h hv u8_50 u10_86 u5_101
  have u13_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1359 h u9_296 hv
  have u14_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h u7_241 hv
  have u15_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c31262 h h0 hv u6_276 u5_101
  have u16_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv n120
  have u17_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1805 h u4_121 a102 hv
  have u18_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28823 h hv u3_1 a102
  have u19_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1823 h u4_121 u5_101 a102 hv
  have u20_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c31258 h h0 hv n71 n120 a102
  have u21_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10719 h hv u8_50 u5_101 a102
  have u22_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2563 h hv u10_86 u5_101 a102
  have u23_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2703 h hv u10_86 u5_101 a102
  have u24_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1938 h u4_121 hv u17_119 n120
  have u25_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u4_121 u19_103 hv
  have u26_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6151 h hv u14_55 u24_110
  have u27_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2371 h hv u13_91 u24_110
  have u28_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c31263 h h0 hv u27_125 u25_118 u23_127 u22_126 u21_184 u20_240 u18_314 u10_86 u15_275 u16_315
  have u29_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c1495 h hv u21_184 u20_240 u15_275 u28_311 u18_314 u16_315
  have u30_100 : ¬ T {3, 8, 9} := by
    intro hv
    exact c1487 h hv u21_184 u20_240 u15_275 u29_305 u28_311 u18_314 u16_315
  have u31_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18604 h u7_241 hv u30_100
  have u32_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c26311 h u9_296 u31_13 hv
  have u33_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6976 h hv u32_64 u30_100 u17_119
  have u34_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7536 h hv u32_64 u30_100 u17_119
  have u35_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c192 h hv u27_125 u26_152 u33_157 u34_161 u12_167 u11_168
  exact c182 h u31_13 u27_125 u26_152 u33_157 u34_161 u35_164 u12_167 u11_168

private theorem c31265 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 2, 3, 7} → Q {3, 4, 5, 6} → Q {1, 4, 5, 6} → ¬ Q {2, 3, 8, 9} → ¬ T {7, 8, 9} → False := by
  classical
  intro n116 n240 n305 n311 n125 n152 a296 a241 n275 n120
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u0_121 hv n120
  have u2_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h a241 hv
  have u3_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h a296 hv
  have u4_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8475 h hv u2_50 u3_86 u1_101
  have u5_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8335 h hv u2_50 u3_86 u1_101
  have u6_51 : T {1, 4, 6} := by
    by_contra hv
    exact c759 h a241 hv
  have u7_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv n120
  have u8_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u0_121 hv n116
  have u9_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10727 h hv u6_51 u1_101 u8_105
  have u10_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1499 h hv u9_184 n240 n275 n305 n311 u7_315
  have u11_100 : ¬ T {3, 8, 9} := by
    intro hv
    exact c1487 h hv u9_184 n240 n275 n305 n311 u10_314 u7_315
  have u12_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18604 h a241 hv u11_100
  have u13_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c26311 h a296 u12_13 hv
  have u14_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6974 h hv u13_64 u11_100 n116
  have u15_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7956 h hv u13_64 u11_100 n116
  have u16_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c190 h hv n125 n152 u14_157 u15_164 u5_167 u4_168
  exact c182 h u12_13 n125 n152 u14_157 u16_161 u15_164 u5_167 u4_168

private theorem c31266 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → T {6, 8, 9} → Q {3, 4, 5, 6} → Q {1, 4, 5, 6} → ¬ Q {2, 3, 8, 9} → ¬ T {7, 8, 9} → False := by
  classical
  intro n240 n305 n311 a119 a296 a241 n275 n120
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h a296 hv
  have u2_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2363 h hv u1_86 a119
  have u3_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h a241 hv
  have u4_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6143 h hv u3_50 a119
  have u5_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u0_121 hv n120
  have u6_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8475 h hv u3_50 u1_86 u5_101
  have u7_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8335 h hv u3_50 u1_86 u5_101
  have u8_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h a241 hv
  have u9_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv n120
  have u10_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31265 h h0 hv n240 n305 n311 u2_125 u4_152 a296 a241 n275 n120
  have u11_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1935 h u0_121 hv u10_116 a119
  have u12_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u0_121 u11_110 hv
  have u13_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10743 h hv u8_55 u5_101 u12_111
  have u14_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1499 h hv u13_184 n240 n275 n305 n311 u9_315
  have u15_100 : ¬ T {3, 8, 9} := by
    intro hv
    exact c1487 h hv u13_184 n240 n275 n305 n311 u14_314 u9_315
  have u16_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18604 h a241 hv u15_100
  have u17_64 : ¬ T {1, 8, 9} := by
    intro hv
    exact c26311 h a296 u16_13 hv
  have u18_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7534 h hv u17_64 u15_100 u11_110
  have u19_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7954 h hv u17_64 u15_100 u11_110
  have u20_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c188 h hv u2_125 u4_152 u18_161 u19_164 u7_167 u6_168
  exact c182 h u16_13 u2_125 u4_152 u20_157 u18_161 u19_164 u7_167 u6_168

private theorem c31267 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {0, 4, 5, 6} → ¬ T {2, 4, 5} → ¬ T {7, 8, 9} → False := by
  classical
  intro n305 n311 n185 n71 n120
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u3_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u4_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31264 h h0 hv n185 n71 n120
  have u5_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u3_121 u4_102 hv
  have u6_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u3_121 hv n120
  have u7_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c1059 h hv n71
  have u8_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 n185 hv u6_101 u7_276
  have u9_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h u8_241 hv
  have u10_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1506 h u8_241 n185 u7_276 hv u0_316 u1_317 u2_318
  have u11_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h u10_296 hv
  have u12_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8615 h hv u9_50 u11_86 u6_101
  have u13_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1359 h u10_296 hv
  have u14_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h u8_241 hv
  have u15_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c31262 h h0 hv u7_276 u6_101
  have u16_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv n120
  have u17_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c1788 h hv n120
  have u18_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31266 h h0 hv n305 n311 u5_119 u10_296 u8_241 u15_275 n120
  have u19_22 : T {0, 4, 5} := by
    by_contra hv
    exact c18556 h u18_240 hv n71 u4_102
  have u20_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c18471 h u18_240 u19_22 hv
  have u21_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c18469 h u18_240 hv u6_101
  have u22_73 : T {2, 4, 7} := by
    by_contra hv
    exact c18548 h u18_240 u21_13 hv u20_80
  have u23_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10637 h hv u14_55 u22_73
  have u24_148 : ¬ Q {0, 1, 8, 9} := by
    intro hv
    exact c5595 h hv u22_73 u13_91
  have u25_314 : Q {3, 6, 8, 9} := by
    by_contra hv
    exact c1491 h u18_240 u23_184 u15_275 n305 n311 hv u16_315
  have u26_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c28837 h u25_314 u19_22 hv
  have u27_36 : T {0, 8, 9} := by
    by_contra hv
    exact c26320 h u10_296 hv u26_41
  have u28_68 : ¬ T {2, 3, 7} := by
    intro hv
    exact c18621 h u8_241 u27_36 hv
  have u29_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12948 h hv u26_41 u28_68 u20_80
  have u30_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12108 h hv u26_41 u28_68 u20_80
  have u31_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c539 h hv u24_148 u12_169 u23_184 u30_194 u29_200 u17_204
  exact c527 h u27_36 u24_148 u12_169 u23_184 u30_194 u29_200 u31_203 u17_204

theorem c31268 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → ¬ Q {0, 4, 5, 6} → ¬ T {2, 4, 5} → ¬ T {7, 8, 9} → False := by
  classical
  intro n311 n185 n71 n120
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c1059 h hv n71
  have u6_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u4_121 hv n120
  have u7_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 n185 hv u6_101 u5_276
  have u8_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1506 h u7_241 n185 u5_276 hv u0_316 u1_317 u2_318
  have u9_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h u8_296 hv
  have u10_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31264 h h0 hv n185 n71 n120
  have u11_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u4_121 u10_102 hv
  have u12_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2363 h hv u9_86 u11_119
  have u13_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1299 h u8_296 hv
  have u14_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h u7_241 hv
  have u15_51 : T {1, 4, 6} := by
    by_contra hv
    exact c759 h u7_241 hv
  have u16_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h u7_241 hv
  have u17_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c31262 h h0 hv u5_276 u6_101
  have u18_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c1053 h hv n71
  have u19_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv n120
  have u20_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c1790 h hv n120
  have u21_305 : Q {3, 4, 8, 9} := by
    by_contra hv
    exact c31267 h h0 hv n311 n185 n71 n120
  have u22_89 : T {3, 4, 8} := by
    by_contra hv
    exact c1335 h u21_305 hv
  have u23_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1350 h u21_305 hv
  have u24_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1494 h u21_305 hv
  have u25_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1644 h u21_305 hv
  have u26_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c27563 h u21_305 u3_1 hv
  have u27_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c27575 h u21_305 hv u14_55
  have u28_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7469 h hv u13_87 u22_89 u23_90
  have u29_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5509 h hv u9_86 u13_87 u22_89
  have u30_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2665 h hv u9_86 u13_87 u22_89
  have u31_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16289 h hv u9_86 u13_87 u22_89
  have u32_146 : ¬ Q {0, 1, 7, 8} := by
    intro hv
    exact c5369 h hv u9_86 u13_87 u23_90
  have u33_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2525 h hv u9_86 u13_87 u23_90
  have u34_223 : ¬ Q {1, 2, 7, 8} := by
    intro hv
    exact c16149 h hv u9_86 u13_87 u23_90
  have u35_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2247 h hv u9_86 u22_89 u23_90
  have u36_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2107 h hv u13_87 u22_89 u23_90
  have u37_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1935 h u4_121 u25_110 hv u11_119
  have u38_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1872 h u4_121 u10_102 u26_111 hv
  have u39_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1870 h u4_121 u10_102 u26_111 hv
  have u40_64 : T {1, 8, 9} := by
    by_contra hv
    exact c26310 h u8_296 u27_13 hv
  have u41_122 : Q {0, 1, 2, 4} := by
    by_contra hv
    exact c4 h u4_121 hv u36_123 u35_124 u12_125 u33_126 u30_127
  have u42_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u4_121 hv u37_116
  have u43_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1813 h u4_121 hv u38_115
  have u44_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u4_121 hv u39_114
  have u45_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c7395 h hv u40_64 u24_100 u25_110
  have u46_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5995 h hv u40_64 u25_110 u11_119
  have u47_3 : T {0, 1, 4} := by
    by_contra hv
    exact c33 h u41_122 hv
  have u48_38 : T {1, 2, 4} := by
    by_contra hv
    exact c558 h u41_122 hv
  have u49_96 : ¬ T {3, 6, 8} := by
    intro hv
    exact c1953 h u41_122 hv u38_115
  have u50_97 : ¬ T {3, 6, 9} := by
    intro hv
    exact c1955 h u41_122 hv u39_114
  have u51_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10727 h hv u15_51 u6_101 u42_105
  have u52_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7635 h hv u15_51 u13_87 u42_105
  have u53_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7775 h hv u15_51 u13_87 u42_105
  have u54_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c28891 h hv u47_3 u48_38 u16_50
  have u55_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c152 h hv u36_123 u46_150 u18_155 u45_160 u28_161 u52_162 u53_163
  have u56_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c1495 h u21_305 u51_184 hv u17_275 n311 u54_314 u19_315
  have u57_12 : T {0, 2, 6} := by
    by_contra hv
    exact c18488 h u56_240 u55_11 hv u27_13
  have u58_76 : T {2, 5, 6} := by
    by_contra hv
    exact c18530 h u56_240 u55_11 n71 hv
  have u59_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18324 h hv u55_11 u43_106
  have u60_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18184 h hv u55_11 u44_107
  have u61_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19724 h hv u55_11 u49_96
  have u62_248 : ¬ Q {1, 4, 7, 8} := by
    intro hv
    exact c19584 h hv u55_11 u50_97
  have u63_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c20567 h hv u57_12 u22_89
  have u64_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20427 h hv u57_12 u23_90
  have u65_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c27569 h u21_305 hv u58_76
  have u66_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c944 h hv u29_147 u31_224 u59_239 u61_249 u63_255 u20_260
  have u67_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c929 h hv u32_146 u34_223 u60_238 u62_248 u64_254 u20_260
  have u68_62 : ¬ T {1, 7, 8} := by
    intro hv
    exact c917 h hv u32_146 u34_223 u60_238 u62_248 u64_254 u67_257 u20_260
  have u69_63 : ¬ T {1, 7, 9} := by
    intro hv
    exact c932 h hv u29_147 u31_224 u59_239 u61_249 u63_255 u66_258 u20_260
  exact c26374 h u8_296 u65_6 u68_62 u69_63

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases084
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases084.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31269 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 4, 5, 6} → ¬ T {2, 4, 5} → ¬ T {7, 8, 9} → False := by
  classical
  intro n185 n71 n120
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c1059 h hv n71
  have u6_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c1053 h hv n71
  have u7_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u4_121 hv n120
  have u8_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv n120
  have u9_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 n185 hv u7_101 u5_276
  have u10_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h u9_241 hv
  have u11_51 : T {1, 4, 6} := by
    by_contra hv
    exact c759 h u9_241 hv
  have u12_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h u9_241 hv
  have u13_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1506 h u9_241 n185 u5_276 hv u2_316 u1_317 u0_318
  have u14_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h u13_296 hv
  have u15_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1359 h u13_296 hv
  have u16_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c31264 h h0 hv n185 n71 n120
  have u17_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u4_121 u16_102 hv
  have u18_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2363 h hv u14_86 u17_119
  have u19_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31268 h h0 hv n185 n71 n120
  have u20_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h u19_311 hv
  have u21_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1410 h u19_311 hv
  have u22_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1496 h u19_311 hv
  have u23_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1734 h u19_311 hv
  have u24_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c28403 h u19_311 u3_1 hv
  have u25_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c28415 h u19_311 hv u11_51
  have u26_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6909 h hv u15_91 u20_93 u21_94
  have u27_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2673 h hv u14_86 u15_91 u20_93
  have u28_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2533 h hv u14_86 u15_91 u21_94
  have u29_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2255 h hv u14_86 u20_93 u21_94
  have u30_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1967 h hv u15_91 u20_93 u21_94
  have u31_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1935 h u4_121 hv u23_116 u17_119
  have u32_108 : T {4, 7, 8} := by
    by_contra hv
    exact c1838 h u4_121 u16_102 u24_105 hv
  have u33_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1840 h u4_121 u16_102 u24_105 hv
  have u34_64 : T {1, 8, 9} := by
    by_contra hv
    exact c26310 h u13_296 u25_13 hv
  have u35_123 : Q {0, 1, 2, 5} := by
    by_contra hv
    exact c4 h u4_121 u30_122 hv u29_124 u18_125 u28_126 u27_127
  have u36_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u4_121 u31_110 hv
  have u37_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c1817 h u4_121 u32_108 hv
  have u38_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c1819 h u4_121 u33_109 hv
  have u39_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6835 h hv u34_64 u22_100 u23_116
  have u40_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5855 h hv u34_64 u23_116 u17_119
  have u41_4 : T {0, 1, 5} := by
    by_contra hv
    exact c48 h u35_123 hv
  have u42_39 : T {1, 2, 5} := by
    by_contra hv
    exact c573 h u35_123 hv
  have u43_88 : ¬ T {3, 4, 7} := by
    intro hv
    exact c2085 h u35_123 hv u17_119
  have u44_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7075 h hv u12_55 u15_91 u36_111
  have u45_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7215 h hv u12_55 u15_91 u36_111
  have u46_273 : ¬ Q {2, 3, 7, 8} := by
    intro hv
    exact c23151 h hv u41_4 u10_50 u12_55
  have u47_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c23291 h hv u41_4 u10_50 u12_55
  have u48_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c28619 h hv u41_4 u42_39 u10_50
  have u49_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28759 h hv u41_4 u42_39 u10_50
  have u50_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10379 h hv u42_39 u10_50 u12_55
  have u51_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10519 h hv u42_39 u10_50 u12_55
  have u52_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27351 h hv u41_4 u42_39 u12_55
  have u53_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c27491 h hv u41_4 u42_39 u12_55
  have u54_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c137 h hv u30_122 u40_149 u6_155 u39_156 u26_157 u44_158 u45_159
  have u55_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18182 h hv u54_10 u37_113
  have u56_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18322 h hv u54_10 u38_112
  have u57_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1467 h hv u50_182 u55_238 u46_273 u52_303 u48_312 u8_315
  have u58_98 : ¬ T {3, 7, 8} := by
    intro hv
    exact c1457 h hv u50_182 u55_238 u46_273 u52_303 u57_309 u48_312 u8_315
  have u59_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c1482 h hv u51_183 u56_239 u47_274 u53_304 u49_313 u8_315
  have u60_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c1472 h hv u51_183 u56_239 u47_274 u53_304 u59_310 u49_313 u8_315
  exact c2122 h u35_123 u43_88 u58_98 u60_99

theorem c31274 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 6, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {3, 6, 8, 9} → T {6, 8, 9} → False := by
  classical
  intro n203 n294 n314 a119
  have u0_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u3_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c1776 h hv n203 n294 n314 u2_324 u1_328 u0_330
  exact c1772 h a119 n203 u3_259 n294 n314 u2_324 u1_328 u0_330

theorem c31281 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → T {4, 6, 7} → ¬ Q {0, 4, 6, 7} → False := by
  classical
  intro n280 n245 a105 n189
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u3_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c1562 h a105 n189 n245 n280 hv u0_316 u1_322 u2_323
  exact c1570 h u3_300 n189 n245 n280 u0_316 u1_322 u2_323

theorem c31288 (h : TenSystem T Q) :
    ¬ Q {3, 5, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {3, 7, 8, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {3, 6, 7, 9} → T {3, 7, 9} → ¬ Q {1, 3, 7, 9} → False := by
  classical
  intro n310 n183 n315 n274 n313 a99 n239
  have u0_304 : Q {3, 4, 7, 9} := by
    by_contra hv
    exact c1472 h a99 n183 n239 n274 hv n310 n313 n315
  exact c1480 h u0_304 n183 n239 n274 n310 n313 n315

theorem c31290 (h : TenSystem T Q) :
    ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 4, 9} → T {0, 2, 4} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 1, 2, 4} → ¬ Q {0, 2, 4, 5} → False := by
  classical
  intro n157 n158 n159 a10 n156 n122 n155
  have u0_149 : Q {0, 2, 3, 4} := by
    by_contra hv
    exact c137 h a10 n122 hv n155 n156 n157 n158 n159
  exact c141 h u0_149 n122 n155 n156 n157 n158 n159

theorem c31297 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 8} → Q {0, 2, 3, 4} → ¬ Q {1, 4, 6, 8} → T {1, 5, 7} → Q {0, 2, 4, 9} → ¬ Q {3, 4, 6, 8} → ¬ T {6, 8, 9} → False := by
  classical
  intro n117 a149 n246 a56 a159 n301 n119
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1906 h u0_121 hv n117 n119
  have u5_45 : T {1, 3, 5} := by
    by_contra hv
    exact c7122 h a159 hv n117
  have u6_58 : T {1, 5, 9} := by
    by_contra hv
    exact c5728 h a149 hv n117
  have u7_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11505 h hv u5_45 a56 u6_58
  have u8_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24277 h hv u5_45 a56 u6_58
  exact c1577 h u4_106 u7_190 n246 u8_281 n301 u3_317 u2_322 u1_324

private theorem c31298 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 8} → T {6, 7, 8} → Q {0, 2, 3, 4} → ¬ Q {1, 4, 6, 8} → T {1, 5, 7} → Q {0, 2, 4, 9} → ¬ Q {3, 4, 6, 8} → False := by
  classical
  intro a106 a117 a149 n246 a56 a159 n301
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c1903 h u0_121 a106 hv a117
  have u5_47 : T {1, 3, 7} := by
    by_contra hv
    exact c7126 h a159 hv u4_112
  have u6_63 : T {1, 7, 9} := by
    by_contra hv
    exact c5738 h a149 hv u4_112
  have u7_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11513 h hv u5_47 a56 u6_63
  have u8_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24285 h hv u5_47 a56 u6_63
  exact c1577 h a106 u7_190 n246 u8_281 n301 u3_317 u2_322 u1_324

private theorem c31299 (h : TenSystem T Q) :
    ¬ Q {1, 2, 5, 7} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 5, 6, 7} → T {1, 5, 7} → ¬ Q {0, 1, 5, 7} → False := by
  classical
  intro n217 n255 n254 n232 n251 a56 n140
  have u0_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c827 h a56 n140 n217 n232 hv n251 n254 n255
  exact c835 h u0_242 n140 n217 n232 n251 n254 n255

private theorem c31300 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 3, 4} → ¬ Q {1, 4, 6, 8} → Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → ¬ T {6, 8, 9} → False := by
  classical
  intro a149 n246 a159 n96 n119
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u2_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u3_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20445 h hv u0_9 u1_10 u2_15
  have u4_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20025 h hv u0_9 u1_10 u2_15
  have u5_56 : T {1, 5, 7} := by
    by_contra hv
    exact c7132 h a159 hv n96
  have u6_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1434 h hv n96
  have u7_117 : T {6, 7, 8} := by
    by_contra hv
    exact c31297 h h0 hv a149 n246 u5_56 a159 u6_301 n119
  have u8_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c7123 h a159 hv u7_117
  have u9_58 : ¬ T {1, 5, 9} := by
    intro hv
    exact c5729 h a149 hv u7_117
  have u10_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c671 h hv u8_45
  have u11_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c868 h hv u9_58
  have u12_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31298 h h0 hv u7_117 a149 n246 u5_56 a159 u6_301
  have u13_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15364 h hv n96 u12_106 n119
  have u14_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4584 h hv n96 u12_106 n119
  exact c31299 h u13_217 u11_255 u3_254 u10_232 u4_251 u5_56 u14_140

theorem c31301 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → Q {0, 2, 4, 9} → False := by
  classical
  intro a232 a159
  have u0_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1113 h a159 hv
  have u1_26 : T {0, 4, 9} := by
    by_contra hv
    exact c380 h a159 hv
  have u2_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u3_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u4_32 : ¬ T {0, 6, 8} := by
    intro hv
    exact c17357 h a232 hv u0_75
  have u5_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17365 h a232 u3_10 hv u2_15
  have u6_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c17373 h a232 u3_10 hv u1_26
  exact c17378 h a232 u5_12 u6_23 u4_32

theorem c31302 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 7} → Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → False := by
  classical
  intro n140 n217 a159 n96
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c31301 h hv a159
  have u3_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u4_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u5_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20445 h hv u0_9 u3_10 u4_15
  have u6_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20025 h hv u0_9 u3_10 u4_15
  have u7_56 : T {1, 5, 7} := by
    by_contra hv
    exact c7132 h a159 hv n96
  have u8_255 : Q {1, 5, 7, 9} := by
    by_contra hv
    exact c31299 h n217 hv u5_254 u2_232 u6_251 u7_56 n140
  have u9_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c841 h u8_255 n140 n217 u2_232 hv u6_251 u5_254
  have u10_63 : T {1, 7, 9} := by
    by_contra hv
    exact c941 h u8_255 hv
  have u11_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1715 h u8_255 hv
  have u12_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c20563 h u8_255 u0_9 hv
  have u13_50 : T {1, 4, 5} := by
    by_contra hv
    exact c746 h u9_242 hv
  have u14_52 : T {1, 4, 7} := by
    by_contra hv
    exact c774 h u9_242 hv
  have u15_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c18743 h u9_242 u0_9 hv
  have u16_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6329 h hv u14_52 u7_56 u10_63
  have u17_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6041 h hv u14_52 u7_56 u10_63
  have u18_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19303 h hv u0_9 u11_115
  have u19_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1904 h u1_121 u12_106 hv u15_119
  have u20_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1906 h u1_121 u12_106 hv u15_119
  have u21_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6423 h hv u13_50 u20_117
  have u22_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c31300 h h0 hv u18_246 a159 n96 u15_119
  have u23_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u1_121 hv u19_112
  have u24_60 : ¬ T {1, 6, 8} := by
    intro hv
    exact c7251 h a159 hv u19_112 u20_117
  have u25_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5872 h hv u24_60 u23_109
  have u26_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6260 h hv u24_60 u12_106 u15_119
  exact c124 h u1_121 u22_149 u25_150 u17_151 u26_152 u16_153 u21_154

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases085
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases085.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31303 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 7, 9} → Q {0, 1, 5, 7} → Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → False := by
  classical
  intro a255 a140 a159 n96
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u3_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u4_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u5_4 : T {0, 1, 5} := by
    by_contra hv
    exact c56 h a140 hv
  have u6_6 : T {0, 1, 7} := by
    by_contra hv
    exact c84 h a140 hv
  have u7_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26047 h hv u0_2 u5_4 u6_6
  have u8_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c31301 h hv a159
  have u9_26 : T {0, 4, 9} := by
    by_contra hv
    exact c380 h a159 hv
  have u10_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u11_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u12_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1440 h hv n96
  have u13_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c20563 h a255 u4_9 hv
  have u14_32 : T {0, 6, 8} := by
    by_contra hv
    exact c20698 h a255 hv n96 u13_106
  have u15_81 : T {2, 6, 8} := by
    by_contra hv
    exact c20700 h a255 hv n96 u13_106
  have u16_119 : T {6, 8, 9} := by
    by_contra hv
    exact c4584 h a140 n96 u13_106 hv
  have u17_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c20581 h a255 u14_32 hv
  have u18_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16605 h hv u14_32 u15_81 u16_119
  have u19_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16901 h hv u14_32 u15_81 u16_119
  have u20_16 : ¬ T {0, 3, 4} := by
    intro hv
    exact c20571 h a255 hv u15_81
  have u21_203 : Q {0, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 hv u7_294 u12_314 u16_119
  have u22_33 : T {0, 6, 9} := by
    by_contra hv
    exact c495 h u21_203 hv
  have u23_36 : T {0, 8, 9} := by
    by_contra hv
    exact c538 h u21_203 hv
  have u24_259 : Q {1, 6, 8, 9} := by
    by_contra hv
    exact c1774 h u21_203 hv u7_294 u12_314 u3_324 u2_328 u1_330
  have u25_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c13757 h hv u9_26 u22_33 u23_36
  have u26_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14039 h hv u9_26 u22_33 u23_36
  have u27_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17535 h hv u10_15 u9_26 u22_33
  have u28_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18237 h hv u10_15 u9_26 u22_33
  have u29_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17257 h hv u10_15 u9_26 u23_36
  have u30_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17817 h hv u10_15 u9_26 u23_36
  have u31_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c21143 h u24_259 u4_9 u11_10 hv
  have u32_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c21145 h u24_259 u4_9 u11_10 hv
  have u33_86 : T {3, 4, 5} := by
    by_contra hv
    exact c21214 h u24_259 u20_16 u17_65 hv
  have u34_88 : T {3, 4, 7} := by
    by_contra hv
    exact c21216 h u24_259 u20_16 u17_65 hv
  have u35_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18324 h hv u31_11 u13_106
  have u36_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17626 h hv u32_13 u13_106
  have u37_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c13379 h u21_203 hv u33_86 u34_88
  have u38_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c694 h hv u26_208 u19_228 u8_232 u30_235 u28_238 u35_239
  have u39_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c664 h hv u25_206 u18_226 u29_231 u8_232 u27_233 u36_234
  have u40_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c662 h hv u39_129 u25_206 u18_226 u29_231 u8_232 u27_233 u36_234
  have u41_47 : T {1, 3, 7} := by
    by_contra hv
    exact c13316 h u21_203 u37_44 u40_45 hv
  exact c692 h u41_47 u38_131 u26_208 u19_228 u8_232 u30_235 u28_238 u35_239

private theorem c31304 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 8} → ¬ T {0, 2, 5} → T {4, 6, 8} → Q {1, 4, 5, 7} → ¬ T {3, 6, 8} → False := by
  classical
  intro a117 n11 a106 a242 n96
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c19724 h hv n11 n96
  have u3_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c18743 h a242 u1_9 hv
  have u4_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16782 h hv n11 u3_119
  have u5_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1813 h u0_121 a106 hv
  have u6_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1809 h u0_121 hv a117
  have u7_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c1903 h u0_121 a106 hv a117
  have u8_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1890 h u0_121 u6_104 u5_115 hv
  have u9_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1886 h u0_121 u6_104 hv u5_115
  have u10_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14804 h hv n96 u7_112 u3_119
  have u11_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c4024 h hv n96 u7_112 u3_119
  have u12_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19163 h hv u1_9 u8_116
  have u13_248 : ¬ Q {1, 4, 7, 8} := by
    intro hv
    exact c19583 h hv u1_9 u9_113
  exact c775 h a242 u11_136 u10_213 u4_228 u12_245 u13_248 u2_249

private theorem c31305 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 2, 5} → ¬ Q {1, 2, 5, 7} → Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → False := by
  classical
  intro n11 n217 a159 n96
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u4_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u5_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u6_140 : Q {0, 1, 5, 7} := by
    by_contra hv
    exact c31302 h h0 hv n217 a159 n96
  have u7_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u8_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u9_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20445 h hv u1_9 u7_10 u8_15
  have u10_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20025 h hv u1_9 u7_10 u8_15
  have u11_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c31301 h hv a159
  have u12_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c31303 h h0 hv u6_140 a159 n96
  have u13_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c829 h u6_140 n217 u11_232 hv u10_251 u9_254 u12_255
  have u14_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c18743 h u13_242 u1_9 hv
  have u15_32 : T {0, 6, 8} := by
    by_contra hv
    exact c18862 h u13_242 hv n96 u14_119
  have u16_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c18757 h u13_242 u15_32 hv
  have u17_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c1038 h hv u16_70
  have u18_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c18767 h u13_242 u1_9 hv u8_15
  have u19_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c200 h hv u18_14
  have u20_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c18765 h u13_242 u1_9 hv u8_15
  have u21_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c170 h hv u20_12
  have u22_106 : T {4, 6, 8} := by
    by_contra hv
    exact c4584 h u6_140 n96 hv u14_119
  have u23_4 : T {0, 1, 5} := by
    by_contra hv
    exact c56 h u6_140 hv
  have u24_6 : T {0, 1, 7} := by
    by_contra hv
    exact c84 h u6_140 hv
  have u25_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24223 h hv u0_2 u23_4 u24_6
  have u26_56 : T {1, 5, 7} := by
    by_contra hv
    exact c7132 h a159 hv n96
  have u27_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1434 h hv n96
  have u28_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c155 h hv n11
  have u29_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c31304 h h0 hv n11 u22_106 u13_242 n96
  have u30_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1808 h u2_121 hv u29_117
  have u31_45 : T {1, 3, 5} := by
    by_contra hv
    exact c7122 h a159 hv u29_117
  have u32_60 : T {1, 6, 8} := by
    by_contra hv
    exact c7248 h a159 hv n96 u29_117
  have u33_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6157 h hv u32_60 u30_104
  have u34_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c7155 h a159 u31_45 u26_56 hv
  have u35_55 : ¬ T {1, 5, 6} := by
    intro hv
    exact c7151 h a159 u31_45 hv u26_56
  have u36_149 : Q {0, 2, 3, 4} := by
    by_contra hv
    exact c124 h u2_121 hv u28_150 u21_151 u33_152 u19_153 u17_154
  have u37_58 : T {1, 5, 9} := by
    by_contra hv
    exact c5746 h u36_149 u35_55 u34_57 hv
  have u38_246 : Q {1, 4, 6, 8} := by
    by_contra hv
    exact c31297 h h0 u29_117 u36_149 hv u26_56 a159 u27_301 u14_119
  have u39_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11505 h hv u31_45 u26_56 u37_58
  exact c1581 h u38_246 u39_190 u25_281 u27_301 u5_317 u4_322 u3_324

theorem c31306 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 2, 5, 7} → Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → False := by
  classical
  intro n217 a159 n96
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u5_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c31301 h hv a159
  have u6_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u7_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u8_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20445 h hv u1_9 u6_10 u7_15
  have u9_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20025 h hv u1_9 u6_10 u7_15
  have u10_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1434 h hv n96
  have u11_140 : Q {0, 1, 5, 7} := by
    by_contra hv
    exact c31302 h h0 hv n217 a159 n96
  have u12_4 : T {0, 1, 5} := by
    by_contra hv
    exact c56 h u11_140 hv
  have u13_6 : T {0, 1, 7} := by
    by_contra hv
    exact c84 h u11_140 hv
  have u14_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24223 h hv u0_2 u12_4 u13_6
  have u15_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c31303 h h0 hv u11_140 a159 n96
  have u16_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c829 h u11_140 n217 u5_232 hv u9_251 u8_254 u15_255
  have u17_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c18743 h u16_242 u1_9 hv
  have u18_106 : T {4, 6, 8} := by
    by_contra hv
    exact c4584 h u11_140 n96 hv u17_119
  have u19_11 : T {0, 2, 5} := by
    by_contra hv
    exact c31305 h h0 hv n217 a159 n96
  have u20_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19325 h hv u1_9 u19_11 u7_15
  have u21_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c1579 h hv u20_246 u14_281 u10_301 u4_317 u3_322 u2_324
  exact c1577 h u18_106 u21_190 u20_246 u14_281 u10_301 u4_317 u3_322 u2_324

theorem c31307 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 6, 8} → T {4, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {0, 4, 6, 8} → False := by
  classical
  intro n246 a106 n301 n190
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u3_281 : Q {2, 4, 6, 8} := by
    by_contra hv
    exact c1577 h a106 n190 n246 hv n301 u0_317 u1_322 u2_324
  exact c1583 h u3_281 n190 n246 n301 u0_317 u1_322 u2_324

theorem c31308 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → False := by
  classical
  intro n119 a159 n96
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u5_217 : Q {1, 2, 5, 7} := by
    by_contra hv
    exact c31306 h h0 hv a159 n96
  have u6_41 : T {1, 2, 7} := by
    by_contra hv
    exact c609 h u5_217 hv
  have u7_39 : T {1, 2, 5} := by
    by_contra hv
    exact c581 h u5_217 hv
  have u8_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11483 h hv u1_37 u7_39 u6_41
  have u9_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1113 h a159 hv
  have u10_26 : T {0, 4, 9} := by
    by_contra hv
    exact c380 h a159 hv
  have u11_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u12_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1434 h hv n96
  have u13_16 : T {0, 3, 4} := by
    by_contra hv
    exact c15242 h u5_217 hv n119
  have u14_32 : T {0, 6, 8} := by
    by_contra hv
    exact c15360 h u5_217 hv n96 n119
  have u15_106 : T {4, 6, 8} := by
    by_contra hv
    exact c15364 h u5_217 n96 hv n119
  have u16_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c15273 h u5_217 u13_16 hv u10_26
  have u17_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c15257 h u5_217 u14_32 hv
  have u18_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1813 h u0_121 u15_106 hv
  have u19_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12723 h hv u1_37 u15_106
  have u20_100 : T {3, 8, 9} := by
    by_contra hv
    exact c15250 h u5_217 u16_23 hv
  have u21_246 : Q {1, 4, 6, 8} := by
    by_contra hv
    exact c31307 h h0 hv u15_106 u12_301 u8_190
  have u22_51 : T {1, 4, 6} := by
    by_contra hv
    exact c763 h u21_246 hv
  have u23_60 : T {1, 6, 8} := by
    by_contra hv
    exact c894 h u21_246 hv
  have u24_281 : Q {2, 4, 6, 8} := by
    by_contra hv
    exact c1581 h u21_246 u8_190 hv u12_301 u4_317 u3_322 u2_324
  have u25_92 : ¬ T {3, 5, 7} := by
    intro hv
    exact c19309 h u21_246 u11_15 hv
  have u26_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7411 h hv u22_51 u20_100
  have u27_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9517 h hv u23_60 u9_75
  have u28_72 : T {2, 4, 6} := by
    by_contra hv
    exact c1078 h u24_281 hv
  have u29_28 : T {0, 5, 7} := by
    by_contra hv
    exact c19422 h u21_246 hv u25_92 u18_115
  have u30_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4471 h hv u28_72 u20_100
  have u31_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c19317 h u21_246 u29_28 hv
  have u32_49 : ¬ T {1, 3, 9} := by
    intro hv
    exact c24217 h u24_281 u29_28 hv
  have u33_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12270 h hv u32_49 u31_70 u17_90
  have u34_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12690 h hv u32_49 u31_70 u17_90
  have u35_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c415 h hv u30_140 u26_161 u27_176 u33_195 u34_198 u19_199
  exact c407 h u29_28 u30_140 u26_161 u27_176 u35_186 u33_195 u34_198 u19_199

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases086
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases086.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31309 (h : TenSystem T Q) :
    ¬ Q {0, 5, 6, 8} → ¬ Q {0, 6, 8, 9} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 3, 6, 8} → T {0, 6, 8} → False := by
  classical
  intro n196 n203 n165 n201 n190 n180 a32
  have u0_144 : Q {0, 1, 6, 8} := by
    by_contra hv
    exact c467 h a32 hv n165 n180 n190 n196 n201 n203
  exact c469 h u0_144 n165 n180 n190 n196 n201 n203

theorem c31310 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 4, 9} → ¬ T {3, 6, 8} → False := by
  classical
  intro a159 n96
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u3_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u4_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u5_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1440 h hv n96
  have u6_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c1428 h hv n96
  have u7_10 : T {0, 2, 4} := by
    by_contra hv
    exact c150 h a159 hv
  have u8_15 : T {0, 2, 9} := by
    by_contra hv
    exact c217 h a159 hv
  have u9_75 : T {2, 4, 9} := by
    by_contra hv
    exact c1113 h a159 hv
  have u10_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20025 h hv u4_9 u7_10 u8_15
  have u11_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20445 h hv u4_9 u7_10 u8_15
  have u12_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c31301 h hv a159
  have u13_217 : Q {1, 2, 5, 7} := by
    by_contra hv
    exact c31306 h h0 hv a159 n96
  have u14_39 : T {1, 2, 5} := by
    by_contra hv
    exact c581 h u13_217 hv
  have u15_41 : T {1, 2, 7} := by
    by_contra hv
    exact c609 h u13_217 hv
  have u16_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11483 h hv u0_37 u14_39 u15_41
  have u17_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13307 h hv u0_37 u14_39 u15_41
  have u18_119 : T {6, 8, 9} := by
    by_contra hv
    exact c31308 h h0 hv a159 n96
  have u19_242 : ¬ Q {1, 4, 5, 7} := by
    intro hv
    exact c18743 h hv u4_9 u18_119
  have u20_294 : Q {2, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 u17_203 hv u5_314 u18_119
  have u21_82 : T {2, 6, 9} := by
    by_contra hv
    exact c1230 h u20_294 hv
  have u22_85 : T {2, 8, 9} := by
    by_contra hv
    exact c1273 h u20_294 hv
  have u23_259 : Q {1, 6, 8, 9} := by
    by_contra hv
    exact c1778 h u20_294 u17_203 hv u5_314 u3_324 u2_328 u1_330
  have u24_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4521 h hv u9_75 u21_82 u22_85
  have u25_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c21143 h u23_259 u4_9 u7_10 hv
  have u26_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c21145 h u23_259 u4_9 u7_10 hv
  have u27_255 : Q {1, 5, 7, 9} := by
    by_contra hv
    exact c831 h u13_217 u24_140 u12_232 u19_242 u10_251 u11_254 hv
  have u28_88 : T {3, 4, 7} := by
    by_contra hv
    exact c21126 h u23_259 u25_11 hv
  have u29_86 : T {3, 4, 5} := by
    by_contra hv
    exact c21128 h u23_259 u26_13 hv
  have u30_58 : T {1, 5, 9} := by
    by_contra hv
    exact c868 h u27_255 hv
  have u31_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c20563 h u27_255 u4_9 hv
  have u32_32 : T {0, 6, 8} := by
    by_contra hv
    exact c20698 h u27_255 hv n96 u31_106
  have u33_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c20581 h u27_255 u32_32 hv
  have u34_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7979 h hv u30_58 u28_88
  have u35_44 : ¬ T {1, 3, 4} := by
    intro hv
    exact c26121 h u20_294 hv u29_86 u28_88
  have u36_90 : ¬ T {3, 4, 9} := by
    intro hv
    exact c15257 h u13_217 u32_32 hv
  have u37_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12396 h hv u35_44 u33_65 u36_90
  have u38_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13096 h hv u35_44 u33_65 u36_90
  exact c31309 h u37_196 u17_203 u34_165 u38_201 u16_190 u6_180 u32_32

theorem c31315 (h : TenSystem T Q) :
    ¬ Q {1, 3, 7, 8} → T {1, 3, 7} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 2, 3, 7} → False := by
  classical
  intro n238 a47 n239 n228 n232 n235 n208
  have u0_131 : Q {0, 1, 3, 7} := by
    by_contra hv
    exact c692 h a47 hv n208 n228 n232 n235 n238 n239
  exact c694 h u0_131 n208 n228 n232 n235 n238 n239

theorem c31320 (h : TenSystem T Q) :
    ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 5, 9} → T {1, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 3, 4, 5} → False := by
  classical
  intro n231 n232 n234 a45 n206 n233 n226
  have u0_129 : Q {0, 1, 3, 5} := by
    by_contra hv
    exact c662 h a45 hv n206 n226 n231 n232 n233 n234
  exact c664 h u0_129 n206 n226 n231 n232 n233 n234

theorem c31322 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 4, 7, 9} → T {4, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → False := by
  classical
  intro n193 a109 n249 n304
  have u0_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u3_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c1628 h hv n193 n249 n304 u2_320 u1_323 u0_325
  exact c1622 h a109 n193 n249 u3_284 n304 u2_320 u1_323 u0_325

theorem c31327 (h : TenSystem T Q) :
    ¬ Q {3, 6, 8, 9} → ¬ Q {0, 3, 6, 8} → ¬ Q {3, 6, 7, 8} → T {3, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {1, 3, 6, 8} → False := by
  classical
  intro n314 n180 n312 a96 n271 n307 n236
  have u0_301 : Q {3, 4, 6, 8} := by
    by_contra hv
    exact c1427 h a96 n180 n236 n271 hv n307 n312 n314
  exact c1435 h u0_301 n180 n236 n271 n307 n312 n314

theorem c31330 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → Q {0, 4, 7, 9} → ¬ T {5, 7, 9} → False := by
  classical
  intro a271 a193 n115
  have u0_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1623 h a193 hv
  have u1_35 : T {0, 7, 9} := by
    by_contra hv
    exact c519 h a193 hv
  have u2_26 : T {0, 4, 9} := by
    by_contra hv
    exact c388 h a193 hv
  have u3_24 : T {0, 4, 7} := by
    by_contra hv
    exact c360 h a193 hv
  have u4_3 : T {0, 1, 4} := by
    by_contra hv
    exact c22802 h a271 hv n115
  have u5_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c22805 h a271 hv u0_109
  have u6_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c22831 h a271 u4_3 hv u3_24
  have u7_30 : T {0, 5, 9} := by
    by_contra hv
    exact c22840 h a271 u5_4 u6_22 hv
  exact c22861 h a271 u2_26 u7_30 u1_35

theorem c31335 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {0, 5, 7, 9} → False := by
  classical
  intro a115 n310 n290 n199
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u3_255 : Q {1, 5, 7, 9} := by
    by_contra hv
    exact c1712 h a115 n199 hv n290 n310 u0_320 u1_327 u2_329
  exact c1716 h u3_255 n199 n290 n310 u0_320 u1_327 u2_329

theorem c31342 (h : TenSystem T Q) :
    ¬ Q {2, 5, 6, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {2, 5, 7, 9} → T {2, 5, 9} → ¬ Q {2, 4, 5, 9} → False := by
  classical
  intro n288 n269 n291 n163 n290 a79 n279
  have u0_219 : Q {1, 2, 5, 9} := by
    by_contra hv
    exact c1172 h a79 n163 hv n269 n279 n288 n290 n291
  exact c1176 h u0_219 n163 n269 n279 n288 n290 n291

theorem c31353 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {2, 5, 8, 9} → False := by
  classical
  intro a116 n200 n311 n291
  have u0_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u3_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c1727 h a116 n200 hv n291 n311 u0_321 u1_328 u2_329
  exact c1731 h u3_256 n200 n291 n311 u0_321 u1_328 u2_329

theorem c31365 (h : TenSystem T Q) :
    ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 3, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 4, 6} → T {1, 2, 6} → False := by
  classical
  intro n222 n220 n207 n124 n221 n212 a40
  have u0_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c595 h hv n124 n207 n212 n220 n221 n222
  exact c587 h a40 n124 n207 n212 u0_216 n220 n221 n222

private theorem c31370 (h : TenSystem T Q) :
    ¬ Q {0, 3, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 4, 7, 8} → T {0, 7, 8} → ¬ Q {0, 7, 8, 9} → ¬ Q {0, 1, 7, 8} → ¬ Q {0, 6, 7, 8} → False := by
  classical
  intro n182 n198 n192 a34 n204 n146 n201
  have u0_167 : Q {0, 2, 7, 8} := by
    by_contra hv
    exact c497 h a34 n146 hv n182 n192 n198 n201 n204
  exact c501 h u0_167 n146 n182 n192 n198 n201 n204

theorem c31373 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 7, 8, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 4, 7, 8} → T {0, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 1, 7, 8} → False := by
  classical
  intro n204 n198 n192 a34 n201 n146
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u2_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u3_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u4_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u5_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u6_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u7_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u8_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u9_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u10_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u11_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u12_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u13_182 : Q {0, 3, 7, 8} := by
    by_contra hv
    exact c31370 h hv n198 n192 a34 n204 n146 n201
  have u14_19 : T {0, 3, 7} := by
    by_contra hv
    exact c283 h u13_182 hv
  have u15_20 : T {0, 3, 8} := by
    by_contra hv
    exact c298 h u13_182 hv
  have u16_167 : Q {0, 2, 7, 8} := by
    by_contra hv
    exact c503 h u13_182 n146 hv n192 n198 n201 n204
  have u17_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c19055 h hv u11_9 u14_19 u15_20
  have u18_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23531 h hv u12_2 u14_19 u15_20
  have u19_279 : ¬ Q {2, 4, 5, 9} := by
    intro hv
    exact c23955 h hv u12_2 u14_19 u15_20
  have u20_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24375 h hv u12_2 u14_19 u15_20
  have u21_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c25215 h hv u12_2 u14_19 u15_20
  have u22_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c19475 h hv u11_9 u14_19 u15_20
  have u23_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20315 h hv u11_9 u14_19 u15_20
  have u24_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18631 h hv u11_9 u14_19 u15_20
  have u25_13 : T {0, 2, 7} := by
    by_contra hv
    exact c193 h u16_167 hv
  have u26_14 : T {0, 2, 8} := by
    by_contra hv
    exact c208 h u16_167 hv
  have u27_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26755 h hv u10_1 u25_13 u26_14
  have u28_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26331 h hv u10_1 u25_13 u26_14
  have u29_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27175 h hv u10_1 u25_13 u26_14
  have u30_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c28015 h hv u10_1 u25_13 u26_14
  have u31_188 : ¬ Q {0, 4, 5, 9} := by
    intro hv
    exact c1549 h hv u17_244 u19_279 u27_299 u1_318 u6_320 u7_321
  have u32_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c1504 h hv u24_241 u18_276 u28_296 u8_316 u9_317 u1_318
  have u33_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c1594 h hv u22_247 u20_282 u29_302 u1_318 u4_323 u5_324
  have u34_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c1684 h hv u23_253 u21_288 u30_308 u1_318 u2_327 u3_328
  have u35_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1547 h hv u31_188 u17_244 u19_279 u27_299 u1_318 u6_320 u7_321
  have u36_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c31261 h h0 u32_185 u24_241 hv u18_276
  have u37_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1592 h hv u33_191 u22_247 u20_282 u29_302 u1_318 u4_323 u5_324
  have u38_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c1682 h hv u34_197 u23_253 u21_288 u30_308 u1_318 u2_327 u3_328
  have u39_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1808 h u0_121 u35_104 hv
  have u40_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1912 h u0_121 u37_107 u38_113 hv
  have u41_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1834 h u0_121 u36_101 hv u37_107
  exact c1907 h u0_121 u41_106 u39_117 u40_119

theorem c31376 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 6, 9} → T {5, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {2, 5, 6, 9} → False := by
  classical
  intro n197 a113 n253 n288
  have u0_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u1_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u3_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c1690 h hv n197 n253 n288 u2_318 u1_327 u0_328
  exact c1682 h a113 n197 n253 n288 u3_308 u2_318 u1_327 u0_328

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases087
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases087.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31377 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → ¬ Q {0, 2, 5, 6} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 1, 5, 6} → Q {1, 2, 3, 9} → T {5, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {1, 2, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a112 n160 n196 n139 a210 a113 n253 n288 n216 a120
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := h0
  have u3_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u4_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u5_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u6_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1817 h u2_121 hv a113
  have u7_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18603 h hv u1_9 a120
  have u8_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23503 h hv u0_2 a120
  have u9_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u2_121 hv a112
  have u10_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1869 h u2_121 hv a112 a113
  have u11_24 : ¬ T {0, 4, 7} := by
    intro hv
    exact c14267 h a210 hv a112
  have u12_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22198 h hv u11_24 u6_108 u9_109
  have u13_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17298 h hv u11_24 u6_108 u9_109
  have u14_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c1655 h hv u10_111
  have u15_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c1657 h hv u10_111
  have u16_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c824 h hv n139 n216 u13_231 u7_241 u14_251 n253
  have u17_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c1139 h hv n160 n216 u12_266 u8_276 u15_286 n288
  have u18_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1675 h hv n196 u16_252 u17_287 u5_317 u4_326 u3_328
  exact c1667 h a112 n196 u16_252 u17_287 u18_307 u5_317 u4_326 u3_328

theorem c31378 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 5, 6, 7} → T {5, 6, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {0, 5, 6, 7} → False := by
  classical
  intro n286 a111 n251 n195
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u3_306 : Q {3, 5, 6, 7} := by
    by_contra hv
    exact c1652 h a111 n195 n251 n286 hv u0_316 u1_326 u2_327
  exact c1660 h u3_306 n195 n251 n286 u0_316 u1_326 u2_327

theorem c31390 (h : TenSystem T Q) :
    ¬ Q {1, 2, 6, 9} → T {1, 2, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 5, 9} → False := by
  classical
  intro n222 a43 n225 n224 n215 n210 n219
  have u0_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c632 h a43 hv n210 n215 n219 n222 n224 n225
  exact c634 h u0_127 n210 n215 n219 n222 n224 n225

theorem c31392 (h : TenSystem T Q) :
    ¬ Q {1, 3, 6, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 5, 9} → T {1, 3, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 3, 7, 9} → False := by
  classical
  intro n237 n210 n230 n234 a49 n240 n239
  have u0_133 : Q {0, 1, 3, 9} := by
    by_contra hv
    exact c722 h a49 hv n210 n230 n234 n237 n239 n240
  exact c724 h u0_133 n210 n230 n234 n237 n239 n240

private theorem c31396 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {7, 8, 9} → T {5, 6, 9} → Q {1, 3, 7, 9} → Q {1, 3, 5, 9} → False := by
  classical
  intro a120 a113 a239 a234
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1817 h u0_121 hv a113
  have u2_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17624 h a234 hv u1_108
  have u3_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c18327 h a239 u2_12 hv
  have u4_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u0_121 u3_103 hv
  have u5_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1911 h u0_121 hv a113 u4_118
  have u6_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1814 h u0_121 u5_107 hv
  have u7_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c1803 h u0_121 hv a120
  have u8_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1925 h u0_121 u6_114 hv a120
  have u9_14 : T {0, 2, 8} := by
    by_contra hv
    exact c18328 h a239 hv u7_101
  have u10_10 : T {0, 2, 4} := by
    by_contra hv
    exact c17622 h a234 hv u8_117
  exact c17645 h a234 u10_10 u2_12 u9_14

private theorem c31397 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 9} → Q {1, 3, 7, 9} → Q {1, 3, 5, 9} → False := by
  classical
  intro a113 a239 a234
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1817 h u0_121 hv a113
  have u2_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17624 h a234 hv u1_108
  have u3_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c18327 h a239 u2_12 hv
  have u4_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1846 h u0_121 u3_103 hv u1_108
  have u5_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c31396 h h0 hv a113 a239 a234
  have u6_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u0_121 hv u5_120
  have u7_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1831 h u0_121 u6_101 hv u4_106
  have u8_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c18329 h a239 hv u6_101
  exact c17628 h a234 u8_14 u7_105

theorem c31398 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 7, 9} → Q {1, 3, 5, 9} → False := by
  classical
  intro a239 a234
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h a234 hv
  have u5_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h a239 hv
  have u6_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13315 h hv u0_37 u4_45 u5_47
  have u7_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26087 h hv u1_2 u4_45 u5_47
  have u8_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c31397 h h0 hv a239 a234
  have u9_108 : T {4, 7, 8} := by
    by_contra hv
    exact c1816 h u2_121 hv u8_113
  have u10_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17625 h a234 hv u9_108
  have u11_103 : T {4, 5, 8} := by
    by_contra hv
    exact c18326 h a239 u10_12 hv
  have u12_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u2_121 u11_103 hv
  have u13_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1847 h u2_121 u11_103 hv u9_108
  have u14_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1916 h u2_121 u8_113 u12_118 hv
  have u15_11 : T {0, 2, 5} := by
    by_contra hv
    exact c18324 h a239 hv u13_106
  have u16_13 : T {0, 2, 7} := by
    by_contra hv
    exact c17626 h a234 hv u13_106
  have u17_314 : Q {3, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 u6_203 u7_294 hv u14_119
  exact c28855 h u17_314 u3_1 u15_11 u16_13

private theorem c31399 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 8} → ¬ T {4, 6, 8} → T {4, 7, 8} → Q {0, 1, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 6, 8} → Q {1, 3, 5, 9} → False := by
  classical
  intro a103 n106 a108 a133 n192 n190 a234
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_58 : T {1, 5, 9} := by
    by_contra hv
    exact c862 h a234 hv
  have u2_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1400 h a234 hv
  have u3_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1812 h u0_121 n106 hv
  have u4_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7093 h hv u1_58 u2_94 u3_115
  have u5_77 : T {2, 5, 7} := by
    by_contra hv
    exact c3492 h a133 hv n106
  have u6_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1851 h u0_121 a103 a108 hv
  have u7_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c3569 h a133 hv a103 a108
  have u8_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c1638 h hv u6_110
  have u9_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u0_121 u6_110 hv
  have u10_25 : T {0, 4, 8} := by
    by_contra hv
    exact c17730 h a234 hv u7_74 n106
  have u11_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4147 h hv u5_77 u9_111 u3_115
  have u12_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9189 h hv u5_77 u9_111 u3_115
  have u13_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c370 h hv u11_137 u4_158 u12_173 n190 n192 u8_194
  exact c362 h u10_25 u11_137 u4_158 u12_173 u13_187 n190 n192 u8_194

private theorem c31400 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → T {4, 7, 8} → Q {0, 1, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 6, 8} → Q {1, 3, 5, 9} → False := by
  classical
  intro n106 a108 a133 n192 n190 a234
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u3_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u4_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h a234 hv
  have u5_13 : T {0, 2, 7} := by
    by_contra hv
    exact c17626 h a234 hv n106
  have u6_77 : T {2, 5, 7} := by
    by_contra hv
    exact c3492 h a133 hv n106
  have u7_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31399 h h0 hv n106 a108 a133 n192 n190 a234
  have u8_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1848 h u0_121 u7_103 n106 hv
  have u9_80 : T {2, 6, 7} := by
    by_contra hv
    exact c3496 h a133 hv u7_103
  have u10_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12031 h hv u4_45 u9_80
  have u11_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19951 h hv u5_13 u6_77 u9_80
  have u12_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27675 h hv u5_13 u6_77 u9_80
  have u13_285 : ¬ Q {2, 4, 8, 9} := by
    intro hv
    exact c1643 h hv u10_194 u11_250 u12_305 u3_321 u2_324 u1_325
  exact c1637 h u8_110 u10_194 u11_250 u13_285 u12_305 u3_321 u2_324 u1_325

theorem c31401 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → Q {0, 1, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 4, 6, 7} → ¬ Q {0, 4, 6, 8} → Q {1, 3, 5, 9} → False := by
  classical
  intro a108 a133 n192 n292 n280 n190 a234
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17625 h a234 hv a108
  have u2_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c3491 h a133 hv a108
  have u3_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c176 h hv u1_12
  have u4_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c1136 h hv u2_76
  have u5_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31400 h h0 hv a108 a133 n192 n190 a234
  have u6_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1847 h u0_121 hv u5_106 a108
  have u7_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1853 h u0_121 u5_106 a108 hv
  have u8_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c17735 h a234 hv u5_106 a108
  have u9_80 : T {2, 6, 7} := by
    by_contra hv
    exact c3496 h a133 hv u6_103
  have u10_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15766 h hv u8_25 u6_103 u7_110
  have u11_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22766 h hv u8_25 u6_103 u7_110
  have u12_293 : ¬ Q {2, 6, 7, 9} := by
    intro hv
    exact c1201 h hv u3_164 u10_220 u11_270 n280 u4_286 n292
  exact c1187 h u9_80 u3_164 u10_220 u11_270 n280 u4_286 n292 u12_293

theorem c31402 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 8, 9} → T {4, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {0, 4, 8, 9} → False := by
  classical
  intro n250 a110 n305 n194
  have u0_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u1_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u3_285 : Q {2, 4, 8, 9} := by
    by_contra hv
    exact c1637 h a110 n194 n250 hv n305 u0_321 u1_324 u2_325
  exact c1643 h u3_285 n194 n250 n305 u0_321 u1_324 u2_325

private theorem c31403 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → T {0, 2, 6} → ¬ T {4, 7, 8} → Q {0, 1, 3, 9} → T {1, 3, 5} → False := by
  classical
  intro n103 a12 n108 a133 a45
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_76 : T {2, 5, 6} := by
    by_contra hv
    exact c3490 h a133 hv n108
  have u2_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1850 h u0_121 n103 n108 hv
  have u3_80 : T {2, 6, 7} := by
    by_contra hv
    exact c3496 h a133 hv n103
  have u4_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27667 h hv a12 u1_76 u3_80
  have u5_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19943 h hv a12 u1_76 u3_80
  have u6_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12031 h hv a45 u3_80
  exact c31402 h h0 u5_250 u2_110 u4_305 u6_194

theorem c31404 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 8} → ¬ T {4, 7, 8} → Q {0, 1, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 6, 8} → Q {1, 3, 5, 9} → False := by
  classical
  intro a106 n108 a133 n192 n190 a234
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h a234 hv
  have u2_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17624 h a234 hv n108
  have u3_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31403 h h0 hv u2_12 n108 a133 u1_45
  have u4_58 : T {1, 5, 9} := by
    by_contra hv
    exact c862 h a234 hv
  have u5_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1400 h a234 hv
  have u6_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1816 h u0_121 n108 hv
  have u7_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7091 h hv u4_58 u5_94 u6_113
  have u8_76 : T {2, 5, 6} := by
    by_contra hv
    exact c3490 h a133 hv n108
  have u9_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1849 h u0_121 u3_103 a106 hv
  have u10_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c3567 h a133 hv u3_103 a106
  have u11_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c1638 h hv u9_110
  have u12_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u0_121 u9_110 hv
  have u13_25 : T {0, 4, 8} := by
    by_contra hv
    exact c17732 h a234 hv u10_74 n108
  have u14_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4139 h hv u8_76 u12_111 u6_113
  have u15_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9181 h hv u8_76 u12_111 u6_113
  have u16_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c370 h hv u14_137 u7_158 u15_173 n190 n192 u11_194
  exact c362 h u13_25 u14_137 u7_158 u15_173 u16_187 n190 n192 u11_194

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases088
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases088.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31405 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a234 n237 n230 n240 a49 n210
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u5_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u6_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u7_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u8_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h a234 hv
  have u9_58 : T {1, 5, 9} := by
    by_contra hv
    exact c862 h a234 hv
  have u10_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1400 h a234 hv
  have u11_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11493 h hv u1_37 u8_45 a49
  have u12_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24125 h hv u0_2 u8_45 a49
  have u13_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24265 h hv u0_2 u8_45 a49
  have u14_292 : ¬ Q {2, 6, 7, 8} := by
    intro hv
    exact c25807 h hv u0_2 u8_45 a49
  have u15_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c24545 h hv u0_2 u8_45 a49
  have u16_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11773 h hv u1_37 u8_45 a49
  have u17_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c31398 h h0 hv a234
  have u18_133 : Q {0, 1, 3, 9} := by
    by_contra hv
    exact c730 h a234 hv n210 n230 n237 u17_239 n240
  have u19_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c31401 h h0 hv u18_133 u16_192 u14_292 u12_280 u11_190 a234
  have u20_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1816 h u2_121 u19_108 hv
  have u21_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17624 h a234 hv u19_108
  have u22_76 : T {2, 5, 6} := by
    by_contra hv
    exact c3490 h u18_133 hv u19_108
  have u23_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7091 h hv u9_58 u10_94 u20_113
  have u24_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31404 h h0 hv u19_108 u18_133 u16_192 u11_190 a234
  have u25_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1812 h u2_121 u24_106 hv
  have u26_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1852 h u2_121 u24_106 u19_108 hv
  have u27_13 : T {0, 2, 7} := by
    by_contra hv
    exact c17626 h a234 hv u24_106
  have u28_77 : T {2, 5, 7} := by
    by_contra hv
    exact c3492 h u18_133 hv u24_106
  have u29_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21937 h hv u9_58 u20_113 u25_115
  have u30_214 : ¬ Q {1, 2, 4, 8} := by
    intro hv
    exact c14937 h hv u10_94 u20_113 u25_115
  have u31_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27595 h hv u3_1 u21_12 u27_13
  have u32_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19887 h hv u4_9 u21_12 u27_13
  have u33_71 : ¬ T {2, 4, 5} := by
    intro hv
    exact c3511 h u18_133 hv u22_76 u28_77
  have u34_194 : Q {0, 4, 8, 9} := by
    by_contra hv
    exact c31402 h h0 u32_250 u26_110 u31_305 hv
  have u35_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c1063 h hv u33_71
  have u36_285 : Q {2, 4, 8, 9} := by
    by_contra hv
    exact c1639 h u34_194 u32_250 hv u31_305 u7_321 u6_324 u5_325
  exact c1111 h u36_285 u23_158 u30_214 u29_264 u35_278 u13_281 u15_283

private theorem c31406 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 8, 9} → ¬ T {0, 5, 6} → Q {1, 3, 7, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a194 n27 a239 n210
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h a239 hv
  have u3_36 : T {0, 8, 9} := by
    by_contra hv
    exact c534 h a194 hv
  have u4_45 : ¬ T {1, 3, 5} := by
    intro hv
    exact c12053 h a194 u0_37 hv u2_47
  have u5_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c12055 h a194 u0_37 hv u2_47
  have u6_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c12035 h a194 u2_47 hv
  have u7_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c665 h hv u4_45
  have u8_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c680 h hv u5_46
  have u9_101 : T {4, 5, 6} := by
    by_contra hv
    exact c18438 h a239 n27 u6_76 hv
  have u10_112 : T {5, 6, 8} := by
    by_contra hv
    exact c18440 h a239 n27 u6_76 hv
  have u11_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1803 h u1_121 u9_101 hv
  have u12_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14001 h hv u3_36 u9_101
  have u13_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u1_121 hv u10_112
  have u14_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13562 h hv n27 u11_120
  have u15_209 : Q {1, 2, 3, 8} := by
    by_contra hv
    exact c544 h u1_121 u14_205 u7_206 u8_207 u12_208 hv n210
  exact c14130 h u15_209 n27 u13_109

private theorem c31407 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 5, 6} → ¬ Q {0, 4, 8, 9} → ¬ T {0, 5, 6} → T {4, 8, 9} → False := by
  classical
  intro n76 n194 n27 a110
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u0_121 a110 hv
  have u2_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27682 h hv n27 n76 u1_111
  have u3_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19980 h hv n27 n76 u1_111
  exact c31402 h h0 u3_250 a110 u2_305 n194

private theorem c31408 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ Q {1, 3, 5, 6} → ¬ Q {0, 1, 5, 6} → ¬ T {0, 5, 6} → ¬ Q {1, 5, 6, 7} → ¬ T {5, 6, 7} → T {0, 3, 9} → T {3, 7, 9} → False := by
  classical
  intro a305 n231 n139 n27 n251 n111 a21 a99
  have u0_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1350 h a305 hv
  have u1_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1494 h a305 hv
  have u2_55 : T {1, 5, 6} := by
    by_contra hv
    exact c27680 h a305 n27 hv n111
  have u3_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15187 h hv a21 u0_90 a99
  have u4_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20255 h hv a21 u0_90 a99
  have u5_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18715 h hv a21 a99 u1_100
  have u6_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c826 h hv n139 u3_216 n231 u5_241 n251 u4_252
  exact c812 h u2_55 n139 u3_216 n231 u5_241 n251 u4_252 u6_253

private theorem c31409 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 5, 6} → ¬ Q {0, 4, 8, 9} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 3, 5, 6} → ¬ T {0, 5, 6} → T {4, 8, 9} → T {0, 3, 9} → T {0, 1, 9} → T {3, 7, 9} → T {1, 7, 9} → False := by
  classical
  intro n231 n194 n139 n175 n27 a110 a21 a8 a99 a63
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u3_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c20003 h hv u2_9 a110
  have u4_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c27703 h hv u1_1 a110
  have u5_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u0_121 a110 hv
  have u6_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c31408 h hv n231 n139 n27 u3_251 u5_111 a21 a99
  have u7_250 : Q {1, 4, 8, 9} := by
    by_contra hv
    exact c31402 h h0 hv a110 u6_305 n194
  have u8_54 : T {1, 4, 9} := by
    by_contra hv
    exact c810 h u7_250 hv
  have u9_64 : T {1, 8, 9} := by
    by_contra hv
    exact c954 h u7_250 hv
  have u10_91 : T {3, 5, 6} := by
    by_contra hv
    exact c19982 h u7_250 n27 hv u5_111
  have u11_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22193 h hv u8_54 a63 u9_64
  have u12_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27931 h hv a8 u8_54 a63
  have u13_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26391 h hv a8 a63 u9_64
  have u14_308 : ¬ Q {3, 5, 6, 9} := by
    intro hv
    exact c1366 h hv n175 n231 u11_266 u13_296 u4_306 u12_307
  exact c1352 h u10_91 n175 n231 u11_266 u13_296 u4_306 u12_307 u14_308

theorem c31410 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 8, 9} → Q {0, 1, 3, 9} → Q {1, 3, 7, 9} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a110 a133 a239 a49 n210
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_21 : T {0, 3, 9} := by
    by_contra hv
    exact c303 h a133 hv
  have u3_8 : T {0, 1, 9} := by
    by_contra hv
    exact c110 h a133 hv
  have u4_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1475 h a239 hv
  have u5_63 : T {1, 7, 9} := by
    by_contra hv
    exact c937 h a239 hv
  have u6_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u0_121 a110 hv
  have u7_74 : T {2, 4, 8} := by
    by_contra hv
    exact c3488 h a133 hv u6_111
  have u8_27 : ¬ T {0, 5, 6} := by
    intro hv
    exact c18337 h a239 hv u7_74
  have u9_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9379 h hv u5_63 u7_74
  have u10_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c4333 h hv u7_74 u4_99
  have u11_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c31406 h h0 hv u8_27 a239 n210
  have u12_76 : T {2, 5, 6} := by
    by_contra hv
    exact c31407 h h0 hv u11_194 u8_27 a110
  have u13_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11755 h hv a49 u12_76
  have u14_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c3491 h a133 u12_76 hv
  have u15_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1816 h u0_121 u14_108 hv
  have u16_231 : Q {1, 3, 5, 6} := by
    by_contra hv
    exact c31409 h h0 hv u11_194 u10_139 u9_175 u8_27 a110 u2_21 u3_8 u4_99 u5_63
  have u17_45 : T {1, 3, 5} := by
    by_contra hv
    exact c669 h u16_231 hv
  have u18_46 : T {1, 3, 6} := by
    by_contra hv
    exact c684 h u16_231 hv
  have u19_55 : T {1, 5, 6} := by
    by_contra hv
    exact c817 h u16_231 hv
  have u20_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1355 h u16_231 hv
  have u21_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c17205 h u16_231 hv a110
  have u22_35 : ¬ T {0, 7, 9} := by
    intro hv
    exact c17219 h u16_231 hv u7_74
  have u23_24 : T {0, 4, 7} := by
    by_contra hv
    exact c17240 h u16_231 u21_13 hv u22_35
  have u24_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11353 h hv u1_37 u17_45 a49
  have u25_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c10933 h hv u1_37 u18_46 a49
  have u26_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11911 h hv u1_37 u17_45 u18_46
  have u27_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6865 h hv u17_45 u18_46 a49
  have u28_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9037 h hv u19_55 u12_76 u15_113
  have u29_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c3997 h hv u12_76 u20_91 u15_113
  exact c347 h u23_24 u29_136 u27_157 u28_172 u25_186 u24_189 u13_192 u26_193

theorem c31412 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 5, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 1, 5, 6} → T {0, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 5, 6, 8} → Q {0, 1, 3, 9} → False := by
  classical
  intro n76 n175 n139 a27 n185 n196 a133
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c1128 h hv n76
  have u2_108 : T {4, 7, 8} := by
    by_contra hv
    exact c3490 h a133 n76 hv
  have u3_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12443 h hv u0_37 u2_108
  have u4_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c402 h hv n139 u1_160 n175 n185 n196 u3_197
  exact c392 h a27 n139 u1_160 n175 n185 u4_195 n196 u3_197

theorem c31419 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 5, 6} → ¬ T {4, 8, 9} → T {0, 1, 9} → ¬ Q {2, 4, 6, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {0, 4, 6, 8} → False := by
  classical
  intro a139 n110 a8 n281 n187 n278 n190
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u4_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u5_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u6_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u7_4 : T {0, 1, 5} := by
    by_contra hv
    exact c54 h a139 hv
  have u8_5 : T {0, 1, 6} := by
    by_contra hv
    exact c69 h a139 hv
  have u9_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27025 h hv u0_1 u7_4 a8
  have u10_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26605 h hv u0_1 u8_5 a8
  have u11_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c1581 h hv n190 n281 u9_301 u5_317 u2_322 u1_324
  have u12_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c1536 h hv n187 n278 u10_298 u5_317 u4_319 u3_321
  have u13_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31307 h h0 u11_246 hv u9_301 n190
  have u14_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1532 h hv n187 u12_243 n278 u10_298 u5_317 u4_319 u3_321
  exact c1848 h u6_121 u14_103 u13_106 n110

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases089
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases089.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31420 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → ¬ Q {0, 2, 4, 8} → T {5, 6, 7} → ¬ Q {0, 4, 8, 9} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 6, 8} → Q {0, 1, 3, 9} → Q {1, 3, 7, 9} → False := by
  classical
  intro n103 n158 a111 n194 n187 n190 a133 a239
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c3489 h a133 hv a111
  have u2_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u0_121 n103 hv
  have u3_80 : T {2, 6, 7} := by
    by_contra hv
    exact c3496 h a133 hv n103
  have u4_25 : T {0, 4, 8} := by
    by_contra hv
    exact c18430 h a239 hv u1_74 n103
  have u5_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9205 h hv u3_80 a111 u2_118
  have u6_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4163 h hv u3_80 a111 u2_118
  have u7_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c374 h hv u6_137 n158 u5_173 n187 n190 n194
  exact c362 h u4_25 u6_137 n158 u5_173 n187 n190 u7_192 n194

theorem c31421 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 5, 8} → T {4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {2, 4, 5, 8} → False := by
  classical
  intro n243 a103 n187 n278
  have u0_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u1_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u2_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u3_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1540 h hv n187 n243 n278 u2_317 u1_319 u0_321
  exact c1532 h a103 n187 n243 n278 u3_298 u2_317 u1_319 u0_321

private theorem c31422 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 2, 3, 9} → T {1, 3, 9} → ¬ Q {1, 3, 8, 9} → False := by
  classical
  intro n234 n237 n230 n210 a49 n240
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u6_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u7_239 : Q {1, 3, 7, 9} := by
    by_contra hv
    exact c31392 h n237 n210 n230 n234 a49 n240 hv
  have u8_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h u7_239 hv
  have u9_133 : Q {0, 1, 3, 9} := by
    by_contra hv
    exact c734 h u7_239 hv n210 n230 n234 n237 n240
  have u10_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11495 h hv u6_37 u8_47 a49
  have u11_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12335 h hv u6_37 u8_47 a49
  have u12_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c23847 h hv u5_2 u8_47 a49
  have u13_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11075 h hv u6_37 u8_47 a49
  have u14_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24267 h hv u5_2 u8_47 a49
  have u15_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25107 h hv u5_2 u8_47 a49
  have u16_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10793 h hv u6_37 u8_47 a49
  have u17_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23565 h hv u5_2 u8_47 a49
  have u18_8 : T {0, 1, 9} := by
    by_contra hv
    exact c110 h u9_133 hv
  have u19_21 : T {0, 3, 9} := by
    by_contra hv
    exact c303 h u9_133 hv
  have u20_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c31410 h h0 hv u9_133 u7_239 a49 n210
  have u21_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c1638 h hv u20_110
  have u22_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u4_121 u20_110 hv
  have u23_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c6989 h hv a49 u22_111
  have u24_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c3489 h u9_133 hv u22_111
  have u25_27 : T {0, 5, 6} := by
    by_contra hv
    exact c18336 h u7_239 hv u24_74
  have u26_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c31419 h h0 hv u20_110 u18_8 u14_281 u13_187 u12_278 u10_190
  have u27_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31420 h h0 hv u23_158 u22_111 u21_194 u13_187 u10_190 u9_133 u7_239
  have u28_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c18327 h u7_239 hv u27_103
  have u29_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c3497 h u9_133 hv u27_103
  have u30_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c174 h hv u28_12
  have u31_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c1196 h hv u29_80
  have u32_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c31421 h h0 hv u27_103 u13_187 u12_278
  have u33_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c18915 h u32_243 u0_9 hv u19_21
  have u34_82 : T {2, 6, 9} := by
    by_contra hv
    exact c18954 h u32_243 u28_12 u29_80 hv
  have u35_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1536 h u32_243 u13_187 u12_278 hv u1_317 u2_319 u3_321
  have u36_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c18913 h u32_243 u0_9 hv u19_21
  have u37_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15104 h hv u33_19 u20_110
  have u38_6 : ¬ T {0, 1, 7} := by
    intro hv
    exact c26587 h u35_298 hv u34_82
  have u39_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c264 h hv u36_18
  have u40_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c22104 h hv u38_6 u20_110
  have u41_76 : T {2, 5, 6} := by
    by_contra hv
    exact c31412 h h0 hv u39_175 u26_139 u25_27 u16_185 u11_196 u9_133
  have u42_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c1141 h hv u30_160 u37_216 u40_266 u17_276 u31_286 u15_287
  exact c1127 h u41_76 u30_160 u37_216 u40_266 u17_276 u31_286 u15_287 u42_288

theorem c31423 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 8, 9} → T {1, 3, 9} → False := by
  classical
  intro n237 n230 n210 n240 a49
  have u0_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c31405 h h0 hv n237 n230 n240 a49 n210
  exact c31422 h h0 u0_234 n237 n230 n210 a49 n240

private theorem c31425 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → Q {1, 3, 7, 9} → Q {1, 3, 6, 9} → False := by
  classical
  intro n103 a239 a237
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u3_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u4_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u5_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u6_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u7_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u8_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u9_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h a239 hv
  have u10_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12055 h hv u1_37 u8_46 u9_47
  have u11_188 : ¬ Q {0, 4, 5, 9} := by
    intro hv
    exact c11211 h hv u1_37 u8_46 u9_47
  have u12_279 : ¬ Q {2, 4, 5, 9} := by
    intro hv
    exact c23983 h hv u0_2 u8_46 u9_47
  have u13_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u7_121 n103 hv
  have u14_12 : T {0, 2, 6} := by
    by_contra hv
    exact c18326 h a239 hv n103
  have u15_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18046 h a237 hv n103
  have u16_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27595 h hv u2_1 u14_12 u15_13
  have u17_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19887 h hv u3_9 u14_12 u15_13
  have u18_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26751 h hv u2_1 u14_12 u15_13
  have u19_244 : ¬ Q {1, 4, 5, 9} := by
    intro hv
    exact c19043 h hv u3_9 u14_12 u15_13
  have u20_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c31402 h h0 u17_250 hv u16_305 u10_194
  have u21_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1547 h hv u11_188 u19_244 u12_279 u18_299 u6_318 u5_320 u4_321
  have u22_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u7_121 u20_110 hv
  have u23_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1808 h u7_121 u21_104 hv
  exact c1901 h u7_121 u22_111 u23_117 u13_118

private theorem c31426 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 2, 5} → Q {1, 3, 7, 9} → Q {1, 3, 6, 9} → False := by
  classical
  intro n11 a239 a237
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31425 h h0 hv a239 a237
  have u2_108 : T {4, 7, 8} := by
    by_contra hv
    exact c18044 h a237 n11 hv
  have u3_106 : T {4, 6, 8} := by
    by_contra hv
    exact c18324 h a239 n11 hv
  exact c1847 h u0_121 u1_103 u3_106 u2_108

theorem c31427 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 7, 9} → Q {1, 3, 6, 9} → T {1, 3, 9} → False := by
  classical
  intro a239 a237 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u6_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u7_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12615 h hv u5_37 u6_46 a49
  have u8_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c24547 h hv u0_2 u6_46 a49
  have u9_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c23845 h hv u0_2 u6_46 a49
  have u10_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11073 h hv u5_37 u6_46 a49
  have u11_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c10933 h hv u5_37 u6_46 a49
  have u12_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1445 h a237 hv
  have u13_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h a239 hv
  have u14_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1475 h a239 hv
  have u15_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c24267 h hv u0_2 u13_47 a49
  have u16_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7009 h hv u6_46 u13_47 a49
  have u17_285 : ¬ Q {2, 4, 8, 9} := by
    intro hv
    exact c24827 h hv u0_2 u6_46 u13_47
  have u18_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31425 h h0 hv a239 a237
  have u19_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c18047 h a237 hv u18_103
  have u20_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c31421 h h0 hv u18_103 u10_187 u9_278
  have u21_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c189 h hv u19_13
  have u22_21 : ¬ T {0, 3, 9} := by
    intro hv
    exact c18995 h u20_243 hv u12_97 u14_99
  have u23_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c18997 h u20_243 hv u12_97 u14_99
  have u24_80 : T {2, 6, 7} := by
    by_contra hv
    exact c18894 h u20_243 u22_21 hv
  have u25_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1536 h u20_243 u10_187 u9_278 hv u3_317 u2_319 u1_321
  have u26_31 : T {0, 6, 7} := by
    by_contra hv
    exact c18896 h u20_243 hv u23_70
  have u27_8 : ¬ T {0, 1, 9} := by
    intro hv
    exact c26589 h u25_298 hv u24_80
  have u28_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c26597 h u25_298 u26_31 hv
  have u29_11 : T {0, 2, 5} := by
    by_contra hv
    exact c31426 h h0 hv a239 a237
  have u30_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c18045 h a237 u29_11 hv
  have u31_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c18325 h a239 u29_11 hv
  have u32_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1852 h u4_121 u31_106 u30_108 hv
  have u33_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4468 h hv u23_70 u31_106
  have u34_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9508 h hv u28_43 u31_106
  have u35_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u4_121 u32_110 hv
  have u36_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12163 h hv u5_37 u32_110
  have u37_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c421 h hv u33_140 u21_161 u34_176 u11_186 u36_195 u7_198
  have u38_28 : ¬ T {0, 5, 7} := by
    intro hv
    exact c407 h hv u33_140 u21_161 u34_176 u11_186 u36_195 u7_198 u37_199
  have u39_214 : ¬ Q {1, 2, 4, 8} := by
    intro hv
    exact c14828 h hv u22_21 u35_111
  have u40_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21828 h hv u27_8 u35_111
  have u41_74 : T {2, 4, 8} := by
    by_contra hv
    exact c18056 h a237 u38_28 hv
  exact c1097 h u41_74 u16_158 u39_214 u40_264 u9_278 u15_281 u8_283 u17_285

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases090
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases090.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31428 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → ¬ Q {2, 5, 8, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 6} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 4, 5, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {0, 3, 5, 7} → ¬ Q {1, 2, 5, 9} → ¬ T {1, 7, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 5, 6, 9} → ¬ T {3, 7, 9} → ¬ Q {2, 5, 6, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 4, 5, 7} → False := by
  classical
  intro n106 n291 n279 n185 n196 n140 n216 n287 n276 n139 n266 n176 n219 n63 n269 n155 n162 n163 n175 n197 n99 n286 n161 n198 n186
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c1481 h hv n99
  have u2_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1812 h u0_121 n106 hv
  have u3_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2098 h hv n99 n106
  have u4_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5878 h hv n63 n106
  have u5_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c160 h hv u3_123 u4_150 n155 n161 n162 n163
  have u6_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c1141 h hv u5_160 n216 n266 n276 n286 n287
  have u7_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c402 h hv n139 u5_160 n175 n185 n196 n197
  have u8_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c1184 h hv n163 n219 n269 n279 u6_288 n291
  have u9_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c421 h hv n140 n161 n176 n186 u7_195 n198
  exact c31335 h h0 u2_115 u1_310 u8_290 u9_199

private theorem c31429 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 8} → Q {0, 1, 3, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 5, 7} → Q {1, 3, 6, 9} → False := by
  classical
  intro a103 a133 n198 n278 n187 n186 a237
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u5_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u6_21 : T {0, 3, 9} := by
    by_contra hv
    exact c303 h a133 hv
  have u7_8 : T {0, 1, 9} := by
    by_contra hv
    exact c110 h a133 hv
  have u8_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1445 h a237 hv
  have u9_61 : T {1, 6, 9} := by
    by_contra hv
    exact c907 h a237 hv
  have u10_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u11_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u0_121 a103 hv
  have u12_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c18047 h a237 hv a103
  have u13_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c3497 h a133 hv a103
  have u14_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c31421 h h0 hv a103 n187 n278
  have u15_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c189 h hv u12_13
  have u16_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c1196 h hv u13_80
  have u17_68 : T {2, 3, 7} := by
    by_contra hv
    exact c18958 h u14_243 u12_13 hv u13_80
  have u18_84 : T {2, 7, 9} := by
    by_contra hv
    exact c18962 h u14_243 u12_13 u13_80 hv
  have u19_95 : T {3, 6, 7} := by
    by_contra hv
    exact c19004 h u14_243 u13_80 hv u11_118
  have u20_53 : T {1, 4, 8} := by
    by_contra hv
    exact c789 h u14_243 hv
  have u21_99 : ¬ T {3, 7, 9} := by
    intro hv
    exact c18995 h u14_243 u6_21 u8_97 hv
  have u22_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c18991 h u14_243 u6_21 hv u8_97
  have u23_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1536 h u14_243 n187 n278 hv u3_317 u2_319 u1_321
  have u24_31 : T {0, 6, 7} := by
    by_contra hv
    exact c19000 h u14_243 hv u13_80 u11_118
  have u25_19 : ¬ T {0, 3, 7} := by
    intro hv
    exact c18915 h u14_243 u4_9 hv u6_21
  have u26_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c18943 h u14_243 u4_9 hv u17_68
  have u27_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12459 h hv u20_53 u17_68
  have u28_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9373 h hv u20_53 u18_84
  have u29_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c26585 h u23_298 hv u18_84
  have u30_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7695 h hv u20_53 u19_95
  have u31_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7615 h hv u10_46 u19_95 u8_97
  have u32_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c6625 h hv u10_46 u19_95 u8_97
  have u33_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c18889 h u14_243 hv u19_95
  have u34_35 : T {0, 7, 9} := by
    by_contra hv
    exact c19018 h u14_243 hv u21_99 u11_118
  have u35_269 : ¬ Q {2, 3, 5, 9} := by
    intro hv
    exact c1044 h hv u22_70
  have u36_82 : T {2, 6, 9} := by
    by_contra hv
    exact c18966 h u14_243 u33_15 u22_70 hv
  have u37_89 : T {3, 4, 8} := by
    by_contra hv
    exact c1329 h u23_298 hv
  have u38_63 : ¬ T {1, 7, 9} := by
    intro hv
    exact c26671 h u23_298 u7_8 u9_61 hv
  have u39_41 : T {1, 2, 7} := by
    by_contra hv
    exact c26682 h u23_298 u12_13 hv u13_80
  have u40_59 : T {1, 6, 7} := by
    by_contra hv
    exact c26704 h u23_298 hv u13_80 u11_118
  have u41_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15537 h hv u24_31 u37_89
  have u42_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c279 h hv u25_19
  have u43_266 : ¬ Q {2, 3, 5, 6} := by
    intro hv
    exact c999 h hv u26_67
  have u44_139 : ¬ Q {0, 1, 5, 6} := by
    intro hv
    exact c69 h hv u29_5
  have u45_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23555 h hv u7_8 u6_21 u34_35
  have u46_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25097 h hv u7_8 u6_21 u34_35
  have u47_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c15119 h hv u34_35 u37_89
  have u48_140 : ¬ Q {0, 1, 5, 7} := by
    intro hv
    exact c4479 h hv u36_82 u37_89
  have u49_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12381 h hv u39_41 u17_68 u18_84
  have u50_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10833 h hv u39_41 u17_68 u18_84
  have u51_279 : ¬ Q {2, 4, 5, 9} := by
    intro hv
    exact c24039 h hv u24_31 u40_59 u19_95
  have u52_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25735 h hv u24_31 u40_59 u19_95
  have u53_106 : T {4, 6, 8} := by
    by_contra hv
    exact c31428 h h0 hv u52_291 u51_279 u50_185 u49_196 u48_140 u47_216 u46_287 u45_276 u44_139 u43_266 u42_176 u41_219 u38_63 u35_269 u32_155 u31_162 u30_163 u28_175 u27_197 u21_99 u16_286 u15_161 n198 n186
  have u54_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12723 h hv u5_37 u53_106
  have u55_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c3567 h a133 hv a103 u53_106
  have u56_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c417 h hv u48_140 u15_161 u42_176 n186 n198 u54_199
  have u57_28 : ¬ T {0, 5, 7} := by
    intro hv
    exact c407 h hv u48_140 u15_161 u42_176 n186 u56_195 n198 u54_199
  exact c18056 h a237 u57_28 u55_74

private theorem c31430 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 5, 7} → ¬ T {2, 3, 9} → T {4, 6, 8} → Q {0, 1, 3, 9} → Q {1, 3, 6, 9} → False := by
  classical
  intro n28 n70 a106 a133 a237
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_77 : ¬ T {2, 5, 7} := by
    intro hv
    exact c3493 h a133 hv a106
  have u5_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1813 h u0_121 a106 hv
  have u6_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19316 h hv n28 n70
  have u7_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27122 h hv n28 u4_77 u5_115
  have u8_102 : T {4, 5, 7} := by
    by_contra hv
    exact c18158 h a237 n28 u4_77 hv
  have u9_190 : Q {0, 4, 6, 8} := by
    by_contra hv
    exact c31307 h h0 u6_246 a106 u7_301 hv
  have u10_81 : ¬ T {2, 6, 8} := by
    intro hv
    exact c3499 h a133 hv u8_102
  have u11_281 : Q {2, 4, 6, 8} := by
    by_contra hv
    exact c1579 h u9_190 u6_246 hv u7_301 u3_317 u2_322 u1_324
  exact c1209 h u11_281 u10_81

theorem c31431 (h : TenSystem T Q) :
    ¬ Q {0, 3, 4, 8} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 8, 9} → ¬ Q {0, 4, 7, 8} → T {0, 4, 8} → ¬ Q {0, 2, 4, 8} → False := by
  classical
  intro n173 n137 n187 n194 n192 a25 n158
  have u0_190 : Q {0, 4, 6, 8} := by
    by_contra hv
    exact c362 h a25 n137 n158 n173 n187 hv n192 n194
  exact c372 h u0_190 n137 n158 n173 n187 n192 n194

private theorem c31432 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 7} → T {0, 4, 8} → ¬ Q {0, 2, 4, 8} → T {2, 6, 7} → T {6, 7, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 5, 8} → False := by
  classical
  intro a111 a25 n158 a80 a118 n192 n187
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12023 h hv u0_37 a111
  have u2_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4163 h hv a80 a111 a118
  have u3_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9205 h hv a80 a111 a118
  exact c31431 h u3_173 u2_137 n187 u1_194 n192 a25 n158

private theorem c31433 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 8} → T {2, 6, 7} → T {6, 7, 9} → Q {0, 1, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → Q {1, 3, 6, 9} → False := by
  classical
  intro a106 a80 a118 a133 n192 n187 n186 n277 a237
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_61 : T {1, 6, 9} := by
    by_contra hv
    exact c907 h a237 hv
  have u2_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1445 h a237 hv
  have u3_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7109 h hv u1_61 u2_97 a118
  have u4_21 : T {0, 3, 9} := by
    by_contra hv
    exact c303 h a133 hv
  have u5_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1813 h u0_121 a106 hv
  have u6_77 : ¬ T {2, 5, 7} := by
    intro hv
    exact c3493 h a133 hv a106
  have u7_25 : T {0, 4, 8} := by
    by_contra hv
    exact c18054 h a237 hv u6_77
  have u8_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31432 h h0 hv u7_25 u3_158 a80 a118 n192 n187
  have u9_74 : T {2, 4, 8} := by
    by_contra hv
    exact c3488 h a133 hv u8_111
  have u10_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1872 h u0_121 hv u8_111 u5_115
  have u11_28 : ¬ T {0, 5, 7} := by
    intro hv
    exact c18057 h a237 hv u9_74
  have u12_242 : Q {1, 4, 5, 7} := by
    by_contra hv
    exact c31253 h h0 hv n277 u10_102 n186
  have u13_70 : T {2, 3, 9} := by
    by_contra hv
    exact c31430 h h0 u11_28 hv a106 a133 a237
  exact c18851 h u12_242 u4_21 u13_70 u2_97

theorem c31434 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 3, 9} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → Q {1, 3, 6, 9} → False := by
  classical
  intro a133 n192 n198 n278 n187 n186 n277 a237
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u2_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31429 h h0 hv a133 n198 n278 n187 n186 a237
  have u3_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u0_121 u2_103 hv
  have u4_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18046 h a237 hv u2_103
  have u5_80 : T {2, 6, 7} := by
    by_contra hv
    exact c3496 h a133 hv u2_103
  have u6_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c31433 h h0 hv u5_80 u3_118 a133 n192 n187 n186 n277 a237
  have u7_77 : T {2, 5, 7} := by
    by_contra hv
    exact c3492 h a133 hv u6_106
  have u8_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1848 h u0_121 u2_103 u6_106 hv
  have u9_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12033 h hv u1_46 u7_77
  have u10_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27675 h hv u4_13 u7_77 u5_80
  have u11_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19951 h hv u4_13 u7_77 u5_80
  exact c31402 h h0 u11_250 u8_110 u10_305 u9_194

theorem c31435 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → T {2, 5, 7} → Q {1, 3, 5, 9} → Q {1, 3, 6, 9} → False := by
  classical
  intro n103 a77 a234 a237
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c18055 h a237 hv a77
  have u3_80 : T {2, 6, 7} := by
    by_contra hv
    exact c17634 h a234 u2_25 hv
  have u4_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u5_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h a234 hv
  have u6_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12051 h hv u0_37 u5_45 u4_46
  have u7_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18046 h a237 hv n103
  have u8_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c17627 h a234 u7_13 hv
  have u9_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27675 h hv u7_13 a77 u3_80
  have u10_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19951 h hv u7_13 a77 u3_80
  have u11_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1848 h u1_121 n103 u8_106 hv
  exact c31402 h h0 u10_250 u11_110 u9_305 u6_194

theorem c31436 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 8} → Q {1, 3, 5, 9} → ¬ Q {2, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → Q {1, 3, 6, 9} → False := by
  classical
  intro a103 a234 n278 n187 a237
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u3_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u4_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u5_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u6_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u7_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u8_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u9_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u10_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h a234 hv
  have u11_295 : ¬ Q {2, 7, 8, 9} := by
    intro hv
    exact c26227 h hv u1_2 u10_45 u9_46
  have u12_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c13455 h hv u0_37 u10_45 u9_46
  have u13_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u5_121 a103 hv
  have u14_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c18047 h a237 hv a103
  have u15_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c31421 h h0 hv a103 n187 n278
  have u16_106 : T {4, 6, 8} := by
    by_contra hv
    exact c17626 h a234 u14_13 hv
  have u17_50 : T {1, 4, 5} := by
    by_contra hv
    exact c748 h u15_243 hv
  have u18_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1536 h u15_243 n187 n278 hv u4_317 u3_319 u2_321
  have u19_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1813 h u5_121 u16_106 hv
  have u20_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1847 h u5_121 a103 u16_106 hv
  have u21_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1288 h u18_298 hv
  have u22_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1932 h u5_121 u19_115 u13_118 hv
  have u23_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17624 h a234 hv u20_108
  have u24_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c21269 h hv u23_12 u21_86
  have u25_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c28975 h hv u23_12 u17_50
  exact c1787 h u22_120 u12_204 u24_260 u11_295 u25_315 u8_325 u7_329 u6_330

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases091
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases091.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31437 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → T {1, 3, 9} → False := by
  classical
  intro n230 n240 n210 a49
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u3_237 : Q {1, 3, 6, 9} := by
    by_contra hv
    exact c31423 h h0 hv n230 n210 n240 a49
  have u4_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h u3_237 hv
  have u5_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c23705 h hv u2_2 u4_46 a49
  have u6_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c10933 h hv u1_37 u4_46 a49
  have u7_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11073 h hv u1_37 u4_46 a49
  have u8_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c23845 h hv u2_2 u4_46 a49
  have u9_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12615 h hv u1_37 u4_46 a49
  have u10_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11775 h hv u1_37 u4_46 a49
  have u11_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c31427 h h0 hv u3_237 a49
  have u12_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c31434 h h0 hv u10_192 u9_198 u8_278 u7_187 u6_186 u5_277 u3_237
  have u13_234 : Q {1, 3, 5, 9} := by
    by_contra hv
    exact c732 h u3_237 u12_133 n210 n230 hv u11_239 n240
  have u14_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h u13_234 hv
  have u15_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12051 h hv u1_37 u14_45 u4_46
  have u16_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31436 h h0 hv u13_234 u8_278 u7_187 u3_237
  have u17_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18046 h u3_237 hv u16_103
  have u18_77 : ¬ T {2, 5, 7} := by
    intro hv
    exact c31435 h h0 u16_103 hv u13_234 u3_237
  have u19_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c17627 h u13_234 u17_13 hv
  have u20_25 : T {0, 4, 8} := by
    by_contra hv
    exact c18054 h u3_237 hv u18_77
  have u21_108 : T {4, 7, 8} := by
    by_contra hv
    exact c1846 h u0_121 u16_103 u19_106 hv
  have u22_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1848 h u0_121 u16_103 u19_106 hv
  have u23_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c18153 h u3_237 u20_25 hv u21_108
  have u24_28 : T {0, 5, 7} := by
    by_contra hv
    exact c18056 h u3_237 hv u23_74
  have u25_31 : T {0, 6, 7} := by
    by_contra hv
    exact c17636 h u13_234 hv u23_74
  have u26_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27621 h hv u17_13 u24_28 u25_31
  have u27_250 : ¬ Q {1, 4, 8, 9} := by
    intro hv
    exact c19919 h hv u17_13 u24_28 u25_31
  exact c31402 h h0 u27_250 u22_110 u26_305 u15_194

private theorem c31438 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 5, 7} → Q {1, 3, 6, 9} → Q {1, 3, 4, 9} → False := by
  classical
  intro n103 n167 n162 n161 a237 a230
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u4_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u5_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12891 h hv u1_37 u3_44 u4_46
  have u6_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25663 h hv u0_2 u3_44 u4_46
  have u7_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1445 h a237 hv
  have u8_61 : T {1, 6, 9} := by
    by_contra hv
    exact c907 h a237 hv
  have u9_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1340 h a230 hv
  have u10_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u11_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u2_121 n103 hv
  have u12_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18046 h a237 hv n103
  have u13_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7109 h hv u8_61 u7_97 u11_118
  have u14_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c6671 h hv u8_61 u7_97 u11_118
  have u15_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c17067 h a230 u12_13 hv
  have u16_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1818 h u2_121 hv u15_112
  have u17_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1878 h u2_121 n103 u15_112 hv
  have u18_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1880 h u2_121 n103 u15_112 hv
  have u19_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u2_121 u16_109 hv u11_118
  have u20_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c8073 h hv u10_54 u9_90 u16_109
  have u21_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c7371 h hv u10_54 u9_90 u16_109
  have u22_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u2_121 hv u17_114
  have u23_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h a230 hv u17_114
  have u24_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u2_121 hv u18_116
  have u25_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u18_116 u5_200 hv u6_291
  have u26_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1410 h u25_311 hv
  have u27_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1496 h u25_311 hv
  have u28_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c28415 h u25_311 u12_13 hv
  have u29_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2555 h hv u9_90 u26_94 u7_97
  have u30_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2137 h hv u9_90 u7_97 u27_100
  have u31_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6284 h hv u28_51 u19_115
  have u32_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5924 h hv u28_51 u24_105 u22_107
  have u33_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c211 h hv u29_126 u31_153 u13_158 n162 u20_165 n167
  have u34_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c166 h hv u30_123 u32_150 u14_155 u21_160 n161 n162
  have u35_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c152 h hv u30_123 u32_150 u14_155 u21_160 n161 n162 u34_163
  have u36_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c197 h hv u29_126 u31_153 u13_158 n162 u20_165 n167 u33_169
  exact c17084 h a230 u35_11 u23_12 u36_14

theorem c31440 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 6, 9} → Q {1, 3, 4, 9} → T {1, 3, 9} → False := by
  classical
  intro a237 a230 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u5_46 : T {1, 3, 6} := by
    by_contra hv
    exact c690 h a237 hv
  have u6_290 : ¬ Q {2, 5, 7, 9} := by
    intro hv
    exact c25523 h hv u0_2 u4_44 u5_46
  have u7_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12751 h hv u1_37 u4_44 u5_46
  have u8_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7425 h hv u4_44 u5_46 a49
  have u9_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7565 h hv u4_44 u5_46 a49
  have u10_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8267 h hv u4_44 u5_46 a49
  have u11_103 : T {4, 5, 8} := by
    by_contra hv
    exact c31438 h h0 hv u10_167 u9_162 u8_161 a237 a230
  have u12_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u2_121 u11_103 hv
  have u13_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c18047 h a237 hv u11_103
  have u14_112 : T {5, 6, 8} := by
    by_contra hv
    exact c17066 h a230 u13_13 hv
  have u15_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u2_121 hv u14_112
  have u16_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1879 h u2_121 u11_103 u14_112 hv
  have u17_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1926 h u2_121 u15_109 hv u12_118
  have u18_10 : T {0, 2, 4} := by
    by_contra hv
    exact c18042 h a237 hv u16_114
  have u19_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17064 h a230 hv u16_114
  have u20_310 : Q {3, 5, 7, 9} := by
    by_contra hv
    exact c31335 h h0 u17_115 hv u6_290 u7_199
  exact c28291 h u20_310 u3_1 u18_10 u19_12

theorem c31441 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → ¬ Q {0, 2, 5, 8} → T {4, 5, 8} → ¬ Q {1, 3, 6, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 6, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a112 n162 a103 n237 n198 n196 a230 n240 n210
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u0_121 a103 hv
  have u2_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u0_121 hv a112
  have u3_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c17067 h a230 hv a112
  have u4_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1881 h u0_121 a103 a112 hv
  have u5_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1879 h u0_121 a103 a112 hv
  have u6_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1926 h u0_121 u2_109 hv u1_118
  have u7_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u4_116
  have u8_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u0_121 hv u4_116
  have u9_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u0_121 hv u5_114
  have u10_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17064 h a230 hv u5_114
  have u11_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1813 h u0_121 hv u6_115
  have u12_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18327 h hv u10_12 a103
  have u13_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17626 h hv u3_13 u11_106
  have u14_133 : Q {0, 1, 3, 9} := by
    by_contra hv
    exact c728 h a230 hv n210 u13_234 n237 u12_239 n240
  have u15_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c3497 h u14_133 hv a103
  have u16_72 : T {2, 4, 6} := by
    by_contra hv
    exact c3484 h u14_133 hv u5_114
  have u17_29 : T {0, 5, 8} := by
    by_contra hv
    exact c17074 h a230 hv u15_80
  have u18_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9741 h hv u16_72 u8_105 u9_107
  have u19_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4699 h hv u16_72 u8_105 u9_107
  have u20_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c430 h hv u19_141 n162 u18_177 n196 n198 u7_200
  exact c422 h u17_29 u19_141 n162 u18_177 u20_187 n196 n198 u7_200

theorem c31442 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 7, 8} → ¬ T {5, 6, 8} → T {4, 5, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 4, 9} → False := by
  classical
  intro n114 n112 a103 n195 n286 a230
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_13 : T {0, 2, 7} := by
    by_contra hv
    exact c17066 h a230 hv n112
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1818 h u2_121 hv n112
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1674 h hv n112
  have u6_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c1670 h hv n112
  have u7_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c20983 h hv u0_9 a103
  have u8_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u2_121 a103 hv
  have u9_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1340 h a230 hv
  have u10_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u11_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c1700 h hv n114
  have u12_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv n114
  have u13_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u2_121 hv n114
  have u14_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1884 h u2_121 n112 n114 hv
  have u15_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17064 h a230 hv n114
  have u16_29 : T {0, 5, 8} := by
    by_contra hv
    exact c17174 h a230 hv n112 n114
  have u17_78 : T {2, 5, 8} := by
    by_contra hv
    exact c17176 h a230 hv n112 n114
  have u18_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1861 h u2_121 u13_107 u4_109 hv
  have u19_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17487 h hv u3_13 u13_107
  have u20_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9755 h hv u10_54 u13_107 u4_109
  have u21_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22497 h hv u10_54 u13_107 u4_109
  have u22_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4717 h hv u9_90 u13_107 u4_109
  have u23_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15497 h hv u9_90 u13_107 u4_109
  have u24_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u2_121 hv u14_116
  have u25_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19163 h hv u0_9 u14_116
  have u26_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c17089 h a230 u15_12 u3_13 hv
  have u27_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c18903 h hv u0_9 u15_12 u3_13
  have u28_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26611 h hv u1_1 u15_12 u3_13
  have u29_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20727 h hv u0_9 u15_12 u3_13
  have u30_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28435 h hv u1_1 u15_12 u3_13
  have u31_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c17083 h a230 hv u15_12 u3_13
  have u32_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17883 h hv u16_29 a103 u14_116
  have u33_220 : ¬ Q {1, 2, 6, 7} := by
    intro hv
    exact c15783 h hv u16_29 a103 u14_116
  have u34_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c5003 h hv u17_78 a103 u14_116
  have u35_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u2_121 u18_110 hv
  have u36_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c202 h hv u26_14
  have u37_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c210 h hv u26_14
  have u38_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c842 h hv u22_141 u23_218 u19_233 u27_243 u6_252 u11_254 u29_256
  have u39_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv u20_177 u19_233 u21_268 u28_298 u5_307 u12_309 u30_311
  have u40_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c157 h hv u31_11
  have u41_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c165 h hv u31_11
  have u42_251 : Q {1, 5, 6, 7} := by
    by_contra hv
    exact c31378 h h0 n286 u35_111 hv n195
  have u43_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6434 h hv u38_57 u24_105
  have u44_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6802 h hv u38_57 u39_93 n114
  have u45_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7234 h hv u38_57 n112 n114
  have u46_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8228 h hv u38_57 u39_93 n114
  have u47_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8508 h hv u38_57 u39_93 n112
  have u48_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1946 h hv u39_93 u8_118
  have u49_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2654 h hv u39_93 u24_105
  have u50_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6942 h hv u38_57 u39_93 n112
  have u51_257 : Q {1, 6, 7, 8} := by
    by_contra hv
    exact c882 h u42_251 u34_143 u33_220 u32_235 u25_245 hv u7_258
  have u52_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c212 h hv u49_127 u43_154 u45_159 u41_163 u46_166 u47_168 u37_169
  have u53_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c31290 h u50_157 u36_158 u45_159 hv u44_156 u48_122 u40_155
  exact c20868 h u51_257 u53_10 u31_11 u52_15

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases092
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases092.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31443 (h : TenSystem T Q) :
    ¬ Q {0, 3, 5, 8} → ¬ Q {0, 1, 5, 8} → T {0, 5, 8} → ¬ Q {0, 5, 8, 9} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 6, 8} → False := by
  classical
  intro n177 n141 a29 n200 n162 n198 n196
  have u0_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c430 h hv n141 n162 n177 n196 n198 n200
  exact c422 h a29 n141 n162 n177 u0_187 n196 n198 n200

private theorem c31444 (h : TenSystem T Q) :
    T {2, 4, 6} → ¬ T {2, 6, 7} → ¬ Q {1, 3, 5, 9} → T {5, 7, 8} → ¬ Q {1, 3, 6, 9} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a72 n80 n234 a114 n237 a230 n240 n210
  have u0_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h a230 hv a114
  have u1_81 : T {2, 6, 8} := by
    by_contra hv
    exact c17134 h a230 u0_12 n80 hv
  have u2_76 : T {2, 5, 6} := by
    by_contra hv
    exact c17130 h a230 u0_12 hv n80
  have u3_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18405 h hv a72 u2_76 u1_81
  have u4_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3485 h hv a72 a114
  exact c728 h a230 u4_133 n210 n234 n237 u3_239 n240

private theorem c31445 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {2, 4, 6} → ¬ T {2, 6, 7} → T {4, 7, 9} → False := by
  classical
  intro a177 n72 n80 a109
  have u0_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c9645 h a177 hv a109
  exact c9710 h a177 u0_40 n72 n80

private theorem c31446 (h : TenSystem T Q) :
    T {0, 5, 8} → ¬ Q {1, 3, 5, 9} → ¬ Q {0, 5, 8, 9} → T {5, 7, 8} → T {4, 7, 9} → ¬ Q {0, 2, 5, 8} → ¬ Q {1, 3, 6, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 6, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a29 n234 n200 a114 a109 n162 n237 n198 n196 a230 n240 n210
  have u0_80 : ¬ T {2, 6, 7} := by
    intro hv
    exact c17075 h a230 a29 hv
  have u1_72 : ¬ T {2, 4, 6} := by
    intro hv
    exact c31444 h hv u0_80 n234 a114 n237 a230 n240 n210
  have u2_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c31445 h hv u1_72 u0_80 a109
  have u3_141 : Q {0, 1, 5, 8} := by
    by_contra hv
    exact c31443 h u2_177 hv a29 n200 n162 n198 n196
  have u4_67 : ¬ T {2, 3, 6} := by
    intro hv
    exact c4605 h u3_141 hv a109
  exact c4638 h u3_141 u4_67 u1_72 u0_80

theorem c31447 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 2, 5, 8} → T {4, 5, 8} → ¬ Q {1, 3, 6, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → ¬ Q {0, 5, 6, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro n162 a103 n237 n198 n195 n286 n196 a230 n240 n210
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u3_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u4_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c1807 h u0_121 a103 hv
  have u5_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31441 h h0 hv n162 a103 n237 n198 n196 a230 n240 n210
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1818 h u0_121 hv u6_112
  have u8_13 : T {0, 2, 7} := by
    by_contra hv
    exact c17066 h a230 hv u6_112
  have u9_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31442 h h0 hv u6_112 a103 n195 n286 a230
  have u10_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u0_121 hv u9_114
  have u11_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1883 h u0_121 a103 u9_114 hv
  have u12_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h a230 hv u9_114
  have u13_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1910 h u0_121 u10_107 hv u4_118
  have u14_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c1728 h hv u11_116
  have u15_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1817 h u0_121 hv u13_113
  have u16_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17624 h hv u12_12 u15_108
  have u17_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c31446 h hv u16_234 u14_200 u9_114 u7_109 n162 n237 n198 n196 a230 n240 n210
  have u18_80 : T {2, 6, 7} := by
    by_contra hv
    exact c17074 h a230 u17_29 hv
  have u19_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3497 h hv u18_80 a103
  have u20_239 : Q {1, 3, 7, 9} := by
    by_contra hv
    exact c728 h a230 u19_133 n210 u16_234 n237 hv n240
  have u21_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h u20_239 hv
  have u22_10 : T {0, 2, 4} := by
    by_contra hv
    exact c18322 h u20_239 hv u6_112
  have u23_288 : ¬ Q {2, 5, 6, 9} := by
    intro hv
    exact c25243 h hv u1_2 u5_44 u21_47
  have u24_197 : ¬ Q {0, 5, 6, 9} := by
    intro hv
    exact c12471 h hv u2_37 u5_44 u21_47
  have u25_253 : ¬ Q {1, 5, 6, 9} := by
    intro hv
    exact c20303 h hv u3_9 u22_10 u8_13
  exact c31376 h h0 u24_197 u13_113 u25_253 u23_288

theorem c31448 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → Q {1, 3, 4, 9} → T {1, 3, 9} → False := by
  classical
  intro a162 a230 a49
  have u0_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1340 h a230 hv
  have u1_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u2_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u3_59 : ¬ T {1, 6, 7} := by
    intro hv
    exact c7557 h a162 hv u0_90
  have u4_46 : ¬ T {1, 3, 6} := by
    intro hv
    exact c7565 h a162 u2_44 hv a49
  have u5_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c7573 h a162 u2_44 hv u1_54
  exact c7578 h a162 u4_46 u5_51 u3_59

theorem c31449 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 6, 7} → ¬ T {1, 4, 6} → ¬ T {1, 3, 6} → ¬ T {4, 5, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 4, 9} → False := by
  classical
  intro n59 n51 n46 n103 n198 n201 n195 n292 n289 n286 a230
  have u0_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u1_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u5_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u6_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u7_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u8_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u9_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8386 h hv n46 n103
  have u10_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c686 h hv n46
  have u11_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1340 h a230 hv
  have u12_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u13_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c881 h hv n59
  have u14_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c883 h hv n59
  have u15_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6436 h hv n59 n103
  have u16_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7718 h hv n46 n51 n59
  have u17_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8568 h hv n46 n51 n59
  have u18_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c1660 h hv n195 u13_251 n286 u1_316 u7_326 u0_327
  have u19_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31378 h h0 n286 hv u13_251 n195
  have u20_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c1750 h hv n201 u14_257 n292 u3_322 u7_326 u2_330
  have u21_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1820 h u5_121 hv u19_111
  have u22_14 : T {0, 2, 8} := by
    by_contra hv
    exact c17068 h a230 hv u19_111
  have u23_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1742 h hv n201 u14_257 n292 u20_312 u3_322 u7_326 u2_330
  have u24_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7513 h hv u12_54 u11_90 u21_110
  have u25_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7933 h hv u12_54 u11_90 u21_110
  have u26_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1808 h u5_121 hv u23_117
  have u27_11 : T {0, 2, 5} := by
    by_contra hv
    exact c17062 h a230 hv u23_117
  have u28_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7242 h hv n59 u19_111 u23_117
  have u29_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c10035 h hv u12_54 u26_104 u21_110
  have u30_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8351 h hv u12_54 u11_90 u26_104
  have u31_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1857 h u5_121 u26_104 hv u21_110
  have u32_270 : ¬ Q {2, 3, 6, 7} := by
    intro hv
    exact c22777 h hv u12_54 u26_104 u21_110
  have u33_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6229 h hv u12_54 u26_104 u21_110
  have u34_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2449 h hv u11_90 u26_104 u21_110
  have u35_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c28715 h hv u4_1 u27_11 u22_14
  have u36_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17085 h a230 u27_11 hv u22_14
  have u37_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26891 h hv u4_1 u27_11 u22_14
  have u38_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c1412 h hv u29_179 u10_235 u32_270 u37_300 u18_306 u20_312 u35_313
  have u39_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c188 h hv u34_125 u33_152 u24_161 u25_164 u30_167 u9_168
  have u40_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1814 h u5_121 u31_107 hv
  have u41_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c172 h hv u36_12
  have u42_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c180 h hv u36_12
  have u43_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7098 h hv n59 u38_95 u19_111
  have u44_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2656 h hv u38_95 n103
  have u45_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c2034 h hv u38_95 u19_111 u23_117
  have u46_155 : ¬ Q {0, 2, 4, 5} := by
    intro hv
    exact c6654 h hv n59 u38_95 u23_117
  have u47_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c212 h hv u44_127 u15_154 u28_159 u16_163 u42_166 u9_168 u17_169
  have u48_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c31290 h u39_157 u43_158 u28_159 hv u41_156 u45_122 u46_155
  have u49_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c20448 h hv u48_10 u36_12 u47_15
  have u50_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28156 h hv u48_10 u36_12 u47_15
  exact c1697 h u40_114 n198 u49_254 n289 u50_309 u8_319 u7_326 u6_329

theorem c31450 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 7, 8} → T {5, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → False := by
  classical
  intro n309 a114 n198 n289
  have u0_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c1701 h hv n198 n289 n309 u2_319 u1_326 u0_329
  exact c1697 h a114 n198 u3_254 n289 n309 u2_319 u1_326 u0_329

theorem c31451 (h : TenSystem T Q) :
    ¬ Q {0, 2, 5, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 3, 9} → T {0, 2, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → False := by
  classical
  intro n163 n127 n159 n154 a15 n166 n168
  have u0_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c226 h hv n127 n154 n159 n163 n166 n168
  exact c212 h a15 n127 n154 n159 n163 n166 n168 u0_169

private theorem c31452 (h : TenSystem T Q) :
    ¬ T {0, 2, 4} → Q {1, 3, 5, 9} → ¬ Q {0, 2, 3, 9} → T {0, 2, 9} → Q {3, 5, 7, 8} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → Q {1, 3, 4, 9} → False := by
  classical
  intro n10 a234 n154 a15 a309 n166 n168 a230
  have u0_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u1_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u2_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c150 h hv n10
  have u3_61 : T {1, 6, 9} := by
    by_contra hv
    exact c28130 h a309 n10 hv
  have u4_43 : ¬ T {1, 2, 9} := by
    intro hv
    exact c28213 h a309 hv u0_54 u3_61
  have u5_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c633 h hv u4_43
  have u6_163 : Q {0, 2, 5, 9} := by
    by_contra hv
    exact c31451 h hv u5_127 u2_159 n154 a15 n166 n168
  have u7_117 : T {6, 7, 8} := by
    by_contra hv
    exact c17622 h a234 n10 hv
  exact c7683 h u6_163 u1_44 u7_117

theorem c31453 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 5, 9} → ¬ Q {0, 2, 3, 9} → Q {1, 3, 4, 9} → T {0, 2, 9} → Q {3, 5, 7, 8} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → False := by
  classical
  intro a234 n154 a230 a15 a309 n166 n168
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_10 : T {0, 2, 4} := by
    by_contra hv
    exact c31452 h hv a234 n154 a15 a309 n166 n168 a230
  exact c28153 h a309 u0_1 u1_10 a15

theorem c31454 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 8} → T {1, 6, 7} → ¬ T {1, 4, 6} → ¬ Q {0, 2, 7, 9} → ¬ T {4, 5, 8} → ¬ Q {1, 3, 6, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a114 a59 n51 n168 n103 n237 n198 n289 a230 n240 n210
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u3_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u4_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u5_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u0_121 hv a114
  have u6_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h a230 hv a114
  have u7_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8103 h hv u4_44 a114
  have u8_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18326 h hv u6_12 n103
  have u9_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 hv a114 n198 n289
  have u10_254 : Q {1, 5, 7, 8} := by
    by_contra hv
    exact c1705 h u9_309 n198 hv n289 u3_319 u2_326 u1_329
  have u11_15 : T {0, 2, 9} := by
    by_contra hv
    exact c28134 h u9_309 hv n51
  have u12_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28244 h u9_309 n51 hv u5_107
  have u13_56 : T {1, 5, 7} := by
    by_contra hv
    exact c838 h u10_254 hv
  have u14_62 : T {1, 7, 8} := by
    by_contra hv
    exact c926 h u10_254 hv
  have u15_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3485 h hv u12_72 a114
  have u16_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6473 h hv u13_56 a59 u14_62
  have u17_234 : Q {1, 3, 5, 9} := by
    by_contra hv
    exact c728 h a230 u15_133 n210 hv n237 u8_239 n240
  exact c31453 h h0 u17_234 u16_154 a230 u11_15 u9_309 u7_166 n168

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases093
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases093.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31455 (h : TenSystem T Q) :
    T {1, 5, 7} → T {1, 7, 8} → ¬ T {0, 2, 7} → ¬ Q {3, 4, 7, 9} → T {0, 2, 6} → T {1, 6, 7} → Q {1, 3, 4, 9} → False := by
  classical
  intro a56 a62 n13 n304 a12 a59 a230
  have u0_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26731 h hv a12 a62
  have u1_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27573 h hv a12 a56
  have u2_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9273 h hv a56 a59 a62
  have u3_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22045 h hv a56 a59 a62
  have u4_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1341 h a230 u2_174 u3_265 u0_299 hv n304 u1_305
  have u5_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c27155 h u4_302 hv a56
  have u6_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c27151 h u4_302 hv a62
  exact c27176 h u4_302 u6_11 n13 u5_14

private theorem c31457 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 5, 7} → T {0, 2, 9} → ¬ Q {3, 5, 8, 9} → T {4, 5, 7} → ¬ Q {3, 6, 8, 9} → ¬ T {0, 2, 7} → ¬ Q {3, 4, 7, 9} → ¬ T {4, 6, 7} → T {0, 2, 6} → T {1, 6, 7} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → False := by
  classical
  intro a56 a15 n311 a102 n314 n13 n304 n105 a12 a59 n201 n195 n292 n286 a230 n240
  have u0_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u4_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u5_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u6_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27573 h hv a12 a56
  have u7_62 : ¬ T {1, 7, 8} := by
    intro hv
    exact c31455 h a56 hv n13 n304 a12 a59 a230
  have u8_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c928 h hv u7_62
  have u9_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c1750 h hv n201 u8_257 n292 u2_322 u1_326 u0_330
  have u10_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1742 h hv n201 u8_257 n292 u9_312 u2_322 u1_326 u0_330
  have u11_11 : T {0, 2, 5} := by
    by_contra hv
    exact c17062 h a230 hv u10_117
  have u12_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1894 h u3_121 n105 hv u10_117
  have u13_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c28995 h hv u4_1 u11_11 a12
  have u14_251 : Q {1, 5, 6, 7} := by
    by_contra hv
    exact c31378 h h0 n286 u12_111 hv n195
  have u15_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10751 h hv a56 a102 u12_111
  have u16_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23493 h hv a56 a102 u12_111
  have u17_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c20025 h u14_251 u5_9 hv a15
  have u18_100 : T {3, 8, 9} := by
    by_contra hv
    exact c20004 h u14_251 u17_10 hv
  exact c1487 h u18_100 u15_184 n240 u16_275 u6_305 n311 n314 u13_315

theorem c31458 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 2, 6, 9} → ¬ Q {3, 5, 8, 9} → ¬ T {5, 7, 8} → ¬ T {4, 5, 8} → False := by
  classical
  intro a166 n311 n114 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u0_121 hv n114
  have u2_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv n114
  have u3_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u0_121 n103 hv
  have u4_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv n103
  have u5_33 : T {0, 6, 9} := by
    by_contra hv
    exact c485 h a166 hv
  have u6_82 : T {2, 6, 9} := by
    by_contra hv
    exact c1218 h a166 hv
  have u7_93 : T {3, 5, 8} := by
    by_contra hv
    exact c8232 h a166 hv n103 n114
  have u8_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17611 h hv u5_33 u1_107 u3_118
  have u9_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22511 h hv u5_33 u1_107 u3_118
  have u10_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9773 h hv u6_82 u1_107 u3_118
  have u11_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c1392 h hv u10_177 u8_233 u9_268 u4_298 u2_309 n311
  exact c1382 h u7_93 u10_177 u8_233 u9_268 u4_298 u11_307 u2_309 n311

theorem c31459 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 4, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → T {4, 6, 9} → False := by
  classical
  intro n282 n191 n247 a107
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u3_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1592 h a107 n191 n247 n282 hv u0_318 u1_323 u2_324
  exact c1600 h u3_302 n191 n247 n282 u0_318 u1_323 u2_324

theorem c31460 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 5, 7} → ¬ T {5, 7, 8} → ¬ Q {1, 4, 6, 9} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 4, 9} → False := by
  classical
  intro n56 n114 n247 n195 n286 a230
  have u0_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u3_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u4_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u5_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17064 h a230 hv n114
  have u6_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u3_121 hv n114
  have u7_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv n114
  have u8_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u9_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c832 h hv n56
  have u10_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c836 h hv n56
  have u11_306 : ¬ Q {3, 5, 6, 7} := by
    intro hv
    exact c1660 h hv n195 u10_251 n286 u2_316 u1_326 u0_327
  have u12_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31378 h h0 n286 hv u10_251 n195
  have u13_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1820 h u3_121 hv u12_111
  have u14_14 : T {0, 2, 8} := by
    by_contra hv
    exact c17068 h a230 hv u12_111
  have u15_267 : ¬ Q {2, 3, 5, 7} := by
    intro hv
    exact c22357 h hv u8_54 u6_107 u13_110
  have u16_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9615 h hv u8_54 u6_107 u13_110
  have u17_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c28295 h hv u4_1 u5_12 u14_14
  have u18_297 : ¬ Q {3, 4, 5, 7} := by
    intro hv
    exact c26471 h hv u4_1 u5_12 u14_14
  have u19_92 : ¬ T {3, 5, 7} := by
    intro hv
    exact c1367 h hv u16_176 u9_232 u15_267 u18_297 u11_306 u7_309 u17_310
  have u20_282 : ¬ Q {2, 4, 6, 9} := by
    intro hv
    exact c24464 h hv n56 u19_92 n114
  have u21_191 : ¬ Q {0, 4, 6, 9} := by
    intro hv
    exact c11722 h hv n56 u19_92 n114
  exact c31459 h h0 u20_282 u21_191 n247 u6_107

theorem c31461 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 4, 6} → ¬ T {1, 3, 6} → ¬ T {4, 5, 8} → ¬ Q {1, 3, 6, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro n51 n46 n103 n237 n198 n201 n195 n292 n289 n286 a230 n240 n210
  have u0_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u4_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u5_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8386 h hv n46 n103
  have u6_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u3_121 n103 hv
  have u7_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv n103
  have u8_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c765 h hv n51
  have u9_59 : T {1, 6, 7} := by
    by_contra hv
    exact c31449 h h0 hv n51 n46 n103 n198 n201 n195 n292 n289 n286 a230
  have u10_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31454 h h0 hv u9_59 n51 u5_168 n103 n237 n198 n289 a230 n240 n210
  have u11_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u3_121 hv u10_114
  have u12_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1882 h u3_121 n103 u10_114 hv
  have u13_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1878 h u3_121 n103 hv u10_114
  have u14_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17064 h a230 hv u10_114
  have u15_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c1911 h u3_121 u11_107 hv u6_118
  have u16_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1915 h u3_121 u11_107 u6_118 hv
  have u17_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u3_121 hv u12_116
  have u18_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c27423 h hv u4_1 u13_112
  have u19_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c17067 h a230 hv u13_112
  have u20_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16926 h hv u19_13 u15_113
  have u21_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1779 h hv u16_119
  have u22_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u3_121 hv u16_119
  have u23_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28414 h hv u19_13 n51
  have u24_56 : T {1, 5, 7} := by
    by_contra hv
    exact c31460 h h0 hv u10_114 u8_247 n195 n286 a230
  have u25_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27573 h hv u14_12 u24_56
  have u26_62 : ¬ T {1, 7, 8} := by
    intro hv
    exact c31455 h u24_56 hv u19_13 u18_304 u14_12 u9_59 a230
  have u27_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c31457 h h0 u24_56 hv u23_311 u22_102 u21_314 u19_13 u18_304 u17_105 u14_12 u9_59 n201 n195 n292 n286 a230 n240
  have u28_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c928 h hv u26_62
  have u29_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c1750 h hv n201 u28_257 n292 u2_322 u1_326 u0_330
  have u30_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1742 h hv n201 u28_257 n292 u29_312 u2_322 u1_326 u0_330
  have u31_11 : T {0, 2, 5} := by
    by_contra hv
    exact c17062 h a230 hv u30_117
  have u32_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1894 h u3_121 u17_105 hv u30_117
  have u33_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27311 h hv u4_1 u31_11 u14_12
  have u34_251 : Q {1, 5, 6, 7} := by
    by_contra hv
    exact c31378 h h0 n286 u32_111 hv n195
  have u35_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21945 h hv u9_59 u32_111 u6_118
  have u36_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9203 h hv u9_59 u32_111 u6_118
  have u37_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1332 h hv u36_173 u20_229 u35_264 u7_298 u33_303 u25_305
  have u38_89 : T {3, 4, 8} := by
    by_contra hv
    exact c20008 h u34_251 u27_15 hv
  exact c1322 h u38_89 u36_173 u20_229 u35_264 u7_298 u37_301 u33_303 u25_305

theorem c31462 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 6, 7} → T {1, 5, 7} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 5, 6} → ¬ T {0, 2, 7} → ¬ Q {3, 4, 7, 9} → T {5, 8, 9} → ¬ T {5, 7, 8} → T {1, 4, 6} → T {6, 7, 9} → ¬ Q {3, 4, 5, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {2, 6, 7, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → False := by
  classical
  intro a59 a56 n165 n160 n13 n304 a116 n114 a51 a118 n298 n201 n292 a230 n240
  have u0_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u4_121 hv n114
  have u6_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6293 h hv a56 u5_107
  have u7_12 : T {0, 2, 6} := by
    by_contra hv
    exact c17064 h a230 hv n114
  have u8_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27573 h hv u7_12 a56
  have u9_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1915 h u4_121 u5_107 a118 hv
  have u10_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u4_121 hv u9_119
  have u11_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1779 h hv u9_119
  have u12_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c1911 h u4_121 u5_107 hv a118
  have u13_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16926 h hv n13 u12_113
  have u14_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6145 h hv a51 a116
  have u15_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u16_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7823 h hv u15_44 a116
  have u17_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u4_121 hv a116
  have u18_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1704 h hv n114
  have u19_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u20_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5731 h hv a59 a116
  have u21_62 : ¬ T {1, 7, 8} := by
    intro hv
    exact c31455 h a56 hv n13 n304 u7_12 a59 a230
  have u22_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c922 h hv u21_62
  have u23_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c928 h hv u21_62
  have u24_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c1750 h hv n201 u23_257 n292 u2_322 u1_326 u0_330
  have u25_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1742 h hv n201 u23_257 n292 u24_312 u2_322 u1_326 u0_330
  have u26_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1808 h u4_121 hv u25_117
  have u27_11 : T {0, 2, 5} := by
    by_contra hv
    exact c17062 h a230 hv u25_117
  have u28_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1924 h u4_121 n114 u25_117 hv
  have u29_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1894 h u4_121 u17_105 hv u25_117
  have u30_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6558 h hv u21_62 n114 u25_117
  have u31_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10455 h hv u19_54 u26_104 u5_107
  have u32_273 : ¬ Q {2, 3, 7, 8} := by
    intro hv
    exact c23197 h hv u19_54 u26_104 u5_107
  have u33_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c28995 h hv u3_1 u27_11 u7_12
  have u34_303 : ¬ Q {3, 4, 7, 8} := by
    intro hv
    exact c27311 h hv u3_1 u27_11 u7_12
  have u35_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5863 h hv a51 u28_120
  have u36_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21945 h hv a59 u29_111 a118
  have u37_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9203 h hv a59 u29_111 a118
  have u38_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10751 h hv a56 u10_102 u29_111
  have u39_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c23493 h hv a56 u10_102 u29_111
  have u40_98 : ¬ T {3, 7, 8} := by
    intro hv
    exact c1457 h hv u31_182 u22_238 u32_273 u34_303 u18_309 u24_312 u33_315
  have u41_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c1497 h hv u38_184 n240 u39_275 u8_305 u11_314 u33_315
  have u42_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c1332 h hv u37_173 u13_229 u36_264 n298 u34_303 u8_305
  have u43_151 : Q {0, 2, 3, 6} := by
    by_contra hv
    exact c124 h u4_121 u20_149 u35_150 hv u14_152 u6_153 u30_154
  have u44_89 : ¬ T {3, 4, 8} := by
    intro hv
    exact c1322 h hv u37_173 u13_229 u36_264 n298 u42_301 u34_303 u8_305
  have u45_100 : ¬ T {3, 8, 9} := by
    intro hv
    exact c1487 h hv u38_184 n240 u39_275 u8_305 u41_311 u11_314 u33_315
  have u46_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2270 h hv u44_89 u40_98 u45_100
  have u47_156 : ¬ Q {0, 2, 4, 6} := by
    intro hv
    exact c6818 h hv u21_62 u40_98 n114
  have u48_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8236 h hv u21_62 u40_98 n114
  exact c171 h u43_151 u46_124 u47_156 n160 u16_164 n165 u48_166

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases094
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases094.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31463 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 6, 7} → ¬ T {4, 6, 7} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 5, 6, 7} → False := by
  classical
  intro n59 n105 n201 n195 n292 n286
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u2_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c881 h hv n59
  have u5_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c883 h hv n59
  have u6_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31378 h h0 n286 hv u4_251 n195
  have u7_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c1750 h hv n201 u5_257 n292 u3_322 u2_326 u1_330
  have u8_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1894 h u0_121 n105 u6_111 hv
  exact c1742 h u8_117 n201 u5_257 n292 u7_312 u3_322 u2_326 u1_330

theorem c31464 (h : TenSystem T Q) :
    ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 8, 9} → T {0, 2, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 5, 8} → False := by
  classical
  intro n158 n169 a14 n167 n153 n165 n162
  have u0_126 : Q {0, 1, 2, 8} := by
    by_contra hv
    exact c197 h a14 hv n153 n158 n162 n165 n167 n169
  exact c199 h u0_126 n153 n158 n162 n165 n167 n169

private theorem c31465 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 7, 8} → T {1, 4, 6} → ¬ T {4, 5, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → T {1, 3, 9} → False := by
  classical
  intro n114 a51 n103 a230 n240 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u3_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u4_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u5_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u6_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8275 h hv u5_44 a51 u4_54
  have u7_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u3_121 n103 hv
  have u8_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv n103
  have u9_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c31448 h hv a230 a49
  have u10_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13033 h hv u1_37 u5_44 a49
  have u11_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12193 h hv u1_37 u5_44 a49
  have u12_292 : ¬ Q {2, 6, 7, 8} := by
    intro hv
    exact c25805 h hv u0_2 u5_44 a49
  have u13_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24965 h hv u0_2 u5_44 a49
  have u14_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u3_121 hv n114
  have u15_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1882 h u3_121 n103 n114 hv
  have u16_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1878 h u3_121 n103 hv n114
  have u17_113 : ¬ T {5, 6, 9} := by
    intro hv
    exact c1911 h u3_121 u14_107 hv u7_118
  have u18_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1915 h u3_121 u14_107 u7_118 hv
  have u19_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u3_121 hv u15_116
  have u20_304 : ¬ Q {3, 4, 7, 9} := by
    intro hv
    exact c27423 h hv u2_1 u16_112
  have u21_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c17067 h a230 hv u16_112
  have u22_108 : T {4, 7, 8} := by
    by_contra hv
    exact c1816 h u3_121 hv u17_113
  have u23_102 : T {4, 5, 7} := by
    by_contra hv
    exact c1804 h u3_121 hv u18_119
  have u24_160 : ¬ Q {0, 2, 5, 6} := by
    intro hv
    exact c7269 h hv a49 u22_108
  have u25_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c7969 h hv a49 u23_102
  have u26_59 : T {1, 6, 7} := by
    by_contra hv
    exact c31463 h h0 hv u19_105 u10_201 u11_195 u12_292 u13_286
  have u27_56 : ¬ T {1, 5, 7} := by
    intro hv
    exact c31462 h h0 u26_59 hv u25_165 u24_160 u21_13 u20_304 u15_116 n114 a51 u7_118 u8_298 u10_201 u12_292 a230 n240
  have u28_251 : ¬ Q {1, 5, 6, 7} := by
    intro hv
    exact c836 h hv u27_56
  have u29_247 : Q {1, 4, 6, 9} := by
    by_contra hv
    exact c31460 h h0 u27_56 n114 hv u11_195 u13_286 a230
  have u30_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c31378 h h0 u13_286 hv u28_251 u11_195
  have u31_61 : T {1, 6, 9} := by
    by_contra hv
    exact c909 h u29_247 hv
  have u32_14 : T {0, 2, 8} := by
    by_contra hv
    exact c17068 h a230 hv u30_111
  have u33_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6409 h hv u31_61 u14_107 u7_118
  have u34_92 : ¬ T {3, 5, 7} := by
    intro hv
    exact c19449 h u29_247 u32_14 hv
  have u35_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8648 h hv u27_56 u34_92 u30_111
  have u36_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7082 h hv u27_56 u34_92 u30_111
  exact c31464 h u36_158 u35_169 u32_14 u6_167 u33_153 u25_165 u9_162

theorem c31466 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 3, 6} → ¬ Q {1, 3, 8, 9} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro n46 n240 a49 n210
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_230 : Q {1, 3, 4, 9} := by
    by_contra hv
    exact c31437 h h0 hv n240 n210 a49
  have u4_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h u3_230 hv
  have u5_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12333 h hv u1_37 u4_44 a49
  have u6_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24965 h hv u0_2 u4_44 a49
  have u7_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12193 h hv u1_37 u4_44 a49
  have u8_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12613 h hv u1_37 u4_44 a49
  have u9_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c31440 h h0 hv u3_230 a49
  have u10_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c31448 h hv u3_230 a49
  have u11_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31447 h h0 u10_162 hv u9_237 u8_198 u7_195 u6_286 u5_196 u3_230 n240 n210
  have u12_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u2_121 u11_103 hv
  have u13_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13033 h hv u1_37 u4_44 a49
  have u14_292 : ¬ Q {2, 6, 7, 8} := by
    intro hv
    exact c25805 h hv u0_2 u4_44 a49
  have u15_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25385 h hv u0_2 u4_44 a49
  have u16_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h u3_230 hv
  have u17_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c682 h hv n46
  have u18_51 : T {1, 4, 6} := by
    by_contra hv
    exact c31461 h h0 hv n46 u11_103 u9_237 u8_198 u13_201 u7_195 u14_292 u15_289 u6_286 u3_230 n240 n210
  have u19_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31465 h h0 hv u18_51 u11_103 u3_230 n240 a49
  have u20_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h u3_230 hv u19_114
  have u21_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 hv u19_114 u8_198 u15_289
  have u22_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c28135 h u21_309 hv u18_51
  have u23_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28195 h u21_309 hv u18_51 u16_54
  have u24_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28197 h u21_309 hv u18_51 u16_54
  have u25_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c35 h hv u23_3
  have u26_82 : T {2, 6, 9} := by
    by_contra hv
    exact c28124 h u21_309 u23_3 hv
  have u27_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c560 h hv u24_38
  have u28_33 : T {0, 6, 9} := by
    by_contra hv
    exact c28140 h u21_309 hv u24_38
  have u29_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c16611 h hv u28_33 u26_82 u12_118
  have u30_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c17049 h hv u28_33 u26_82 u12_118
  have u31_228 : Q {1, 3, 4, 7} := by
    by_contra hv
    exact c661 h u3_230 u25_128 u27_205 u29_226 u17_227 hv u30_229
  have u32_116 : T {5, 8, 9} := by
    by_contra hv
    exact c16784 h u31_228 u20_12 hv
  have u33_112 : T {5, 6, 8} := by
    by_contra hv
    exact c16788 h u31_228 u22_15 hv
  exact c1885 h u2_121 u33_112 u19_114 u32_116

theorem c31467 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 4, 6} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 4, 7, 8} → ¬ Q {2, 4, 7, 8} → ¬ Q {0, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → ¬ T {4, 5, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → T {1, 3, 9} → False := by
  classical
  intro a51 n167 n161 n192 n283 n186 n277 n103 a230 n240 a49
  have u0_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u4_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u5_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u6_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u7_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u8_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12613 h hv u4_37 u7_44 a49
  have u9_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25385 h hv u3_2 u7_44 a49
  have u10_54 : T {1, 4, 9} := by
    by_contra hv
    exact c802 h a230 hv
  have u11_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31465 h h0 hv a51 n103 a230 n240 a49
  have u12_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h a230 hv u11_114
  have u13_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 hv u11_114 u8_198 u9_289
  have u14_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c176 h hv u12_12
  have u15_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1393 h u13_309 hv
  have u16_254 : Q {1, 5, 7, 8} := by
    by_contra hv
    exact c1705 h u13_309 u8_198 hv u9_289 u2_319 u1_326 u0_329
  have u17_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c28135 h u13_309 hv a51
  have u18_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28195 h u13_309 hv a51 u10_54
  have u19_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28197 h u13_309 hv a51 u10_54
  have u20_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8393 h hv a51 u15_93
  have u21_57 : T {1, 5, 8} := by
    by_contra hv
    exact c853 h u16_254 hv
  have u22_10 : T {0, 2, 4} := by
    by_contra hv
    exact c20448 h u16_254 hv u12_12 u17_15
  have u23_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c41 h hv u18_3
  have u24_82 : T {2, 6, 9} := by
    by_contra hv
    exact c28124 h u13_309 u18_3 hv
  have u25_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c566 h hv u19_38
  have u26_33 : T {0, 6, 9} := by
    by_contra hv
    exact c28140 h u13_309 hv u19_38
  have u27_61 : ¬ T {1, 6, 9} := by
    intro hv
    exact c28131 h u13_309 u22_10 hv
  have u28_97 : ¬ T {3, 6, 9} := by
    intro hv
    exact c20425 h u16_254 u22_10 hv
  have u29_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8953 h hv u21_57 u24_82
  have u30_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21699 h hv u26_33 u21_57
  have u31_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6158 h hv u27_61 n103
  have u32_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2378 h hv u28_97 n103
  have u33_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c188 h hv u32_125 u31_152 n161 u14_164 n167 u20_168
  have u34_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c182 h hv u32_125 u31_152 u33_157 n161 u14_164 n167 u20_168
  have u35_112 : T {5, 6, 8} := by
    by_contra hv
    exact c17066 h a230 u34_13 hv
  have u36_11 : T {0, 2, 5} := by
    by_contra hv
    exact c17082 h a230 hv u12_12 u34_13
  have u37_14 : T {0, 2, 8} := by
    by_contra hv
    exact c17088 h a230 u12_12 u34_13 hv
  have u38_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c24623 h hv u3_2 u35_112
  have u39_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11883 h hv u4_37 u35_112
  have u40_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1885 h u6_121 u35_112 u11_114 hv
  have u41_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19183 h hv u5_9 u36_11 u37_14
  have u42_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c1092 h hv u33_157 u25_213 u30_263 n277 n283 u38_284
  have u43_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c357 h hv u23_136 u33_157 u29_172 n186 n192 u39_193
  have u44_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u6_121 hv u40_116
  exact c31281 h h0 u42_280 u41_245 u44_105 u43_189

theorem c31468 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 8} → ¬ T {1, 4, 6} → T {1, 3, 6} → ¬ T {4, 5, 8} → ¬ Q {1, 3, 6, 9} → ¬ Q {0, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → Q {1, 3, 4, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a114 n51 a46 n103 n237 n198 n289 a230 n240 n210
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u3_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u4_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h a230 hv
  have u5_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u0_121 hv a114
  have u6_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c17065 h a230 hv a114
  have u7_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8103 h hv u4_44 a114
  have u8_309 : Q {3, 5, 7, 8} := by
    by_contra hv
    exact c31450 h h0 hv a114 n198 n289
  have u9_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18326 h hv u6_12 n103
  have u10_254 : Q {1, 5, 7, 8} := by
    by_contra hv
    exact c1705 h u8_309 n198 hv n289 u3_319 u2_326 u1_329
  have u11_15 : T {0, 2, 9} := by
    by_contra hv
    exact c28134 h u8_309 hv n51
  have u12_23 : T {0, 4, 6} := by
    by_contra hv
    exact c28240 h u8_309 hv n51 u5_107
  have u13_72 : T {2, 4, 6} := by
    by_contra hv
    exact c28244 h u8_309 n51 hv u5_107
  have u14_70 : ¬ T {2, 3, 9} := by
    intro hv
    exact c20437 h u10_254 u12_23 hv
  have u15_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3485 h hv u13_72 a114
  have u16_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c1038 h hv u14_70
  have u17_234 : Q {1, 3, 5, 9} := by
    by_contra hv
    exact c728 h a230 u15_133 n210 hv n237 u9_239 n240
  have u18_45 : T {1, 3, 5} := by
    by_contra hv
    exact c675 h u17_234 hv
  have u19_168 : Q {0, 2, 7, 9} := by
    by_contra hv
    exact c31453 h h0 u17_234 u16_154 a230 u11_15 u8_309 u7_166 hv
  exact c8403 h u19_168 u4_44 u18_45 a46

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases095
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases095.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31469 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 3, 8, 9} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro n240 a49 n210
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u3_230 : Q {1, 3, 4, 9} := by
    by_contra hv
    exact c31437 h h0 hv n240 n210 a49
  have u4_44 : T {1, 3, 4} := by
    by_contra hv
    exact c660 h u3_230 hv
  have u5_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12333 h hv u1_37 u4_44 a49
  have u6_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24965 h hv u2_2 u4_44 a49
  have u7_289 : ¬ Q {2, 5, 7, 8} := by
    intro hv
    exact c25385 h hv u2_2 u4_44 a49
  have u8_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12193 h hv u1_37 u4_44 a49
  have u9_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12613 h hv u1_37 u4_44 a49
  have u10_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c31440 h h0 hv u3_230 a49
  have u11_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c31448 h hv u3_230 a49
  have u12_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c31447 h h0 u11_162 hv u10_237 u9_198 u8_195 u6_286 u5_196 u3_230 n240 n210
  have u13_46 : T {1, 3, 6} := by
    by_contra hv
    exact c31466 h h0 hv n240 a49 n210
  have u14_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c23705 h hv u2_2 u13_46 a49
  have u15_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c10933 h hv u1_37 u13_46 a49
  have u16_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c24547 h hv u2_2 u13_46 a49
  have u17_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11775 h hv u1_37 u13_46 a49
  have u18_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7425 h hv u4_44 u13_46 a49
  have u19_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25663 h hv u2_2 u4_44 u13_46
  have u20_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12891 h hv u1_37 u4_44 u13_46
  have u21_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8267 h hv u4_44 u13_46 a49
  have u22_51 : ¬ T {1, 4, 6} := by
    intro hv
    exact c31467 h h0 hv u21_167 u18_161 u17_192 u16_283 u15_186 u14_277 u12_103 u3_230 n240 a49
  have u23_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c31468 h h0 hv u22_51 u13_46 u12_103 u10_237 u9_198 u7_289 u3_230 n240 n210
  have u24_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1882 h u0_121 u12_103 u23_114 hv
  have u25_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1878 h u0_121 u12_103 hv u23_114
  have u26_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u24_116 u20_200 hv u19_291
  have u27_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c17067 h u3_230 hv u25_112
  exact c28414 h u26_311 u27_13 u22_51

theorem c31470 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 8, 9} → False := by
  classical
  intro n51 n185 n276 n189 n280 n195 n286 a240
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u5_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u6_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u7_64 : T {1, 8, 9} := by
    by_contra hv
    exact c952 h a240 hv
  have u8_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c757 h hv n51
  have u9_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c759 h hv n51
  have u10_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c761 h hv n51
  have u11_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c31261 h h0 n185 u9_241 hv n276
  have u12_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c1510 h hv n185 u9_241 n276 u4_316 u1_317 u0_318
  have u13_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31281 h h0 n280 u10_245 hv n189
  have u14_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c1570 h hv n189 u10_245 n280 u4_316 u3_322 u2_323
  have u15_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1802 h u6_121 u11_101 hv
  have u16_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8626 h hv n51 u11_101 u13_105
  have u17_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6490 h hv n51 u11_101 u13_105
  have u18_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6350 h hv n51 u11_101 u13_105
  have u19_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18468 h a240 hv u11_101
  have u20_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1810 h u6_121 u13_105 hv
  have u21_11 : T {0, 2, 5} := by
    by_contra hv
    exact c18464 h a240 hv u13_105
  have u22_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1832 h u6_121 u11_101 u13_105 hv
  have u23_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1937 h u6_121 hv u20_116 u15_120
  have u24_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21681 h hv u7_64 u20_116 u15_120
  have u25_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8939 h hv u7_64 u20_116 u15_120
  have u26_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27031 h hv u5_1 u21_11 u19_13
  have u27_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c18489 h a240 u21_11 hv u19_13
  have u28_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27171 h hv u5_1 u21_11 u19_13
  have u29_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c18485 h a240 hv u21_11 u19_13
  have u30_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1815 h u6_121 u22_107 hv
  have u31_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1820 h u6_121 u23_110 hv
  have u32_87 : ¬ T {3, 4, 6} := by
    intro hv
    exact c1292 h hv u25_171 u8_227 u24_262 u12_296 u14_300 u26_301 u28_302
  have u33_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c178 h hv u27_12
  have u34_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c180 h hv u27_12
  have u35_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c148 h hv u29_10
  have u36_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c150 h hv u29_10
  have u37_251 : Q {1, 5, 6, 7} := by
    by_contra hv
    exact c31378 h h0 n286 u31_111 hv n195
  have u38_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2644 h hv u32_87 u30_114
  have u39_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8342 h hv n51 u32_87 u11_101
  have u40_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7774 h hv n51 u32_87 u13_105
  have u41_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8482 h hv n51 u32_87 u11_101
  have u42_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7634 h hv n51 u32_87 u13_105
  have u43_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c31464 h u35_158 u16_169 hv u39_167 u18_153 u33_165 u42_162
  have u44_15 : T {0, 2, 9} := by
    by_contra hv
    exact c20028 h u37_251 u29_10 u43_14 hv
  exact c31451 h u40_163 u38_127 u36_159 u17_154 u44_15 u34_166 u41_168

private theorem c31471 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 2, 7} → T {5, 8, 9} → T {1, 4, 6} → Q {1, 3, 8, 9} → False := by
  classical
  intro a13 a116 a51 a240
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u1_121 hv a116
  have u3_11 : T {0, 2, 5} := by
    by_contra hv
    exact c18464 h a240 hv u2_105
  have u4_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19163 h hv u0_9 a116
  have u5_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h a240 hv
  have u6_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c18469 h a240 a13 hv
  have u7_241 : ¬ Q {1, 4, 5, 6} := by
    intro hv
    exact c18605 h hv a13 u5_100
  have u8_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16645 h hv a13 a116
  have u9_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19323 h hv u0_9 u3_11 a13
  have u10_247 : ¬ Q {1, 4, 6, 9} := by
    intro hv
    exact c19463 h hv u0_9 u3_11 a13
  have u11_120 : T {7, 8, 9} := by
    by_contra hv
    exact c1802 h u1_121 u6_101 hv
  have u12_212 : ¬ Q {1, 2, 4, 6} := by
    intro hv
    exact c14681 h hv u5_100 a116 u11_120
  have u13_135 : ¬ Q {0, 1, 4, 6} := by
    intro hv
    exact c3901 h hv u5_100 a116 u11_120
  exact c752 h a51 u13_135 u12_212 u8_227 u7_241 u4_245 u9_246 u10_247

theorem c31472 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 8, 9} → ¬ T {5, 7, 8} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a116 n114 a49 n210
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u2_121 hv n114
  have u4_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31469 h h0 hv a49 n210
  have u5_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u4_240 hv
  have u6_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24967 h hv u1_2 u5_48 a49
  have u7_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12195 h hv u0_37 u5_48 a49
  have u8_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24127 h hv u1_2 u5_48 a49
  have u9_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11355 h hv u0_37 u5_48 a49
  have u10_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23567 h hv u1_2 u5_48 a49
  have u11_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10795 h hv u0_37 u5_48 a49
  have u12_51 : T {1, 4, 6} := by
    by_contra hv
    exact c31470 h h0 hv u11_185 u10_276 u9_189 u8_280 u7_195 u6_286 u4_240
  have u13_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u2_121 hv a116
  have u14_11 : T {0, 2, 5} := by
    by_contra hv
    exact c18464 h u4_240 hv u13_105
  have u15_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c31471 h h0 hv a116 u12_51 u4_240
  have u16_101 : T {4, 5, 6} := by
    by_contra hv
    exact c18468 h u4_240 u15_13 hv
  have u17_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1803 h u2_121 u16_101 hv
  have u18_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1835 h u2_121 u16_101 hv u3_107
  have u19_108 : T {4, 7, 8} := by
    by_contra hv
    exact c1920 h u2_121 hv n114 u17_120
  have u20_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1924 h u2_121 n114 hv u17_120
  have u21_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31269 h h0 u11_185 hv u17_120
  have u22_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17626 h hv u15_13 u18_106
  have u23_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c18045 h hv u14_11 u19_108
  have u24_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1809 h u2_121 hv u20_117
  have u25_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c17063 h hv u14_11 u20_117
  have u26_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c18561 h u4_240 u21_71 u16_101 hv
  have u27_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3483 h hv u21_71 u20_117
  have u28_12 : T {0, 2, 6} := by
    by_contra hv
    exact c18466 h u4_240 hv u26_102
  have u29_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1828 h u2_121 u26_102 hv u24_104
  have u30_239 : Q {1, 3, 7, 9} := by
    by_contra hv
    exact c736 h u4_240 u27_133 n210 u25_230 u22_234 u23_237 hv
  exact c18327 h u30_239 u28_12 u29_103

theorem c31473 (h : TenSystem T Q) :
    ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 2, 8, 9} → T {0, 2, 9} → False := by
  classical
  intro n166 n159 n163 n127 n154 n169 a15
  have u0_168 : Q {0, 2, 7, 9} := by
    by_contra hv
    exact c212 h a15 n127 n154 n159 n163 n166 hv n169
  exact c224 h u0_168 n127 n154 n159 n163 n166 n169

theorem c31474 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 2, 6} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 8, 9} → ¬ Q {0, 1, 2, 8} → T {3, 4, 7} → ¬ Q {0, 2, 3, 9} → T {1, 4, 7} → T {0, 2, 7} → ¬ T {4, 7, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 8, 9} → False := by
  classical
  intro a12 n167 n162 n127 n169 n126 a88 n154 a52 a13 n109 n163 n153 n195 n286 a240
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c18487 h a240 hv a12 a13
  have u2_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c18467 h a240 a12 hv
  have u3_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c148 h hv u1_10
  have u4_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c150 h hv u1_10
  have u5_111 : T {5, 6, 7} := by
    by_contra hv
    exact c18462 h a240 u1_10 hv
  have u6_108 : T {4, 7, 8} := by
    by_contra hv
    exact c1842 h u0_121 u2_102 hv n109
  have u7_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c207 h hv n126 n153 u3_158 n162 n167 n169
  have u8_251 : Q {1, 5, 6, 7} := by
    by_contra hv
    exact c31378 h h0 n286 u5_111 hv n195
  have u9_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8205 h hv a52 a88 u6_108
  have u10_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c31464 h u3_158 n169 hv n167 n153 u7_165 n162
  have u11_15 : T {0, 2, 9} := by
    by_contra hv
    exact c20028 h u8_251 u1_10 u10_14 hv
  exact c31473 h u9_166 u4_159 n163 n127 n154 n169 u11_15

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases096
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases096.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31475 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 8, 9} → ¬ Q {0, 2, 3, 9} → Q {3, 4, 6, 7} → T {1, 6, 7} → T {1, 4, 7} → T {0, 2, 7} → ¬ T {4, 7, 9} → ¬ Q {0, 2, 5, 9} → ¬ T {0, 2, 5} → ¬ Q {0, 2, 3, 8} → ¬ T {4, 6, 8} → ¬ Q {0, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → Q {1, 3, 8, 9} → False := by
  classical
  intro n167 n162 n127 n169 n154 a300 a59 a52 a13 n109 n163 n11 n153 n106 n195 n286 a240
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_115 : T {5, 7, 9} := by
    by_contra hv
    exact c1812 h u0_121 n106 hv
  have u2_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h a300 hv
  have u3_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2505 h hv u2_87 u1_115
  have u4_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1419 h a300 hv
  have u5_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h a300 hv
  have u6_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c31474 h h0 hv n167 n162 n127 n169 u3_126 u5_88 n154 a52 a13 n109 n163 n153 n195 n286 a240
  have u7_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c178 h hv u6_12
  have u8_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c180 h hv u6_12
  have u9_102 : T {4, 5, 7} := by
    by_contra hv
    exact c18466 h a240 u6_12 hv
  have u10_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c203 h hv u3_126 n153 n162 u7_165 n167 n169
  have u11_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c31464 h u10_158 n169 hv n167 n153 u7_165 n162
  have u12_119 : ¬ T {6, 8, 9} := by
    intro hv
    exact c1805 h u0_121 u9_102 hv
  have u13_15 : T {0, 2, 9} := by
    by_contra hv
    exact c26896 h a300 n11 u11_14 hv
  have u14_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1906 h u0_121 n106 hv u12_119
  have u15_159 : Q {0, 2, 4, 9} := by
    by_contra hv
    exact c31473 h u8_166 hv n163 n127 n154 n169 u13_15
  exact c7241 h u15_159 a59 u4_95 u14_117

theorem c31476 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 7, 8} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro n114 a49 n210
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u4_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u5_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u6_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31469 h h0 hv a49 n210
  have u7_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u6_240 hv
  have u8_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24967 h hv u1_2 u7_48 a49
  have u9_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12195 h hv u0_37 u7_48 a49
  have u10_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24127 h hv u1_2 u7_48 a49
  have u11_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11355 h hv u0_37 u7_48 a49
  have u12_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23567 h hv u1_2 u7_48 a49
  have u13_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10795 h hv u0_37 u7_48 a49
  have u14_51 : T {1, 4, 6} := by
    by_contra hv
    exact c31470 h h0 hv u13_185 u12_276 u11_189 u10_280 u9_195 u8_286 u6_240
  have u15_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u2_121 hv n114
  have u16_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c31472 h h0 hv n114 a49 n210
  have u17_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u2_121 hv u16_116
  have u18_112 : T {5, 6, 8} := by
    by_contra hv
    exact c1884 h u2_121 hv n114 u16_116
  have u19_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1837 h u2_121 u17_105 hv u15_107
  have u20_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c1833 h u2_121 hv u17_105 u15_107
  have u21_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u10_280 hv u17_105 u11_189
  have u22_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6355 h hv u14_51 u17_105 u15_107
  have u23_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c18465 h u6_240 hv u17_105
  have u24_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7689 h hv u7_48 u17_105
  have u25_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u2_121 hv u18_112
  have u26_13 : T {0, 2, 7} := by
    by_contra hv
    exact c18468 h u6_240 hv u20_101
  have u27_52 : T {1, 4, 7} := by
    by_contra hv
    exact c776 h u21_245 hv
  have u28_59 : T {1, 6, 7} := by
    by_contra hv
    exact c879 h u21_245 hv
  have u29_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c1566 h u21_245 u11_189 u10_280 hv u5_316 u4_322 u3_323
  have u30_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6427 h hv u27_52 u18_112
  have u31_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h u29_300 hv
  have u32_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h u29_300 hv
  have u33_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8625 h hv u14_51 u31_87 u17_105
  have u34_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2647 h hv u32_88 u18_112
  have u35_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c8345 h hv u14_51 u31_87 u15_107
  have u36_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7549 h hv a49 u17_105
  exact c31475 h h0 u35_167 u36_162 u34_127 u33_169 u30_154 u29_300 u28_59 u27_52 u26_13 u25_109 u24_163 u23_11 u22_153 u19_106 u9_195 u8_286 u6_240

private theorem c31477 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 2, 7} → ¬ Q {1, 3, 5, 8} → T {0, 2, 4} → ¬ Q {0, 2, 4, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 6, 7} → ¬ Q {3, 4, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 8, 9} → T {3, 4, 6} → ¬ Q {0, 2, 5, 8} → ¬ Q {1, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ T {4, 6, 9} → T {1, 4, 6} → Q {1, 3, 8, 9} → False := by
  classical
  intro a13 n233 a10 n158 n218 n177 n268 n141 n126 n153 n164 n298 n243 n157 n169 a87 n162 n256 n311 n107 a51 a240
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h a240 hv
  have u4_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7411 h hv a51 u3_100
  have u5_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c18469 h a240 a13 hv
  have u6_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27871 h hv u0_1 a10 a13
  have u7_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20163 h hv u1_9 a10 a13
  have u8_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c18487 h a240 a10 hv a13
  have u9_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1834 h u2_121 u5_101 hv n107
  have u10_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c1394 h hv n177 n233 n268 n298 u6_307 n311
  have u11_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv n177 n233 n268 n298 u6_307 u10_309 n311
  have u12_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c854 h hv n141 n218 n233 n243 u7_252 n256
  have u13_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c842 h hv n141 n218 n233 n243 u7_252 u12_254 n256
  have u14_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c178 h hv u8_12
  have u15_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8485 h hv a51 a87 u9_106
  have u16_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2372 h hv u11_93 n107
  have u17_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6152 h hv u13_57 n107
  have u18_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c209 h hv n126 n153 n158 n162 u14_165 n169
  exact c182 h a13 u16_125 u17_152 n157 u4_161 n164 u18_167 u15_168

theorem c31478 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → T {4, 6, 7} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a112 a105 a49 n210
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u2_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u5_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u6_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u7_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u8_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31469 h h0 hv a49 n210
  have u9_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u8_240 hv
  have u10_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24967 h hv u6_2 u9_48 a49
  have u11_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12195 h hv u5_37 u9_48 a49
  have u12_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24127 h hv u6_2 u9_48 a49
  have u13_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11355 h hv u5_37 u9_48 a49
  have u14_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23567 h hv u6_2 u9_48 a49
  have u15_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10795 h hv u5_37 u9_48 a49
  have u16_51 : T {1, 4, 6} := by
    by_contra hv
    exact c31470 h h0 hv u15_185 u14_276 u13_189 u12_280 u11_195 u10_286 u8_240
  have u17_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u12_280 hv a105 u13_189
  have u18_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c1566 h u17_245 u13_189 u12_280 hv u2_316 u3_322 u4_323
  have u19_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h u18_300 hv
  have u20_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8625 h hv u16_51 u19_87 a105
  have u21_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1419 h u18_300 hv
  have u22_59 : T {1, 6, 7} := by
    by_contra hv
    exact c879 h u17_245 hv
  have u23_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c18465 h u8_240 hv a105
  have u24_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7549 h hv a49 a105
  have u25_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20703 h hv u1_9 a105
  have u26_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28403 h hv u0_1 a105
  have u27_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1811 h u7_121 a105 hv
  have u28_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31476 h h0 hv a49 n210
  have u29_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u7_121 hv u28_114
  have u30_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h u8_240 hv
  have u31_64 : T {1, 8, 9} := by
    by_contra hv
    exact c952 h u8_240 hv
  have u32_109 : ¬ T {4, 7, 9} := by
    intro hv
    exact c1819 h u7_121 hv a112
  have u33_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6849 h hv a49 a112
  have u34_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1879 h u7_121 hv a112 u28_114
  have u35_110 : T {4, 8, 9} := by
    by_contra hv
    exact c1860 h u7_121 u29_107 u32_109 hv
  have u36_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1854 h u7_121 hv u29_107 u32_109
  have u37_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c1535 h hv u34_103
  have u38_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1539 h hv u34_103
  have u39_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u7_121 u34_103 hv
  have u40_111 : ¬ T {5, 6, 7} := by
    intro hv
    exact c1821 h u7_121 u35_110 hv
  have u41_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7955 h hv u31_64 u30_100 u35_110
  have u42_117 : ¬ T {6, 7, 8} := by
    intro hv
    exact c1809 h u7_121 u36_104 hv
  have u43_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6297 h hv u22_59 u36_104
  have u44_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2517 h hv u21_95 u36_104
  have u45_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4725 h hv u21_95 a105 u39_118
  have u46_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22505 h hv u22_59 a105 u39_118
  have u47_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9763 h hv u22_59 a105 u39_118
  have u48_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15505 h hv u21_95 a105 u39_118
  have u49_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7101 h hv u22_59 u21_95 u39_118
  have u50_10 : T {0, 2, 4} := by
    by_contra hv
    exact c18462 h u8_240 hv u40_111
  have u51_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c17062 h hv u23_11 u42_117
  have u52_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18323 h hv u50_10 a112
  have u53_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17483 h hv u50_10 u39_118
  have u54_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c18043 h hv u50_10 u28_114
  have u55_13 : ¬ T {0, 2, 7} := by
    intro hv
    exact c31477 h h0 hv u53_233 u50_10 u49_158 u48_218 u47_177 u46_268 u45_141 u44_126 u43_153 u41_164 u38_298 u37_243 u33_157 u20_169 u19_87 u24_162 u25_256 u26_311 u29_107 u16_51 u8_240
  have u56_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c193 h hv u55_13
  have u57_101 : T {4, 5, 6} := by
    by_contra hv
    exact c18468 h u8_240 u55_13 hv
  have u58_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c207 h hv u44_126 u43_153 u49_158 u24_162 u56_167 u20_169
  have u59_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c31464 h u49_158 u20_169 hv u56_167 u43_153 u58_165 u24_162
  have u60_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1803 h u7_121 u57_101 hv
  have u61_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1831 h u7_121 u57_101 a105 hv
  have u62_23 : ¬ T {0, 4, 6} := by
    intro hv
    exact c18567 h u8_240 hv u57_101 a105
  have u63_15 : T {0, 2, 9} := by
    by_contra hv
    exact c26896 h u18_300 u23_11 u59_14 hv
  have u64_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31269 h h0 u15_185 hv u60_120
  have u65_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17626 h hv u55_13 u61_106
  have u66_77 : T {2, 5, 7} := by
    by_contra hv
    exact c18472 h u8_240 u62_23 hv
  have u67_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c26875 h u18_300 u63_15 hv
  have u68_133 : Q {0, 1, 3, 9} := by
    by_contra hv
    exact c736 h u8_240 hv n210 u51_230 u65_234 u54_237 u52_239
  have u69_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c3515 h u68_133 u64_71 u66_77 hv
  exact c26984 h u18_300 u67_57 u69_78 u27_116

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases097
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases097.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31479 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 2, 7} → T {4, 6, 7} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro n13 a105 a49 n210
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31476 h h0 hv a49 n210
  have u3_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31469 h h0 hv a49 n210
  have u4_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31478 h h0 hv a105 a49 n210
  have u5_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1818 h u1_121 hv u4_112
  have u6_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c1841 h u1_121 hv a105 u5_109
  have u7_12 : T {0, 2, 6} := by
    by_contra hv
    exact c18466 h u3_240 hv u6_102
  have u8_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c17065 h hv u7_12 u2_114
  have u9_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1811 h u1_121 a105 hv
  have u10_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1880 h u1_121 hv u4_112 u9_116
  have u11_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18327 h hv u7_12 u10_103
  have u12_11 : ¬ T {0, 2, 5} := by
    intro hv
    exact c18465 h u3_240 hv a105
  have u13_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1845 h u1_121 a105 hv u5_109
  have u14_237 : ¬ Q {1, 3, 6, 9} := by
    intro hv
    exact c18044 h hv u12_11 u13_108
  have u15_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u3_240 hv
  have u16_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10795 h hv u0_37 u15_48 a49
  have u17_101 : T {4, 5, 6} := by
    by_contra hv
    exact c18468 h u3_240 n13 hv
  have u18_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1803 h u1_121 u17_101 hv
  have u19_106 : ¬ T {4, 6, 8} := by
    intro hv
    exact c1831 h u1_121 u17_101 a105 hv
  have u20_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1922 h u1_121 u13_108 hv u18_120
  have u21_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31269 h h0 u16_185 hv u18_120
  have u22_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17626 h hv n13 u19_106
  have u23_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3483 h hv u21_71 u20_117
  exact c736 h u3_240 u23_133 n210 u8_230 u22_234 u14_237 u11_239

private theorem c31480 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 7} → T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a105 a49 n210
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u3_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u4_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u5_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u6_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u7_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31476 h h0 hv a49 n210
  have u8_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u6_121 hv u7_114
  have u9_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31469 h h0 hv a49 n210
  have u10_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h u9_240 hv
  have u11_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u9_240 hv
  have u12_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24967 h hv u1_2 u11_48 a49
  have u13_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12195 h hv u0_37 u11_48 a49
  have u14_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24127 h hv u1_2 u11_48 a49
  have u15_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11355 h hv u0_37 u11_48 a49
  have u16_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23567 h hv u1_2 u11_48 a49
  have u17_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10795 h hv u0_37 u11_48 a49
  have u18_51 : T {1, 4, 6} := by
    by_contra hv
    exact c31470 h h0 hv u17_185 u16_276 u15_189 u14_280 u13_195 u12_286 u9_240
  have u19_161 : ¬ Q {0, 2, 5, 7} := by
    intro hv
    exact c7411 h hv u18_51 u10_100
  have u20_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1811 h u6_121 a105 hv
  have u21_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20703 h hv u5_9 a105
  have u22_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7549 h hv a49 a105
  have u23_245 : Q {1, 4, 6, 7} := by
    by_contra hv
    exact c31281 h h0 u14_280 hv a105 u15_189
  have u24_52 : T {1, 4, 7} := by
    by_contra hv
    exact c776 h u23_245 hv
  have u25_300 : Q {3, 4, 6, 7} := by
    by_contra hv
    exact c1566 h u23_245 u15_189 u14_280 hv u4_316 u3_322 u2_323
  have u26_87 : T {3, 4, 6} := by
    by_contra hv
    exact c1301 h u25_300 hv
  have u27_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1316 h u25_300 hv
  have u28_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8625 h hv u18_51 u26_87 a105
  have u29_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c31478 h h0 hv a105 a49 n210
  have u30_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c1670 h hv u29_112
  have u31_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1818 h u6_121 hv u29_112
  have u32_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1880 h u6_121 hv u29_112 u20_116
  have u33_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1845 h u6_121 a105 hv u31_109
  have u34_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c1841 h u6_121 hv a105 u31_109
  have u35_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6363 h hv u24_52 a105 u31_109
  have u36_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15489 h hv u27_88 a105 u31_109
  have u37_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2583 h hv u27_88 a105 u31_109
  have u38_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4709 h hv u27_88 a105 u31_109
  have u39_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c8065 h hv u24_52 u27_88 u31_109
  have u40_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7829 h hv a49 u32_103
  have u41_113 : T {5, 6, 9} := by
    by_contra hv
    exact c1816 h u6_121 u33_108 hv
  have u42_12 : T {0, 2, 6} := by
    by_contra hv
    exact c18466 h u9_240 hv u34_102
  have u43_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6847 h hv u11_48 u41_113
  have u44_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17485 h hv u42_12 u31_109
  have u45_13 : T {0, 2, 7} := by
    by_contra hv
    exact c31479 h h0 hv a105 a49 n210
  have u46_101 : ¬ T {4, 5, 6} := by
    intro hv
    exact c18469 h u9_240 u45_13 hv
  have u47_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c18487 h u9_240 hv u42_12 u45_13
  have u48_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c18903 h hv u5_9 u42_12 u45_13
  have u49_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1834 h u6_121 u46_101 hv u8_107
  have u50_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c148 h hv u47_10
  have u51_254 : ¬ Q {1, 5, 7, 8} := by
    intro hv
    exact c854 h hv u38_141 u36_218 u44_233 u48_243 u30_252 u21_256
  have u52_57 : ¬ T {1, 5, 8} := by
    intro hv
    exact c842 h hv u38_141 u36_218 u44_233 u48_243 u30_252 u51_254 u21_256
  have u53_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8485 h hv u18_51 u26_87 u49_106
  have u54_167 : ¬ Q {0, 2, 7, 8} := by
    intro hv
    exact c209 h hv u37_126 u35_153 u50_158 u22_162 u39_165 u28_169
  have u55_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6152 h hv u52_57 u8_107
  have u56_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c184 h hv u55_152 u43_157 u19_161 u40_164 u54_167 u53_168
  exact c182 h u45_13 u56_125 u55_152 u43_157 u19_161 u40_164 u54_167 u53_168

theorem c31481 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 9} → ¬ Q {1, 2, 3, 9} → False := by
  classical
  intro a49 n210
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u5_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u6_240 : Q {1, 3, 8, 9} := by
    by_contra hv
    exact c31469 h h0 hv a49 n210
  have u7_48 : T {1, 3, 8} := by
    by_contra hv
    exact c720 h u6_240 hv
  have u8_64 : T {1, 8, 9} := by
    by_contra hv
    exact c952 h u6_240 hv
  have u9_100 : T {3, 8, 9} := by
    by_contra hv
    exact c1490 h u6_240 hv
  have u10_286 : ¬ Q {2, 5, 6, 7} := by
    intro hv
    exact c24967 h hv u5_2 u7_48 a49
  have u11_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12195 h hv u0_37 u7_48 a49
  have u12_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24127 h hv u5_2 u7_48 a49
  have u13_186 : ¬ Q {0, 4, 5, 7} := by
    intro hv
    exact c10935 h hv u0_37 u7_48 a49
  have u14_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11355 h hv u0_37 u7_48 a49
  have u15_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23567 h hv u5_2 u7_48 a49
  have u16_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10795 h hv u0_37 u7_48 a49
  have u17_51 : T {1, 4, 6} := by
    by_contra hv
    exact c31470 h h0 hv u16_185 u15_276 u14_189 u12_280 u11_195 u10_286 u6_240
  have u18_114 : T {5, 7, 8} := by
    by_contra hv
    exact c31476 h h0 hv a49 n210
  have u19_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u1_121 hv u18_114
  have u20_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c31480 h h0 hv a49 n210
  have u21_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1810 h u1_121 u20_105 hv
  have u22_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1836 h u1_121 u20_105 hv u19_107
  have u23_11 : T {0, 2, 5} := by
    by_contra hv
    exact c18464 h u6_240 hv u20_105
  have u24_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1832 h u1_121 hv u20_105 u19_107
  have u25_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6975 h hv u8_64 u9_100 u21_116
  have u26_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1883 h u1_121 hv u18_114 u21_116
  have u27_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c1885 h u1_121 hv u18_114 u21_116
  have u28_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1813 h u1_121 u22_106 hv
  have u29_199 : ¬ Q {0, 5, 7, 9} := by
    intro hv
    exact c12723 h hv u0_37 u22_106
  have u30_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c10587 h hv u17_51 u24_101 u22_106
  have u31_168 : ¬ Q {0, 2, 7, 9} := by
    intro hv
    exact c8487 h hv u17_51 u24_101 u22_106
  have u32_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1803 h u1_121 u24_101 hv
  have u33_204 : ¬ Q {0, 7, 8, 9} := by
    intro hv
    exact c13423 h hv u0_37 u24_101
  have u34_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 u16_185 hv u24_101 u15_276
  have u35_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c1533 h hv u26_103
  have u36_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1806 h u1_121 u26_103 hv
  have u37_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c1668 h hv u27_112
  have u38_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31269 h h0 u16_185 hv u32_120
  have u39_50 : T {1, 4, 5} := by
    by_contra hv
    exact c744 h u34_241 hv
  have u40_55 : T {1, 5, 6} := by
    by_contra hv
    exact c819 h u34_241 hv
  have u41_296 : Q {3, 4, 5, 6} := by
    by_contra hv
    exact c1506 h u34_241 u16_185 u15_276 hv u2_316 u3_317 u4_318
  have u42_76 : ¬ T {2, 5, 6} := by
    intro hv
    exact c18531 h u6_240 u23_11 u38_71 hv
  have u43_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c18555 h u6_240 hv u38_71 u24_101
  have u44_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c18561 h u6_240 u38_71 u24_101 hv
  have u45_77 : ¬ T {2, 5, 7} := by
    intro hv
    exact c18533 h u6_240 u23_11 u38_71 hv
  have u46_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13015 h hv a49 u38_71
  have u47_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c13155 h hv u7_48 u38_71
  have u48_86 : T {3, 4, 5} := by
    by_contra hv
    exact c1284 h u41_296 hv
  have u49_91 : T {3, 5, 6} := by
    by_contra hv
    exact c1359 h u41_296 hv
  have u50_24 : T {0, 4, 7} := by
    by_contra hv
    exact c18474 h u6_240 hv u42_76
  have u51_80 : T {2, 6, 7} := by
    by_contra hv
    exact c18470 h u6_240 u43_22 hv
  have u52_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u1_121 u44_102 hv
  have u53_104 : T {4, 5, 9} := by
    by_contra hv
    exact c1828 h u1_121 u44_102 u26_103 hv
  have u54_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1872 h u1_121 u44_102 hv u28_115
  have u55_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5142 h hv u45_77 u44_102 u28_115
  have u56_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10184 h hv u45_77 u44_102 u28_115
  have u57_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5535 h hv u38_71 u48_86 u24_101
  have u58_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c8057 h hv u39_50 u48_86 u53_104
  have u59_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13399 h hv u39_50 u38_71 u48_86
  have u60_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7075 h hv u40_55 u49_91 u54_111
  have u61_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c4163 h hv u51_80 u54_111 u36_118
  have u62_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9205 h hv u51_80 u54_111 u36_118
  have u63_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c9079 h hv u8_64 u21_116 u52_119
  have u64_136 : ¬ Q {0, 1, 4, 7} := by
    intro hv
    exact c4041 h hv u9_100 u21_116 u52_119
  have u65_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12023 h hv u0_37 u54_111
  have u66_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c475 h hv u55_144 u58_165 u56_180 u37_196 u46_201 u59_203
  have u67_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c520 h hv u57_147 u31_168 u30_183 u29_199 u47_202 u33_204
  have u68_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c374 h hv u61_137 u60_158 u62_173 u35_187 u66_190 u65_194
  exact c347 h u50_24 u64_136 u25_157 u63_172 u13_186 u14_189 u68_192 u67_193

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases098
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases098.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31485 (h : TenSystem T Q) :
    ¬ Q {0, 3, 5, 9} → T {0, 3, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 3, 4, 9} → False := by
  classical
  intro n178 a21 n183 n184 n133 n154 n174
  have u0_181 : Q {0, 3, 6, 9} := by
    by_contra hv
    exact c302 h a21 n133 n154 n174 n178 hv n183 n184
  exact c312 h u0_181 n133 n154 n174 n178 n183 n184

theorem c31487 (h : TenSystem T Q) :
    ¬ Q {0, 3, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 2, 4, 6} → T {0, 4, 6} → ¬ Q {0, 4, 6, 9} → False := by
  classical
  intro n171 n185 n189 n135 n156 a23 n191
  have u0_190 : Q {0, 4, 6, 8} := by
    by_contra hv
    exact c332 h a23 n135 n156 n171 n185 n189 hv n191
  exact c344 h u0_190 n135 n156 n171 n185 n189 n191

theorem c31500 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 6, 7, 9} → ¬ Q {3, 6, 7, 9} → T {6, 7, 9} → ¬ Q {0, 6, 7, 9} → False := by
  classical
  intro n258 n313 a118 n202
  have u0_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u1_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u3_293 : Q {2, 6, 7, 9} := by
    by_contra hv
    exact c1757 h a118 n202 n258 hv n313 u0_323 u1_327 u2_330
  exact c1763 h u3_293 n202 n258 n313 u0_323 u1_327 u2_330

private theorem c31503 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 5, 8} → T {2, 4, 5} → Q {1, 6, 7, 9} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n29 a71 a258 a313 a304
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u2_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c5031 h hv a71 u1_99
  have u3_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c28689 h a313 hv a71
  have u4_63 : T {1, 7, 9} := by
    by_contra hv
    exact c943 h a258 hv
  have u5_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10081 h hv u4_63 a71
  have u6_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u7_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c8095 h hv u4_63 u1_99 u6_109
  have u8_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12303 h hv u0_37 u6_109
  have u9_38 : T {1, 2, 4} := by
    by_contra hv
    exact c28700 h a313 n29 hv
  have u10_65 : T {2, 3, 4} := by
    by_contra hv
    exact c21000 h a258 n29 hv
  have u11_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27478 h a304 u3_7 n29 hv
  have u12_203 : ¬ Q {0, 6, 8, 9} := by
    intro hv
    exact c13351 h hv u9_38 u10_65 a71
  have u13_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13071 h hv u9_38 u10_65 a71
  have u14_190 : Q {0, 4, 6, 8} := by
    by_contra hv
    exact c31309 h u8_196 u12_203 u7_165 u13_201 hv u5_180 u11_32
  exact c475 h u14_190 u2_144 u7_165 u5_180 u8_196 u13_201 u12_203

private theorem c31504 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 4, 5} → ¬ Q {0, 2, 4, 8} → Q {1, 6, 7, 9} → Q {3, 6, 7, 9} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → ¬ Q {1, 7, 8, 9} → ¬ Q {1, 2, 5, 8} → ¬ Q {0, 1, 2, 5} → Q {3, 4, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {0, 4, 5, 8} → False := by
  classical
  intro a71 n158 a258 a313 n105 n107 n260 n218 n123 a304 n255 n239 n187
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u2_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c20995 h a258 hv a71
  have u3_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c28689 h a313 hv a71
  have u4_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c292 h hv u2_20
  have u5_219 : ¬ Q {1, 2, 5, 9} := by
    intro hv
    exact c15528 h hv u2_20 n105
  have u6_217 : ¬ Q {1, 2, 5, 7} := by
    intro hv
    exact c15246 h hv u2_20 n107
  have u7_137 : ¬ Q {0, 1, 4, 8} := by
    intro hv
    exact c97 h hv u3_7
  have u8_76 : T {2, 5, 6} := by
    by_contra hv
    exact c27428 h a304 u3_7 hv
  have u9_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31503 h h0 hv a71 a258 a313 a304
  have u10_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28701 h a313 u9_29 hv
  have u11_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u9_29 hv
  have u12_65 : ¬ T {2, 3, 4} := by
    intro hv
    exact c21001 h a258 u9_29 hv
  have u13_211 : ¬ Q {1, 2, 4, 5} := by
    intro hv
    exact c562 h hv u10_38
  have u14_216 : ¬ Q {1, 2, 5, 6} := by
    intro hv
    exact c594 h hv u11_40
  have u15_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5442 h hv u12_65 u1_112
  have u16_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c576 h hv n123 u13_211 u14_216 u6_217 n218 u5_219
  have u17_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c572 h hv n123 u16_206 u13_211 u14_216 u6_217 n218 u5_219
  have u18_25 : T {0, 4, 8} := by
    by_contra hv
    exact c28698 h a313 hv u17_39
  have u19_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27440 h a304 hv u17_39
  have u20_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16281 h hv u18_25 u9_29 u19_32
  have u21_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c21039 h a258 hv u18_25 u9_29
  have u22_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c944 h a258 u15_147 u20_224 n239 hv n255 n260
  have u23_55 : T {1, 5, 6} := by
    by_contra hv
    exact c27434 h a304 u21_14 hv
  have u24_91 : T {3, 5, 6} := by
    by_contra hv
    exact c19728 h u22_249 u21_14 hv
  have u25_192 : ¬ Q {0, 4, 7, 8} := by
    intro hv
    exact c11859 h hv u23_55 u8_76 u24_91
  have u26_194 : ¬ Q {0, 4, 8, 9} := by
    intro hv
    exact c12139 h hv u23_55 u8_76 u24_91
  exact c31431 h u4_173 u7_137 n187 u26_194 u25_192 u18_25 n158

theorem c31505 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 6, 7, 9} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 3, 7, 9} → T {6, 7, 9} → False := by
  classical
  intro a258 a313 a304 n255 n239 a118
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u4_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1425 h a313 hv
  have u5_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1807 h u2_121 hv a118
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u3_1 hv
  have u7_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1880 h u2_121 u5_103 u6_112 hv
  have u8_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u2_121 hv u7_116
  have u9_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1878 h u2_121 u5_103 u6_112 hv
  have u10_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u2_121 hv u9_114
  have u11_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u12_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u2_121 u11_109 a118 hv
  have u13_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c1790 h hv u12_120
  have u14_287 : ¬ Q {2, 5, 6, 8} := by
    intro hv
    exact c25043 h hv u1_2 u11_109
  have u15_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u16_218 : ¬ Q {1, 2, 5, 8} := by
    intro hv
    exact c15521 h hv u15_99 u11_109 a118
  have u17_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2207 h hv u15_99 u11_109 a118
  have u18_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11043 h hv u0_37 a118
  have u19_59 : T {1, 6, 7} := by
    by_contra hv
    exact c885 h a258 hv
  have u20_63 : T {1, 7, 9} := by
    by_contra hv
    exact c943 h a258 hv
  have u21_158 : ¬ Q {0, 2, 4, 8} := by
    intro hv
    exact c7101 h hv u19_59 u4_95 a118
  have u22_165 : ¬ Q {0, 2, 6, 8} := by
    intro hv
    exact c8095 h hv u20_63 u15_99 u11_109
  have u23_71 : ¬ T {2, 4, 5} := by
    intro hv
    exact c31504 h h0 hv u21_158 a258 a313 u8_105 u10_107 u13_260 u16_218 u17_123 a304 n255 n239 u18_187
  have u24_7 : T {0, 1, 8} := by
    by_contra hv
    exact c28688 h a313 hv u23_71
  have u25_50 : T {1, 4, 5} := by
    by_contra hv
    exact c28804 h a313 hv u23_71 u5_103
  have u26_22 : T {0, 4, 5} := by
    by_contra hv
    exact c21100 h a258 hv u23_71 u5_103
  have u27_86 : T {3, 4, 5} := by
    by_contra hv
    exact c21104 h a258 u23_71 hv u5_103
  have u28_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28707 h a313 u3_1 hv u24_7
  have u29_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c15811 h hv u26_22 u15_99
  have u30_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22811 h hv u26_22 u20_63
  have u31_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26139 h hv u26_22 u25_50 u27_86
  have u32_292 : ¬ Q {2, 6, 7, 8} := by
    intro hv
    exact c25859 h hv u26_22 u25_50 u27_86
  have u33_81 : T {2, 6, 8} := by
    by_contra hv
    exact c27424 h a304 u28_4 hv
  have u34_281 : ¬ Q {2, 4, 6, 8} := by
    intro hv
    exact c1210 h hv u22_165 u29_221 u30_271 u14_287 u32_292 u31_294
  exact c1202 h u33_81 u22_165 u29_221 u30_271 u34_281 u14_287 u32_292 u31_294

theorem c31506 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {2, 4, 5} → ¬ Q {1, 6, 7, 9} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n71 n258 a313 a304
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u3_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u4_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u0_121 u2_109 hv u3_118
  have u5_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1812 h u0_121 hv u4_115
  have u6_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c1715 h hv u4_115
  have u7_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u0_121 u2_109 u3_118 hv
  have u8_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u0_121 hv u7_120
  have u9_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c1790 h hv u7_120
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c28683 h a313 u1_1 hv
  have u11_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c1059 h hv n71
  have u12_7 : T {0, 1, 8} := by
    by_contra hv
    exact c28688 h a313 hv n71
  have u13_50 : T {1, 4, 5} := by
    by_contra hv
    exact c28804 h a313 hv n71 u10_103
  have u14_22 : T {0, 4, 5} := by
    by_contra hv
    exact c28802 h a313 hv n71 u10_103
  have u15_185 : Q {0, 4, 5, 6} := by
    by_contra hv
    exact c31269 h h0 hv n71 u7_120
  have u16_275 : ¬ Q {2, 3, 8, 9} := by
    intro hv
    exact c31262 h h0 hv u11_276 u8_101
  have u17_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c27447 h a304 u1_1 hv u12_7
  have u18_4 : ¬ T {0, 1, 5} := by
    intro hv
    exact c28707 h a313 u1_1 hv u12_7
  have u19_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28705 h a313 u1_1 hv u12_7
  have u20_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6283 h hv u13_50 u3_118
  have u21_273 : ¬ Q {2, 3, 7, 8} := by
    intro hv
    exact c23175 h hv u14_22 u13_50 u8_101
  have u22_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14123 h hv u14_22 u3_118
  have u23_23 : T {0, 4, 6} := by
    by_contra hv
    exact c339 h u15_185 hv
  have u24_264 : ¬ Q {2, 3, 4, 8} := by
    intro hv
    exact c21824 h hv u17_5 u4_115
  have u25_78 : T {2, 5, 8} := by
    by_contra hv
    exact c27426 h a304 u17_5 hv
  have u26_81 : T {2, 6, 8} := by
    by_contra hv
    exact c27424 h a304 u18_4 hv
  have u27_74 : T {2, 4, 8} := by
    by_contra hv
    exact c28686 h a313 u18_4 hv
  have u28_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22802 h hv u19_3 u4_115
  have u29_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c18427 h hv u23_23 u8_101 u5_106
  have u30_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16327 h hv u23_23 u8_101 u5_106
  have u31_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c1030 h hv u20_153 u22_209 u24_264 u28_271 u21_273 u16_275
  have u32_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5501 h hv u27_74 u25_78 u26_81
  have u33_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c1022 h hv u20_153 u22_209 u24_264 u31_268 u28_271 u21_273 u16_275
  have u34_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c940 h hv u32_147 u30_224 u29_239 u6_255 n258 u9_260
  have u35_63 : T {1, 7, 9} := by
    by_contra hv
    exact c10778 h u15_185 hv u33_69
  exact c932 h u35_63 u32_147 u30_224 u29_239 u34_249 u6_255 n258 u9_260

theorem c31507 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 4, 5} → T {1, 7, 9} → T {2, 4, 5} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a22 a63 a71 a313 a304
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u3_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5987 h hv a63 u2_109 u1_118
  have u4_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6417 h hv a63 u2_109 u1_118
  have u5_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c28689 h a313 hv a71
  have u6_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u0_121 u2_109 u1_118 hv
  have u7_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c28697 h a313 a22 hv
  have u8_50 : ¬ T {1, 4, 5} := by
    intro hv
    exact c28799 h a313 a22 hv a71
  have u9_53 : T {1, 4, 8} := by
    by_contra hv
    exact c28766 h a313 u5_7 u7_42 hv
  have u10_57 : T {1, 5, 8} := by
    by_contra hv
    exact c28768 h a313 u5_7 u7_42 hv
  have u11_60 : T {1, 6, 8} := by
    by_contra hv
    exact c27508 h a304 u5_7 u7_42 hv
  have u12_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6002 h hv u8_50 u6_120
  have u13_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5727 h hv u10_57 u1_118
  have u14_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6187 h hv u9_53 u10_57 u11_60
  have u15_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6475 h hv u9_53 u10_57 u11_60
  exact c124 h u0_121 u13_149 u3_150 u12_151 u14_152 u4_153 u15_154

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases099
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases099.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31508 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 6, 7, 9} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a63 n239 n258 a313 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31506 h h0 hv n258 a313 a304
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u4_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u5_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u1_121 u3_109 hv u4_118
  have u6_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c1715 h hv u5_115
  have u7_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u1_121 u3_109 u4_118 hv
  have u8_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u1_121 hv u7_120
  have u9_260 : ¬ Q {1, 7, 8, 9} := by
    intro hv
    exact c1790 h hv u7_120
  have u10_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c31507 h h0 hv a63 u2_71 a313 a304
  have u11_207 : ¬ Q {1, 2, 3, 6} := by
    intro hv
    exact c13842 h hv u10_22 u7_120
  have u12_42 : T {1, 2, 8} := by
    by_contra hv
    exact c28696 h a313 u10_22 hv
  have u13_27 : ¬ T {0, 5, 6} := by
    intro hv
    exact c27437 h a304 hv u12_42
  have u14_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28745 h a313 u0_1 hv u12_42
  have u15_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c28747 h a313 u0_1 hv u12_42
  have u16_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13562 h hv u13_27 u7_120
  have u17_29 : T {0, 5, 8} := by
    by_contra hv
    exact c28700 h a313 hv u14_38
  have u18_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u15_39
  have u19_25 : T {0, 4, 8} := by
    by_contra hv
    exact c28698 h a313 hv u15_39
  have u20_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27440 h a304 hv u15_39
  have u21_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c14315 h hv u19_25 u17_29 u20_32
  have u22_224 : ¬ Q {1, 2, 7, 9} := by
    intro hv
    exact c16281 h hv u19_25 u17_29 u20_32
  have u23_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14027 h hv u19_25 u17_29 u20_32
  have u24_209 : Q {1, 2, 3, 8} := by
    by_contra hv
    exact c544 h u1_121 u16_205 u18_206 u11_207 u23_208 hv u21_210
  have u25_69 : T {2, 3, 8} := by
    by_contra hv
    exact c1025 h u24_209 hv
  have u26_147 : ¬ Q {0, 1, 7, 9} := by
    intro hv
    exact c5449 h hv u25_69 u8_101
  have u27_249 : ¬ Q {1, 4, 7, 9} := by
    intro hv
    exact c940 h hv u26_147 u22_224 n239 u6_255 n258 u9_260
  exact c932 h a63 u26_147 u22_224 n239 u27_249 u6_255 n258 u9_260

private theorem c31509 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 4, 5} → ¬ T {1, 7, 9} → T {2, 4, 5} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n22 n63 a71 a313 a304
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u5_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u6_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3343 h hv a71 u5_118
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u8_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u0_121 u7_109 u5_118 hv
  have u9_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u0_121 hv u8_120
  have u10_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u0_121 u7_109 hv u5_118
  have u11_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c28683 h a313 u1_1 hv
  have u12_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c324 h hv n22
  have u13_42 : T {1, 2, 8} := by
    by_contra hv
    exact c28696 h a313 n22 hv
  have u14_50 : T {1, 4, 5} := by
    by_contra hv
    exact c28800 h a313 n22 hv u11_103
  have u15_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28745 h a313 u1_1 hv u13_42
  have u16_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27487 h a304 u1_1 hv u13_42
  have u17_153 : ¬ Q {0, 2, 3, 8} := by
    intro hv
    exact c6283 h hv u14_50 u5_118
  have u18_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10435 h hv u14_50 a71 u9_101
  have u19_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10715 h hv u14_50 a71 u9_101
  have u20_14 : ¬ T {0, 2, 8} := by
    intro hv
    exact c28695 h a313 hv u14_50
  have u21_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10062 h hv u15_38 u10_115
  have u22_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9084 h hv u16_40 u10_115
  have u23_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26312 h hv u20_14 n63
  have u24_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c295 h hv u6_132 u17_153 u22_173 u21_180 u18_182 u19_184
  have u25_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c287 h hv u6_132 u17_153 u22_173 u24_177 u21_180 u18_182 u19_184
  have u26_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23512 h hv u25_20 n63
  have u27_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 u12_185 hv u9_101 u26_276
  exact c1506 h u27_241 u12_185 u26_276 u23_296 u4_316 u3_317 u2_318

private theorem c31510 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 4} → ¬ T {1, 7, 9} → T {2, 4, 5} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n38 n63 a71 a313 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u3_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c28683 h a313 u0_1 hv
  have u4_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1880 h u1_121 u3_103 u2_112 hv
  have u5_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u1_121 hv u4_116
  have u6_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u7_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u8_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u1_121 u6_109 u7_118 hv
  have u9_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u1_121 u6_109 hv u7_118
  have u10_151 : ¬ Q {0, 2, 3, 6} := by
    intro hv
    exact c6130 h hv n63 u9_115 u8_120
  have u11_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5848 h hv n63 u9_115 u8_120
  have u12_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c28689 h a313 hv a71
  have u13_22 : T {0, 4, 5} := by
    by_contra hv
    exact c31509 h h0 hv n63 a71 a313 a304
  have u14_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c28697 h a313 u13_22 hv
  have u15_57 : T {1, 5, 8} := by
    by_contra hv
    exact c28768 h a313 u12_7 u14_42 hv
  have u16_53 : T {1, 4, 8} := by
    by_contra hv
    exact c28766 h a313 u12_7 u14_42 hv
  have u17_60 : T {1, 6, 8} := by
    by_contra hv
    exact c27508 h a304 u12_7 u14_42 hv
  have u18_152 : ¬ Q {0, 2, 3, 7} := by
    intro hv
    exact c6187 h hv u16_53 u15_57 u17_60
  have u19_150 : ¬ Q {0, 2, 3, 5} := by
    intro hv
    exact c5867 h hv u16_53 u7_118
  have u20_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6475 h hv u16_53 u15_57 u17_60
  have u21_153 : Q {0, 2, 3, 8} := by
    by_contra hv
    exact c124 h u1_121 u11_149 u19_150 u10_151 u18_152 hv u20_154
  have u22_58 : T {1, 5, 9} := by
    by_contra hv
    exact c6294 h u21_153 hv u5_105
  have u23_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1878 h u1_121 u3_103 u2_112 hv
  have u24_107 : ¬ T {4, 6, 9} := by
    intro hv
    exact c1815 h u1_121 hv u23_114
  have u25_56 : T {1, 5, 7} := by
    by_contra hv
    exact c6292 h u21_153 hv u24_107
  have u26_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28691 h a313 hv u15_57
  have u27_178 : ¬ Q {0, 3, 5, 9} := by
    intro hv
    exact c9788 h hv u14_42 u5_105
  have u28_176 : ¬ Q {0, 3, 5, 7} := by
    intro hv
    exact c9506 h hv u14_42 u24_107
  have u29_76 : T {2, 5, 6} := by
    by_contra hv
    exact c27428 h a304 u12_7 hv
  have u30_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3343 h hv a71 u7_118
  have u31_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c10062 h hv n38 u9_115
  have u32_175 : ¬ Q {0, 3, 5, 6} := by
    intro hv
    exact c9362 h hv n38 u8_120
  have u33_29 : T {0, 5, 8} := by
    by_contra hv
    exact c28700 h a313 hv n38
  have u34_39 : T {1, 2, 5} := by
    by_contra hv
    exact c28748 h a313 n38 hv u14_42
  have u35_74 : T {2, 4, 8} := by
    by_contra hv
    exact c28776 h a313 u26_10 n38 hv
  have u36_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u33_29 hv
  have u37_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9115 h hv u34_39 u25_56 u22_58
  have u38_182 : ¬ Q {0, 3, 7, 8} := by
    intro hv
    exact c10411 h hv u34_39 a71 u29_76
  have u39_184 : ¬ Q {0, 3, 8, 9} := by
    intro hv
    exact c10691 h hv u34_39 a71 u29_76
  have u40_129 : ¬ Q {0, 1, 3, 5} := by
    intro hv
    exact c2927 h hv u35_74 u7_118
  have u41_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8662 h hv u36_40 u8_120
  have u42_177 : Q {0, 3, 5, 8} := by
    by_contra hv
    exact c291 h u21_153 u30_132 u37_173 hv u31_180 u38_182 u39_184
  exact c254 h u42_177 u40_129 u19_150 u41_170 u32_175 u28_176 u27_178

theorem c31511 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 7, 9} → T {2, 4, 5} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n63 a71 a313 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c28689 h a313 hv a71
  have u3_76 : T {2, 5, 6} := by
    by_contra hv
    exact c27428 h a304 u2_7 hv
  have u4_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u5_132 : ¬ Q {0, 1, 3, 8} := by
    intro hv
    exact c3343 h hv a71 u4_118
  have u6_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u7_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u1_121 u6_109 u4_118 hv
  have u8_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u1_121 hv u7_120
  have u9_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u1_121 u6_109 hv u4_118
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c28683 h a313 u0_1 hv
  have u11_22 : T {0, 4, 5} := by
    by_contra hv
    exact c31509 h h0 hv n63 a71 a313 a304
  have u12_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c14123 h hv u11_22 u4_118
  have u13_240 : ¬ Q {1, 3, 8, 9} := by
    intro hv
    exact c18555 h hv u11_22 a71 u8_101
  have u14_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18275 h hv u11_22 a71 u8_101
  have u15_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c28697 h a313 u11_22 hv
  have u16_50 : ¬ T {1, 4, 5} := by
    intro hv
    exact c28799 h a313 u11_22 hv a71
  have u17_53 : T {1, 4, 8} := by
    by_contra hv
    exact c28766 h a313 u2_7 u15_42 hv
  have u18_57 : T {1, 5, 8} := by
    by_contra hv
    exact c28768 h a313 u2_7 u15_42 hv
  have u19_226 : ¬ Q {1, 3, 4, 5} := by
    intro hv
    exact c742 h hv u16_50
  have u20_14 : T {0, 2, 8} := by
    by_contra hv
    exact c28694 h a313 hv u16_50
  have u21_10 : ¬ T {0, 2, 4} := by
    intro hv
    exact c28691 h a313 hv u18_57
  have u22_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c27433 h a304 hv u18_57
  have u23_231 : ¬ Q {1, 3, 5, 6} := by
    intro hv
    exact c17207 h hv u20_14 u6_109
  have u24_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c17902 h hv u21_10 u9_115
  have u25_229 : ¬ Q {1, 3, 4, 8} := by
    intro hv
    exact c16924 h hv u22_12 u9_115
  have u26_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c715 h hv u5_132 u12_209 u25_229 u24_236 u14_238 u13_240
  have u27_38 : T {1, 2, 4} := by
    by_contra hv
    exact c31510 h h0 hv n63 a71 a313 a304
  have u28_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c28701 h a313 hv u27_38
  have u29_74 : ¬ T {2, 4, 8} := by
    intro hv
    exact c28781 h a313 u27_38 a71 hv
  have u30_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c28743 h a313 u0_1 u27_38 hv
  have u31_3 : ¬ T {0, 1, 4} := by
    intro hv
    exact c28753 h a313 hv u27_38 u17_53
  have u32_78 : T {2, 5, 8} := by
    by_contra hv
    exact c28818 h a313 u28_29 hv u10_103
  have u33_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27478 h a304 u2_7 u28_29 hv
  have u34_25 : T {0, 4, 8} := by
    by_contra hv
    exact c28738 h a313 u2_7 hv u28_29
  have u35_130 : ¬ Q {0, 1, 3, 6} := by
    intro hv
    exact c3066 h hv u29_74 u9_115
  have u36_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u30_39
  have u37_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c35 h hv u31_3
  have u38_133 : ¬ Q {0, 1, 3, 9} := by
    intro hv
    exact c3513 h hv a71 u3_76 u32_78
  have u39_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3231 h hv a71 u3_76 u32_78
  have u40_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17387 h hv u20_14 u34_25 u33_32
  have u41_234 : ¬ Q {1, 3, 5, 9} := by
    intro hv
    exact c17675 h hv u20_14 u34_25 u33_32
  have u42_129 : Q {0, 1, 3, 5} := by
    by_contra hv
    exact c19 h u1_121 u37_128 hv u35_130 u39_131 u5_132 u38_133
  exact c664 h u42_129 u36_206 u19_226 u23_231 u40_232 u26_233 u41_234

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases100
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases100.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31512 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 6, 7, 9} → Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n258 a313 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c28683 h a313 u0_1 hv
  have u2_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u3_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31506 h h0 hv n258 a313 a304
  have u4_7 : ¬ T {0, 1, 8} := by
    intro hv
    exact c28689 h a313 hv u3_71
  have u5_76 : T {2, 5, 6} := by
    by_contra hv
    exact c27428 h a304 u4_7 hv
  have u6_63 : T {1, 7, 9} := by
    by_contra hv
    exact c31511 h h0 hv u3_71 a313 a304
  have u7_239 : Q {1, 3, 7, 9} := by
    by_contra hv
    exact c31508 h h0 u6_63 hv n258 a313 a304
  have u8_78 : T {2, 5, 8} := by
    by_contra hv
    exact c18452 h u7_239 hv u1_103 u2_112
  exact c18397 h u7_239 u3_71 u5_76 u8_78

theorem c31513 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a313 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u2_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u4_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12303 h hv u1_37 u3_109
  have u5_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u6_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u7_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u8_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u9_95 : T {3, 6, 7} := by
    by_contra hv
    exact c1425 h a313 hv
  have u10_97 : T {3, 6, 9} := by
    by_contra hv
    exact c1453 h a313 hv
  have u11_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1764 h a313 hv
  have u12_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c28683 h a313 u0_1 hv
  have u13_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7625 h hv u8_88 u9_95 u6_99
  have u14_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4685 h hv u8_88 u9_95 u6_99
  have u15_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11043 h hv u1_37 u11_118
  have u16_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u2_121 u3_109 hv u11_118
  have u17_255 : ¬ Q {1, 5, 7, 9} := by
    intro hv
    exact c1715 h hv u16_115
  have u18_258 : Q {1, 6, 7, 9} := by
    by_contra hv
    exact c31512 h h0 hv a313 a304
  have u19_63 : T {1, 7, 9} := by
    by_contra hv
    exact c943 h u18_258 hv
  have u20_239 : Q {1, 3, 7, 9} := by
    by_contra hv
    exact c31505 h h0 u18_258 a313 a304 u17_255 hv u11_118
  have u21_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9779 h hv u19_63 u3_109 u11_118
  have u22_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h u20_239 hv
  have u23_49 : T {1, 3, 9} := by
    by_contra hv
    exact c733 h u20_239 hv
  have u24_29 : T {0, 5, 8} := by
    by_contra hv
    exact c18450 h u20_239 hv u12_103 u5_112
  have u25_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12975 h hv u22_47 u8_88 u9_95
  have u26_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12695 h hv u23_49 u7_90 u10_97
  exact c422 h u24_29 u14_141 u13_162 u21_177 u15_187 u4_196 u26_198 u25_200

private theorem c31514 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 7, 9} → ¬ T {7, 8, 9} → Q {1, 6, 7, 9} → T {3, 7, 9} → False := by
  classical
  intro a239 n120 a258 a99
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u3_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u4_101 : T {4, 5, 6} := by
    by_contra hv
    exact c1802 h u0_121 hv n120
  have u5_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h a239 hv
  have u6_49 : T {1, 3, 9} := by
    by_contra hv
    exact c733 h a239 hv
  have u7_276 : ¬ Q {2, 4, 5, 6} := by
    intro hv
    exact c23565 h hv u1_2 u5_47 u6_49
  have u8_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 u6_49 hv
  have u9_185 : ¬ Q {0, 4, 5, 6} := by
    intro hv
    exact c10793 h hv u2_37 u5_47 u6_49
  have u10_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u8_210 hv
  have u11_71 : T {2, 4, 5} := by
    by_contra hv
    exact c31269 h h0 u9_185 hv n120
  have u12_241 : Q {1, 4, 5, 6} := by
    by_contra hv
    exact c31261 h h0 u9_185 hv u4_101 u7_276
  have u13_20 : ¬ T {0, 3, 8} := by
    intro hv
    exact c20995 h a258 hv u11_71
  have u14_69 : ¬ T {2, 3, 8} := by
    intro hv
    exact c18667 h u12_241 u3_9 hv u10_70
  have u15_84 : T {2, 7, 9} := by
    by_contra hv
    exact c18612 h u12_241 u13_20 hv
  have u16_35 : T {0, 7, 9} := by
    by_contra hv
    exact c18618 h u12_241 hv u14_69
  exact c18727 h u12_241 u16_35 u15_84 a99

private theorem c31516 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 7, 9} → Q {1, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a274 a258 a304
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1760 h a258 hv
  have u3_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26583 h hv u1_1 u2_118
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u5_63 : T {1, 7, 9} := by
    by_contra hv
    exact c943 h a258 hv
  have u6_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22521 h hv u5_63 u4_109 u2_118
  have u7_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9779 h hv u5_63 u4_109 u2_118
  have u8_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c20983 h a258 u0_9 hv
  have u9_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27843 h hv u1_1 u4_109
  have u10_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u1_1 hv
  have u11_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1252 h a274 hv
  have u12_3 : T {0, 1, 4} := by
    by_contra hv
    exact c23222 h a274 hv u10_112
  have u13_5 : T {0, 1, 6} := by
    by_contra hv
    exact c23226 h a274 hv u8_103
  have u14_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17621 h hv u11_84 u4_109 u2_118
  have u15_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28423 h hv u1_1 u12_3 u13_5
  have u16_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c27427 h a304 u13_5 hv
  have u17_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28143 h hv u1_1 u12_3 u13_5
  have u18_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv u7_177 u14_233 u6_268 u3_298 u9_307 u17_309 u15_311
  exact c21120 h a258 u16_78 u18_93 u8_103

theorem c31517 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a258 a304
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u3_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c31513 h h0 hv a304
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27843 h hv u2_1 u4_109
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u2_1 hv
  have u7_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u8_63 : T {1, 7, 9} := by
    by_contra hv
    exact c943 h a258 hv
  have u9_118 : T {6, 7, 9} := by
    by_contra hv
    exact c1760 h a258 hv
  have u10_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c20983 h a258 u0_9 hv
  have u11_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9779 h hv u8_63 u4_109 u9_118
  have u12_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22521 h hv u8_63 u4_109 u9_118
  have u13_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26583 h hv u2_1 u9_118
  have u14_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u1_121 u4_109 u9_118 hv
  have u15_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u1_121 u4_109 hv u9_118
  have u16_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u14_120
  have u17_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c1719 h hv u15_115
  have u18_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c31514 h h0 hv u14_120 a258 u7_99
  have u19_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c31516 h h0 hv a258 a304
  have u20_183 : Q {0, 3, 7, 9} := by
    by_contra hv
    exact c31288 h u17_310 hv u16_315 u19_274 u3_313 u7_99 u18_239
  have u21_35 : T {0, 7, 9} := by
    by_contra hv
    exact c517 h u20_183 hv
  have u22_38 : T {1, 2, 4} := by
    by_contra hv
    exact c10482 h u20_183 hv u6_112
  have u23_40 : T {1, 2, 6} := by
    by_contra hv
    exact c10486 h u20_183 hv u10_103
  have u24_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17619 h hv u21_35 u4_109 u9_118
  have u25_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28463 h hv u2_1 u22_38 u23_40
  have u26_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c27439 h a304 hv u23_40
  have u27_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28183 h hv u2_1 u22_38 u23_40
  have u28_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv u11_177 u24_233 u12_268 u13_298 u5_307 u27_309 u25_311
  exact c21118 h a258 u26_29 u28_93 u10_103

theorem c31518 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 3, 7, 9} → T {6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a183 a118 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u3_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u4_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u5_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c31513 h h0 hv a304
  have u6_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c31517 h h0 hv a304
  have u7_202 : Q {0, 6, 7, 9} := by
    by_contra hv
    exact c31500 h h0 u6_258 u5_313 a118 hv
  have u8_293 : Q {2, 6, 7, 9} := by
    by_contra hv
    exact c1759 h u7_202 u6_258 hv u5_313 u2_323 u3_327 u4_330
  have u9_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1807 h u1_121 hv a118
  have u10_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u11_38 : T {1, 2, 4} := by
    by_contra hv
    exact c10482 h a183 hv u10_112
  have u12_40 : T {1, 2, 6} := by
    by_contra hv
    exact c10486 h a183 hv u9_103
  have u13_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c13145 h u7_202 u11_38 hv
  have u14_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c27439 h a304 hv u12_40
  exact c26018 h u8_293 u14_29 u13_93 u9_103

theorem c31519 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 3, 7, 9} → T {6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a274 a118 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u3_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u4_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u5_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c31513 h h0 hv a304
  have u6_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c31517 h h0 hv a304
  have u7_202 : Q {0, 6, 7, 9} := by
    by_contra hv
    exact c31500 h h0 u6_258 u5_313 a118 hv
  have u8_293 : Q {2, 6, 7, 9} := by
    by_contra hv
    exact c1759 h u7_202 u6_258 hv u5_313 u2_323 u3_327 u4_330
  have u9_103 : ¬ T {4, 5, 8} := by
    intro hv
    exact c1807 h u1_121 hv a118
  have u10_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u11_3 : T {0, 1, 4} := by
    by_contra hv
    exact c23222 h a274 hv u10_112
  have u12_5 : T {0, 1, 6} := by
    by_contra hv
    exact c23226 h a274 hv u9_103
  have u13_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c25885 h u8_293 u11_3 hv
  have u14_78 : ¬ T {2, 5, 8} := by
    intro hv
    exact c27427 h a304 u12_5 hv
  exact c13280 h u7_202 u14_78 u13_93 u9_103

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases101
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases101.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31520 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a118 a304
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u2_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u3_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u4_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u5_258 : ¬ Q {1, 6, 7, 9} := by
    intro hv
    exact c31517 h h0 hv a304
  have u6_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c31513 h h0 hv a304
  have u7_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u8_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u9_120 : ¬ T {7, 8, 9} := by
    intro hv
    exact c1931 h u0_121 u7_109 a118 hv
  have u10_115 : ¬ T {5, 7, 9} := by
    intro hv
    exact c1927 h u0_121 u7_109 hv a118
  have u11_202 : Q {0, 6, 7, 9} := by
    by_contra hv
    exact c31500 h h0 u5_258 u6_313 a118 hv
  have u12_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c1794 h hv u9_120
  have u13_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c1719 h hv u10_115
  have u14_106 : T {4, 6, 8} := by
    by_contra hv
    exact c1812 h u0_121 hv u10_115
  have u15_35 : T {0, 7, 9} := by
    by_contra hv
    exact c523 h u11_202 hv
  have u16_293 : Q {2, 6, 7, 9} := by
    by_contra hv
    exact c1759 h u11_202 u5_258 hv u6_313 u3_323 u2_327 u1_330
  have u17_84 : T {2, 7, 9} := by
    by_contra hv
    exact c1258 h u16_293 hv
  have u18_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19435 h hv u15_35 u17_84 u8_99
  have u19_183 : ¬ Q {0, 3, 7, 9} := by
    intro hv
    exact c31518 h h0 hv a118 a304
  have u20_274 : ¬ Q {2, 3, 7, 9} := by
    intro hv
    exact c31519 h h0 hv a118 a304
  have u21_239 : Q {1, 3, 7, 9} := by
    by_contra hv
    exact c31288 h u13_310 u19_183 u12_315 u20_274 u6_313 u8_99 hv
  have u22_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h u21_239 hv
  have u23_49 : T {1, 3, 9} := by
    by_contra hv
    exact c733 h u21_239 hv
  have u24_63 : T {1, 7, 9} := by
    by_contra hv
    exact c937 h u21_239 hv
  have u25_190 : ¬ Q {0, 4, 6, 8} := by
    intro hv
    exact c11495 h hv u4_37 u22_47 u23_49
  have u26_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27135 h hv u15_35 u24_63 u17_84
  exact c31307 h h0 u18_246 u14_106 u26_301 u25_190

theorem c31521 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 3, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a239 a304
  have u0_121 : Q {0, 1, 2, 3} := h0
  have u1_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  have u2_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u3_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u4_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u5_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u6_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u7_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u8_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u0_121 hv u7_118
  have u9_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u10_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12303 h hv u2_37 u9_109
  have u11_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u12_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u13_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u14_47 : T {1, 3, 7} := by
    by_contra hv
    exact c705 h a239 hv
  have u15_49 : T {1, 3, 9} := by
    by_contra hv
    exact c733 h a239 hv
  have u16_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c23847 h hv u1_2 u14_47 u15_49
  have u17_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c11075 h hv u2_37 u14_47 u15_49
  have u18_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7621 h hv u14_47 u13_88 u11_99
  have u19_210 : Q {1, 2, 3, 9} := by
    by_contra hv
    exact c31481 h h0 u15_49 hv
  have u20_243 : Q {1, 4, 5, 8} := by
    by_contra hv
    exact c31421 h h0 hv u8_103 u17_187 u16_278
  have u21_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h u19_210 hv
  have u22_70 : T {2, 3, 9} := by
    by_contra hv
    exact c1040 h u19_210 hv
  have u23_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c14277 h u19_210 hv u8_103
  have u24_298 : Q {3, 4, 5, 8} := by
    by_contra hv
    exact c1536 h u20_243 u17_187 u16_278 hv u5_317 u4_319 u3_321
  have u25_95 : T {3, 6, 7} := by
    by_contra hv
    exact c19002 h u20_243 u23_31 hv u7_118
  have u26_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c26645 h u24_298 u6_1 hv u21_43
  have u27_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4689 h hv u22_70 u12_90 u11_99
  have u28_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c12691 h hv u15_49 u22_70 u12_90
  have u29_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12975 h hv u14_47 u13_88 u25_95
  have u30_29 : T {0, 5, 8} := by
    by_contra hv
    exact c27438 h a304 hv u26_40
  have u31_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c428 h hv u27_141 u18_162 u17_187 u10_196 u28_198 u29_200
  exact c422 h u30_29 u27_141 u18_162 u31_177 u17_187 u10_196 u28_198 u29_200

private theorem c31523 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 5, 8} → Q {1, 2, 3, 9} → ¬ Q {0, 3, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a29 a210 n183 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u3_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u4_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u5_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u6_24 : T {0, 4, 7} := by
    by_contra hv
    exact c14266 h a210 hv u5_112
  have u7_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c31521 h h0 hv a304
  have u8_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u9_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u1_121 hv u8_118
  have u10_313 : ¬ Q {3, 6, 7, 9} := by
    intro hv
    exact c31513 h h0 hv a304
  have u11_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 a29 hv
  have u12_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c14373 h a210 a29 u9_103 hv
  have u13_23 : T {0, 4, 6} := by
    by_contra hv
    exact c14264 h a210 hv u12_114
  have u14_116 : T {5, 8, 9} := by
    by_contra hv
    exact c1884 h u1_121 u5_112 u12_114 hv
  have u15_25 : ¬ T {0, 4, 8} := by
    intro hv
    exact c14289 h a210 u13_23 u6_24 hv
  have u16_22 : ¬ T {0, 4, 5} := by
    intro hv
    exact c14283 h a210 hv u13_23 u6_24
  have u17_310 : ¬ Q {3, 5, 7, 9} := by
    intro hv
    exact c28278 h hv u15_25 u11_40
  have u18_315 : ¬ Q {3, 7, 8, 9} := by
    intro hv
    exact c31252 h h0 hv u16_22
  have u19_274 : Q {2, 3, 7, 9} := by
    by_contra hv
    exact c1480 h a304 n183 u7_239 hv u17_310 u10_313 u18_315
  have u20_68 : T {2, 3, 7} := by
    by_contra hv
    exact c1020 h u19_274 hv
  have u21_3 : T {0, 1, 4} := by
    by_contra hv
    exact c23222 h u19_274 hv u5_112
  have u22_256 : ¬ Q {1, 5, 8, 9} := by
    intro hv
    exact c20717 h hv u13_23 u20_68
  have u23_291 : ¬ Q {2, 5, 8, 9} := by
    intro hv
    exact c25643 h hv u21_3 u13_23 u6_24
  have u24_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28443 h hv u21_3 u13_23 u6_24
  have u25_200 : Q {0, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u14_116 hv u24_311 u23_291
  exact c1729 h u25_200 u22_256 u23_291 u24_311 u4_321 u3_328 u2_329

theorem c31524 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 2, 3, 9} → ¬ Q {0, 3, 7, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a210 n183 a304
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u3_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u0_121 hv u2_118
  have u4_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u5_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27843 h hv u1_1 u4_109
  have u6_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u1_1 hv
  have u7_43 : T {1, 2, 9} := by
    by_contra hv
    exact c635 h a210 hv
  have u8_24 : T {0, 4, 7} := by
    by_contra hv
    exact c14266 h a210 hv u6_112
  have u9_31 : ¬ T {0, 6, 7} := by
    intro hv
    exact c14277 h a210 hv u3_103
  have u10_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c459 h hv u9_31
  have u11_29 : ¬ T {0, 5, 8} := by
    intro hv
    exact c31523 h h0 hv a210 n183 a304
  have u12_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c427 h hv u11_29
  have u13_105 : T {4, 6, 7} := by
    by_contra hv
    exact c14274 h a210 u11_29 hv
  have u14_40 : T {1, 2, 6} := by
    by_contra hv
    exact c27438 h a304 u11_29 hv
  have u15_116 : ¬ T {5, 8, 9} := by
    intro hv
    exact c1811 h u0_121 u13_105 hv
  have u16_311 : ¬ Q {3, 5, 8, 9} := by
    intro hv
    exact c28403 h hv u1_1 u13_105
  have u17_268 : ¬ Q {2, 3, 5, 8} := by
    intro hv
    exact c22487 h hv u8_24 u13_105 u4_109
  have u18_233 : ¬ Q {1, 3, 5, 8} := by
    intro hv
    exact c17587 h hv u8_24 u13_105 u4_109
  have u19_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c26645 h hv u1_1 u14_40 u7_43
  have u20_309 : ¬ Q {3, 5, 7, 8} := by
    intro hv
    exact c28187 h hv u1_1 u14_40 u7_43
  have u21_93 : ¬ T {3, 5, 8} := by
    intro hv
    exact c1382 h hv u12_177 u18_233 u17_268 u19_298 u5_307 u20_309 u16_311
  have u22_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24182 h hv u11_29 u21_93 u15_116
  have u23_245 : ¬ Q {1, 4, 6, 7} := by
    intro hv
    exact c19282 h hv u11_29 u21_93 u15_116
  exact c31281 h h0 u22_280 u23_245 u13_105 u10_189

theorem c31525 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ T {0, 5, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n116 n29 n49 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u3_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u4_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u5_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  have u6_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  have u7_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u8_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u9_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u10_78 : T {2, 5, 8} := by
    by_contra hv
    exact c27550 h a304 n29 hv u9_112
  have u11_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c27427 h a304 hv u10_78
  have u12_144 : ¬ Q {0, 1, 6, 8} := by
    intro hv
    exact c73 h hv u11_5
  have u13_40 : T {1, 2, 6} := by
    by_contra hv
    exact c27438 h a304 n29 hv
  have u14_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c27483 h a304 u0_1 hv u13_40
  have u15_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u14_39
  have u16_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c27487 h a304 u0_1 u13_40 hv
  have u17_221 : ¬ Q {1, 2, 6, 8} := by
    intro hv
    exact c626 h hv u16_42
  have u18_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c620 h hv u16_42
  have u19_57 : T {1, 5, 8} := by
    by_contra hv
    exact c27548 h a304 n29 hv u9_112
  have u20_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c27433 h a304 hv u19_57
  have u21_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27468 h a304 u11_5 u20_12 hv
  have u22_27 : T {0, 5, 6} := by
    by_contra hv
    exact c27466 h a304 u11_5 u20_12 hv
  have u23_88 : T {3, 4, 7} := by
    by_contra hv
    exact c1320 h a304 hv
  have u24_166 : ¬ Q {0, 2, 6, 9} := by
    intro hv
    exact c8119 h hv u19_57 u23_88
  have u25_280 : ¬ Q {2, 4, 6, 7} := by
    intro hv
    exact c24076 h hv n29 n49
  have u26_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u27_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13566 h hv n29 u26_118
  have u28_157 : ¬ Q {0, 2, 4, 7} := by
    intro hv
    exact c6848 h hv n49 u9_112
  have u29_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c725 h hv n49
  have u30_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u1_121 hv u26_118
  have u31_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u32_252 : ¬ Q {1, 5, 6, 8} := by
    intro hv
    exact c20143 h hv u5_9 u31_109
  have u33_307 : ¬ Q {3, 5, 6, 8} := by
    intro hv
    exact c27843 h hv u0_1 u31_109
  have u34_105 : T {4, 6, 7} := by
    by_contra hv
    exact c1810 h u1_121 hv n116
  have u35_114 : T {5, 7, 8} := by
    by_contra hv
    exact c1884 h u1_121 u9_112 hv n116
  have u36_213 : ¬ Q {1, 2, 4, 7} := by
    intro hv
    exact c14786 h hv n29 u9_112 n116
  have u37_263 : ¬ Q {2, 3, 4, 7} := by
    intro hv
    exact c21786 h hv n29 u9_112 n116
  have u38_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c14086 h hv n29 u9_112 n116
  have u39_108 : ¬ T {4, 7, 8} := by
    intro hv
    exact c1845 h u1_121 u34_105 hv u31_109
  have u40_102 : ¬ T {4, 5, 7} := by
    intro hv
    exact c1841 h u1_121 hv u34_105 u31_109
  have u41_154 : ¬ Q {0, 2, 3, 9} := by
    intro hv
    exact c6435 h hv u19_57 u34_105
  have u42_207 : Q {1, 2, 3, 6} := by
    by_contra hv
    exact c544 h u1_121 u27_205 u15_206 hv u38_208 u18_209 u29_210
  have u43_283 : ¬ Q {2, 4, 7, 8} := by
    intro hv
    exact c1612 h hv u39_108
  have u44_277 : ¬ Q {2, 4, 5, 7} := by
    intro hv
    exact c1522 h hv u40_102
  have u45_119 : T {6, 8, 9} := by
    by_contra hv
    exact c1804 h u1_121 u40_102 hv
  have u46_46 : T {1, 3, 6} := by
    by_contra hv
    exact c680 h u42_207 hv
  have u47_67 : T {2, 3, 6} := by
    by_contra hv
    exact c995 h u42_207 hv
  have u48_35 : ¬ T {0, 7, 9} := by
    intro hv
    exact c13859 h u42_207 hv u30_103
  have u49_26 : ¬ T {0, 4, 9} := by
    intro hv
    exact c13849 h u42_207 hv u35_114
  have u50_24 : T {0, 4, 7} := by
    by_contra hv
    exact c13844 h u42_207 hv n116
  have u51_284 : ¬ Q {2, 4, 7, 9} := by
    intro hv
    exact c1096 h hv u28_157 u36_213 u37_263 u44_277 u25_280 u43_283
  have u52_159 : ¬ Q {0, 2, 4, 9} := by
    intro hv
    exact c7125 h hv u46_46 u35_114
  have u53_193 : ¬ Q {0, 4, 7, 9} := by
    intro hv
    exact c11893 h hv u46_46 u10_78
  have u54_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27020 h hv u48_35 u14_39
  have u55_312 : ¬ Q {3, 6, 7, 8} := by
    intro hv
    exact c28558 h hv u49_26 u14_39
  have u56_249 : Q {1, 4, 7, 9} := by
    by_contra hv
    exact c1630 h a304 u53_193 hv u51_284 u4_320 u3_323 u2_325
  have u57_52 : T {1, 4, 7} := by
    by_contra hv
    exact c780 h u56_249 hv
  have u58_18 : ¬ T {0, 3, 6} := by
    intro hv
    exact c19773 h u56_249 hv u22_27 u21_32
  have u59_66 : ¬ T {2, 3, 5} := by
    intro hv
    exact c19783 h u56_249 u5_9 hv u47_67
  have u60_93 : T {3, 5, 8} := by
    by_contra hv
    exact c19850 h u56_249 n29 hv u9_112
  have u61_271 : ¬ Q {2, 3, 6, 8} := by
    intro hv
    exact c22905 h hv u50_24 u57_52 u31_109
  have u62_163 : ¬ Q {0, 2, 5, 9} := by
    intro hv
    exact c7783 h hv u57_52 u23_88 u34_105
  have u63_169 : ¬ Q {0, 2, 8, 9} := by
    intro hv
    exact c8633 h hv u57_52 u23_88 u34_105
  have u64_294 : ¬ Q {2, 6, 8, 9} := by
    intro hv
    exact c26147 h hv u50_24 u57_52 u23_88
  have u65_180 : ¬ Q {0, 3, 6, 8} := by
    intro hv
    exact c268 h hv u58_18
  have u66_246 : ¬ Q {1, 4, 6, 8} := by
    intro hv
    exact c19320 h hv u48_35 u59_66
  have u67_257 : ¬ Q {1, 6, 7, 8} := by
    intro hv
    exact c20858 h hv u49_26 u59_66
  have u68_127 : ¬ Q {0, 1, 2, 9} := by
    intro hv
    exact c2753 h hv u60_93 u30_103 u35_114
  have u69_15 : ¬ T {0, 2, 9} := by
    intro hv
    exact c31473 h u24_166 u52_159 u62_163 u68_127 u41_154 u63_169 hv
  have u70_236 : ¬ Q {1, 3, 6, 8} := by
    intro hv
    exact c17908 h hv u69_15 u40_102
  have u71_314 : ¬ Q {3, 6, 8, 9} := by
    intro hv
    exact c1441 h hv u65_180 u70_236 u61_271 u54_301 u33_307 u55_312
  have u72_259 : ¬ Q {1, 6, 8, 9} := by
    intro hv
    exact c901 h hv u12_144 u17_221 u70_236 u66_246 u32_252 u67_257
  have u73_203 : Q {0, 6, 8, 9} := by
    by_contra hv
    exact c31274 h h0 hv u64_294 u71_314 u45_119
  exact c1774 h u73_203 u72_259 u64_294 u71_314 u8_324 u7_328 u6_330

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases102
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases102.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

private theorem c31526 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 5, 8, 9} → ¬ T {0, 5, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n311 n29 n49 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u3_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u4_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u5_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u6_57 : T {1, 5, 8} := by
    by_contra hv
    exact c27548 h a304 n29 hv u5_112
  have u7_12 : ¬ T {0, 2, 6} := by
    intro hv
    exact c27433 h a304 hv u6_57
  have u8_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u9_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31525 h h0 hv n29 n49 a304
  have u10_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u4_121 hv u9_116
  have u11_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1898 h u4_121 u10_105 hv u8_118
  have u12_104 : ¬ T {4, 5, 9} := by
    intro hv
    exact c1809 h u4_121 hv u11_117
  have u13_238 : ¬ Q {1, 3, 7, 8} := by
    intro hv
    exact c18186 h hv u7_12 u12_104
  have u14_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1896 h u4_121 u10_105 hv u8_118
  have u15_110 : ¬ T {4, 8, 9} := by
    intro hv
    exact c1821 h u4_121 hv u14_111
  have u16_232 : ¬ Q {1, 3, 5, 7} := by
    intro hv
    exact c17344 h hv u7_12 u15_110
  have u17_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26723 h hv u0_1 u11_117
  have u18_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27563 h hv u0_1 u14_111
  have u19_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u4_121 hv u8_118
  have u20_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1883 h u4_121 u19_103 hv u9_116
  have u21_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22074 h hv n29 u5_112 u20_114
  have u22_78 : T {2, 5, 8} := by
    by_contra hv
    exact c27550 h a304 n29 hv u5_112
  have u23_171 : ¬ Q {0, 3, 4, 6} := by
    intro hv
    exact c8905 h hv u6_57 u22_78 u9_116
  have u24_235 : ¬ Q {1, 3, 6, 7} := by
    intro hv
    exact c17885 h hv u22_78 u19_103 u9_116
  have u25_131 : ¬ Q {0, 1, 3, 7} := by
    intro hv
    exact c3305 h hv u22_78 u19_103 u9_116
  have u26_40 : T {1, 2, 6} := by
    by_contra hv
    exact c27438 h a304 n29 hv
  have u27_172 : ¬ Q {0, 3, 4, 7} := by
    intro hv
    exact c8945 h hv u26_40 u9_116
  have u28_300 : ¬ Q {3, 4, 6, 7} := by
    intro hv
    exact c26863 h hv u0_1 u9_116
  have u29_39 : ¬ T {1, 2, 5} := by
    intro hv
    exact c27483 h a304 u0_1 hv u26_40
  have u30_173 : ¬ Q {0, 3, 4, 8} := by
    intro hv
    exact c9082 h hv u29_39 u8_118
  have u31_206 : ¬ Q {1, 2, 3, 5} := by
    intro hv
    exact c575 h hv u29_39
  have u32_42 : ¬ T {1, 2, 8} := by
    intro hv
    exact c27487 h a304 u0_1 u26_40 hv
  have u33_170 : ¬ Q {0, 3, 4, 5} := by
    intro hv
    exact c8666 h hv u32_42 u8_118
  have u34_209 : ¬ Q {1, 2, 3, 8} := by
    intro hv
    exact c620 h hv u32_42
  have u35_5 : ¬ T {0, 1, 6} := by
    intro hv
    exact c27427 h a304 hv u22_78
  have u36_32 : T {0, 6, 8} := by
    by_contra hv
    exact c27468 h a304 u35_5 u7_12 hv
  have u37_205 : ¬ Q {1, 2, 3, 4} := by
    intro hv
    exact c13566 h hv n29 u8_118
  have u38_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c435 h hv n29
  have u39_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u40_210 : ¬ Q {1, 2, 3, 9} := by
    intro hv
    exact c725 h hv n49
  have u41_239 : ¬ Q {1, 3, 7, 9} := by
    intro hv
    exact c31521 h h0 hv a304
  have u42_291 : Q {2, 5, 8, 9} := by
    by_contra hv
    exact c31353 h h0 u9_116 u38_200 n311 hv
  have u43_79 : T {2, 5, 9} := by
    by_contra hv
    exact c1185 h u42_291 hv
  have u44_85 : T {2, 8, 9} := by
    by_contra hv
    exact c1271 h u42_291 hv
  have u45_256 : Q {1, 5, 8, 9} := by
    by_contra hv
    exact c1733 h u42_291 u38_200 hv n311 u3_321 u2_328 u1_329
  have u46_128 : ¬ Q {0, 1, 3, 4} := by
    intro hv
    exact c2789 h hv u43_79 u11_117
  have u47_228 : ¬ Q {1, 3, 4, 7} := by
    intro hv
    exact c16797 h hv u36_32 u43_79
  have u48_58 : T {1, 5, 9} := by
    by_contra hv
    exact c870 h u45_256 hv
  have u49_64 : T {1, 8, 9} := by
    by_contra hv
    exact c956 h u45_256 hv
  have u50_208 : ¬ Q {1, 2, 3, 7} := by
    intro hv
    exact c696 h hv u25_131 u47_228 u16_232 u24_235 u13_238 u41_239
  have u51_149 : ¬ Q {0, 2, 3, 4} := by
    intro hv
    exact c5729 h hv u48_58 u11_117
  have u52_207 : Q {1, 2, 3, 6} := by
    by_contra hv
    exact c544 h u4_121 u37_205 u31_206 hv u50_208 u34_209 u40_210
  have u53_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c241 h hv u46_128 u51_149 u33_170 u23_171 u27_172 u30_173
  have u54_35 : ¬ T {0, 7, 9} := by
    intro hv
    exact c13859 h u52_207 hv u19_103
  have u55_28 : T {0, 5, 7} := by
    by_contra hv
    exact c13850 h u52_207 hv u15_110
  have u56_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1349 h a304 u53_174 u39_230 u21_265 u17_299 hv u18_305
  have u57_301 : ¬ Q {3, 4, 6, 8} := by
    intro hv
    exact c27020 h hv u54_35 u29_39
  have u58_296 : ¬ Q {3, 4, 5, 6} := by
    intro hv
    exact c26318 h hv u54_35 u32_42
  have u59_262 : ¬ Q {2, 3, 4, 6} := by
    intro hv
    exact c21551 h hv u55_28 u49_64
  have u60_227 : ¬ Q {1, 3, 4, 6} := by
    intro hv
    exact c16651 h hv u55_28 u44_85
  exact c1306 h u56_302 u23_171 u60_227 u59_262 u58_296 u28_300 u57_301

theorem c31527 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 5, 8} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro n29 n49 a304
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u2_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u3_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u4_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u0_121 hv u3_118
  have u5_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u1_1 hv
  have u6_40 : T {1, 2, 6} := by
    by_contra hv
    exact c27438 h a304 n29 hv
  have u7_116 : T {5, 8, 9} := by
    by_contra hv
    exact c31525 h h0 hv n29 n49 a304
  have u8_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u0_121 hv u7_116
  have u9_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1883 h u0_121 u4_103 hv u7_116
  have u10_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1896 h u0_121 u8_105 hv u3_118
  have u11_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1898 h u0_121 u8_105 hv u3_118
  have u12_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22074 h hv n29 u5_112 u9_114
  have u13_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27563 h hv u1_1 u10_111
  have u14_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26723 h hv u1_1 u11_117
  have u15_311 : Q {3, 5, 8, 9} := by
    by_contra hv
    exact c31526 h h0 hv n29 n49 a304
  have u16_41 : ¬ T {1, 2, 7} := by
    intro hv
    exact c28467 h u15_311 u1_1 u6_40 hv
  have u17_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9226 h hv u16_41 u5_112
  have u18_302 : ¬ Q {3, 4, 6, 9} := by
    intro hv
    exact c27158 h hv n29 u16_41
  exact c1349 h a304 u17_174 u2_230 u12_265 u14_299 u18_302 u13_305

theorem c31528 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {0, 6, 7} → ¬ Q {3, 4, 5, 8} → ¬ T {3, 6, 7} → ¬ T {1, 3, 9} → ¬ T {6, 7, 9} → False := by
  classical
  intro n31 n298 n95 n49 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u1_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u2_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u3_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u4_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u0_121 hv n118
  have u5_278 : ¬ Q {2, 4, 5, 8} := by
    intro hv
    exact c23796 h hv n31 n49
  have u6_243 : ¬ Q {1, 4, 5, 8} := by
    intro hv
    exact c19002 h hv n31 n95 n118
  have u7_187 : ¬ Q {0, 4, 5, 8} := by
    intro hv
    exact c1534 h hv u6_243 u5_278 n298 u3_317 u2_319 u1_321
  exact c31421 h h0 u6_243 u4_103 u7_187 u5_278

theorem c31529 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 8, 9} → T {5, 8, 9} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a311 a116 n49 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u3_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u4_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u1_121 hv a116
  have u5_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1898 h u1_121 u4_105 hv u3_118
  have u6_123 : ¬ Q {0, 1, 2, 5} := by
    intro hv
    exact c2089 h hv u2_90 u5_117
  have u7_299 : ¬ Q {3, 4, 5, 9} := by
    intro hv
    exact c26723 h hv u0_1 u5_117
  have u8_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1896 h u1_121 u4_105 hv u3_118
  have u9_126 : ¬ Q {0, 1, 2, 8} := by
    intro hv
    exact c2509 h hv u2_90 u8_111
  have u10_305 : ¬ Q {3, 4, 8, 9} := by
    intro hv
    exact c27563 h hv u0_1 u8_111
  have u11_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u12_40 : ¬ T {1, 2, 6} := by
    intro hv
    exact c27439 h a304 u11_29 hv
  have u13_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u1_121 hv u3_118
  have u14_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1883 h u1_121 u13_103 hv a116
  have u15_174 : ¬ Q {0, 3, 4, 9} := by
    intro hv
    exact c9224 h hv u12_40 u14_114
  have u16_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u1_121 hv u14_114
  have u17_230 : ¬ Q {1, 3, 4, 9} := by
    intro hv
    exact c727 h hv n49
  have u18_99 : T {3, 7, 9} := by
    by_contra hv
    exact c1479 h a304 hv
  have u19_124 : ¬ Q {0, 1, 2, 6} := by
    intro hv
    exact c2239 h hv u18_99 u13_103
  have u20_93 : T {3, 5, 8} := by
    by_contra hv
    exact c1395 h a311 hv
  have u21_94 : T {3, 5, 9} := by
    by_contra hv
    exact c1410 h a311 hv
  have u22_125 : ¬ Q {0, 1, 2, 7} := by
    intro hv
    exact c2373 h hv u20_93 u16_107
  have u23_122 : ¬ Q {0, 1, 2, 4} := by
    intro hv
    exact c1949 h hv u21_94 u5_117
  have u24_127 : Q {0, 1, 2, 9} := by
    by_contra hv
    exact c4 h u1_121 u23_122 u6_123 u19_124 u22_125 u9_126 hv
  have u25_86 : ¬ T {3, 4, 5} := by
    intro hv
    exact c2643 h u24_127 hv u5_117
  have u26_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c2763 h u24_127 hv u8_111 u5_117
  have u27_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1288 h hv u25_86
  have u28_31 : T {0, 6, 7} := by
    by_contra hv
    exact c31528 h h0 hv u27_298 u26_95 n49 u3_118
  have u29_265 : ¬ Q {2, 3, 4, 9} := by
    intro hv
    exact c22083 h hv u28_31 u8_111 u5_117
  have u30_38 : ¬ T {1, 2, 4} := by
    intro hv
    exact c28421 h a311 u28_31 hv
  have u31_302 : Q {3, 4, 6, 9} := by
    by_contra hv
    exact c1349 h a304 u15_174 u17_230 u29_265 u7_299 hv u10_305
  have u32_41 : T {1, 2, 7} := by
    by_contra hv
    exact c28468 h a311 u30_38 u12_40 hv
  exact c27159 h u31_302 u11_29 u32_41

theorem c31530 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {1, 2, 4} → ¬ T {3, 6, 7} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 2, 5, 8} → T {0, 5, 8} → Q {3, 4, 7, 9} → False := by
  classical
  intro n38 n95 n141 n198 n162 a29 a304
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u1_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u2_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u3_196 : ¬ Q {0, 5, 6, 8} := by
    intro hv
    exact c12303 h hv u0_37 u2_109
  have u4_177 : ¬ Q {0, 3, 5, 8} := by
    intro hv
    exact c9642 h hv n38 u1_118
  have u5_200 : ¬ Q {0, 5, 8, 9} := by
    intro hv
    exact c12864 h hv n38 n95
  exact c31443 h u4_177 n141 a29 u5_200 n162 n198 u3_196

theorem c31531 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 1, 2, 9} → T {5, 8, 9} → ¬ T {1, 3, 9} → Q {3, 4, 7, 9} → False := by
  classical
  intro a127 a116 n49 a304
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  have u1_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  have u2_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  have u3_109 : T {4, 7, 9} := by
    by_contra hv
    exact c1629 h a304 hv
  have u4_90 : T {3, 4, 9} := by
    by_contra hv
    exact c1348 h a304 hv
  have u5_118 : ¬ T {6, 7, 9} := by
    intro hv
    exact c31520 h h0 hv a304
  have u6_103 : T {4, 5, 8} := by
    by_contra hv
    exact c1806 h u1_121 hv u5_118
  have u7_114 : ¬ T {5, 7, 8} := by
    intro hv
    exact c1883 h u1_121 u6_103 hv a116
  have u8_107 : T {4, 6, 9} := by
    by_contra hv
    exact c1814 h u1_121 hv u7_114
  have u9_141 : ¬ Q {0, 1, 5, 8} := by
    intro hv
    exact c4717 h hv u4_90 u8_107 u3_109
  have u10_198 : ¬ Q {0, 5, 7, 8} := by
    intro hv
    exact c1698 h hv u7_114
  have u11_105 : ¬ T {4, 6, 7} := by
    intro hv
    exact c1811 h u1_121 hv a116
  have u12_162 : ¬ Q {0, 2, 5, 8} := by
    intro hv
    exact c7548 h hv n49 u11_105
  have u13_117 : T {6, 7, 8} := by
    by_contra hv
    exact c1898 h u1_121 u11_105 hv u5_118
  have u14_111 : T {5, 6, 7} := by
    by_contra hv
    exact c1896 h u1_121 u11_105 hv u5_118
  have u15_189 : ¬ Q {0, 4, 6, 7} := by
    intro hv
    exact c11323 h hv u2_37 a116
  have u16_29 : T {0, 5, 8} := by
    by_contra hv
    exact c31527 h h0 hv n49 a304
  have u17_202 : ¬ Q {0, 6, 7, 9} := by
    intro hv
    exact c1758 h hv u5_118
  have u18_112 : ¬ T {5, 6, 8} := by
    intro hv
    exact c27423 h a304 u0_1 hv
  have u19_43 : T {1, 2, 9} := by
    by_contra hv
    exact c633 h a127 hv
  have u20_86 : ¬ T {3, 4, 5} := by
    intro hv
    exact c2643 h a127 hv u13_117
  have u21_95 : ¬ T {3, 6, 7} := by
    intro hv
    exact c2763 h a127 hv u14_111 u13_117
  have u22_93 : T {3, 5, 8} := by
    by_contra hv
    exact c2754 h a127 hv u18_112 u7_114
  have u23_179 : ¬ Q {0, 3, 6, 7} := by
    intro hv
    exact c9929 h hv u19_43 u6_103
  have u24_298 : ¬ Q {3, 4, 5, 8} := by
    intro hv
    exact c1288 h hv u20_86
  have u25_164 : ¬ Q {0, 2, 6, 7} := by
    intro hv
    exact c7945 h hv u22_93 u6_103 a116
  have u26_143 : ¬ Q {0, 1, 6, 7} := by
    intro hv
    exact c5005 h hv u22_93 u6_103 a116
  have u27_31 : T {0, 6, 7} := by
    by_contra hv
    exact c31528 h h0 hv u24_298 u21_95 n49 u5_118
  have u28_38 : T {1, 2, 4} := by
    by_contra hv
    exact c31530 h h0 hv u21_95 u9_141 u10_198 u12_162 u16_29 a304
  have u29_195 : ¬ Q {0, 5, 6, 7} := by
    intro hv
    exact c12185 h hv u2_37 u28_38 u19_43
  have u30_201 : ¬ Q {0, 6, 7, 8} := by
    intro hv
    exact c13025 h hv u2_37 u28_38 u19_43
  exact c452 h u27_31 u26_143 u25_164 u23_179 u15_189 u29_195 u30_201 u17_202

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases103
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases103.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31532 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 1, 2, 4} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 1, 2, 5} → ¬ Q {0, 1, 2, 8} → False := by
  classical
  intro n122 n125 n124 n127 n123 n126
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c4 h u0_121 n122 n123 n124 n125 n126 n127

theorem c31533 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 1, 3, 5} → ¬ Q {0, 1, 3, 8} → ¬ Q {0, 1, 3, 4} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 1, 3, 6} → False := by
  classical
  intro n129 n132 n128 n133 n131 n130
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c19 h u0_121 n128 n129 n130 n131 n132 n133

theorem c31534 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 2, 3, 4} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 3, 6} → False := by
  classical
  intro n153 n150 n149 n154 n152 n151
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c124 h u0_121 n149 n150 n151 n152 n153 n154

theorem c31535 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 2, 3, 5} → ¬ Q {1, 2, 3, 8} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 3, 7} → ¬ Q {1, 2, 3, 4} → False := by
  classical
  intro n206 n209 n210 n207 n208 n205
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c544 h u0_121 n205 n206 n207 n208 n209 n210

theorem c31537 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {0, 4, 5, 6} → False := by
  classical
  intro a241 n276 n296 n185
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  exact c1506 h a241 n185 n276 n296 u0_316 u1_317 u2_318

theorem c31538 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {1, 4, 5, 6} → False := by
  classical
  intro a276 n185 n296 n241
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u2_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  exact c1508 h a276 n185 n241 n296 u0_316 u1_317 u2_318

theorem c31548 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {3, 4, 5, 8} → False := by
  classical
  intro a278 n243 n187 n298
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u2_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  exact c1538 h a278 n187 n243 n298 u0_317 u1_319 u2_321

theorem c31555 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → False := by
  classical
  intro a189 n300 n280 n245
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  exact c1564 h a189 n245 n280 n300 u0_316 u1_322 u2_323

theorem c31556 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → False := by
  classical
  intro a245 n300 n280 n189
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  exact c1566 h a245 n189 n280 n300 u0_316 u1_322 u2_323

theorem c31557 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → False := by
  classical
  intro a280 n245 n189 n300
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  exact c1568 h a280 n189 n245 n300 u0_316 u1_322 u2_323

theorem c31558 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → False := by
  classical
  intro a300 n245 n189 n280
  have u0_316 : ¬ Q {4, 5, 6, 7} := by
    intro hv
    exact c31221 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  exact c1570 h a300 n189 n245 n280 u0_316 u1_322 u2_323

theorem c31560 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {3, 4, 6, 8} → False := by
  classical
  intro a246 n190 n281 n301
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_322 : ¬ Q {4, 6, 7, 8} := by
    intro hv
    exact c31215 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  exact c1581 h a246 n190 n281 n301 u0_317 u1_322 u2_324

theorem c31563 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {3, 4, 6, 9} → False := by
  classical
  intro a191 n282 n247 n302
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  exact c1594 h a191 n247 n282 n302 u0_318 u1_323 u2_324

theorem c31564 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {3, 4, 6, 9} → Q {1, 4, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {0, 4, 6, 9} → False := by
  classical
  intro n302 a247 n282 n191
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  exact c1596 h a247 n191 n282 n302 u0_318 u1_323 u2_324

theorem c31565 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {0, 4, 6, 9} → False := by
  classical
  intro a282 n247 n302 n191
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  exact c1598 h a282 n191 n247 n302 u0_318 u1_323 u2_324

theorem c31572 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 7, 9} → ¬ Q {0, 4, 7, 9} → T {4, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → False := by
  classical
  intro n249 n193 a109 n304 n284
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  exact c1622 h a109 n193 n249 n284 n304 u0_320 u1_323 u2_325

theorem c31573 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → False := by
  classical
  intro a193 n284 n249 n304
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  exact c1624 h a193 n249 n284 n304 u0_320 u1_323 u2_325

theorem c31574 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {0, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → False := by
  classical
  intro a249 n284 n193 n304
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  exact c1626 h a249 n193 n284 n304 u0_320 u1_323 u2_325

theorem c31576 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → Q {3, 4, 7, 9} → ¬ Q {0, 4, 7, 9} → False := by
  classical
  intro n249 n284 a304 n193
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u2_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  exact c1630 h a304 n193 n249 n284 u0_320 u1_323 u2_325

theorem c31585 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {0, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → T {5, 6, 8} → False := by
  classical
  intro n196 n287 n252 n307 a112
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  exact c1667 h a112 n196 n252 n287 n307 u0_317 u1_326 u2_328

theorem c31586 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → False := by
  classical
  intro a196 n287 n252 n307
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  exact c1669 h a196 n252 n287 n307 u0_317 u1_326 u2_328

theorem c31587 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → False := by
  classical
  intro a252 n307 n196 n287
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  exact c1671 h a252 n196 n287 n307 u0_317 u1_326 u2_328

theorem c31588 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → False := by
  classical
  intro a287 n196 n252 n307
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  exact c1673 h a287 n196 n252 n307 u0_317 u1_326 u2_328

theorem c31589 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → False := by
  classical
  intro a307 n252 n196 n287
  have u0_317 : ¬ Q {4, 5, 6, 8} := by
    intro hv
    exact c31220 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  exact c1675 h a307 n196 n252 n287 u0_317 u1_326 u2_328

theorem c31594 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {2, 5, 6, 9} → False := by
  classical
  intro a308 n253 n197 n288
  have u0_318 : ¬ Q {4, 5, 6, 9} := by
    intro hv
    exact c31219 h h0 hv
  have u1_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u2_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  exact c1690 h a308 n197 n253 n288 u0_318 u1_327 u2_328

theorem c31595 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → T {5, 7, 8} → False := by
  classical
  intro n254 n289 n309 n198 a114
  have u0_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1697 h a114 n198 n254 n289 n309 u0_319 u1_326 u2_329

theorem c31596 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → False := by
  classical
  intro a198 n289 n254 n309
  have u0_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1699 h a198 n254 n289 n309 u0_319 u1_326 u2_329

theorem c31597 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → False := by
  classical
  intro a254 n309 n289 n198
  have u0_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1701 h a254 n198 n289 n309 u0_319 u1_326 u2_329

theorem c31598 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → False := by
  classical
  intro a289 n254 n198 n309
  have u0_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1703 h a289 n198 n254 n309 u0_319 u1_326 u2_329

theorem c31599 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → False := by
  classical
  intro a309 n254 n289 n198
  have u0_319 : ¬ Q {4, 5, 7, 8} := by
    intro hv
    exact c31218 h h0 hv
  have u1_326 : ¬ Q {5, 6, 7, 8} := by
    intro hv
    exact c31211 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1705 h a309 n198 n254 n289 u0_319 u1_326 u2_329

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases104
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases104.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31601 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {0, 5, 7, 9} → False := by
  classical
  intro a255 n310 n290 n199
  have u0_320 : ¬ Q {4, 5, 7, 9} := by
    intro hv
    exact c31217 h h0 hv
  have u1_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1716 h a255 n199 n290 n310 u0_320 u1_327 u2_329

theorem c31604 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → False := by
  classical
  intro a200 n291 n256 n311
  have u0_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1729 h a200 n256 n291 n311 u0_321 u1_328 u2_329

theorem c31606 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → False := by
  classical
  intro a291 n256 n200 n311
  have u0_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1733 h a291 n200 n256 n311 u0_321 u1_328 u2_329

theorem c31607 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → Q {3, 5, 8, 9} → False := by
  classical
  intro n291 n200 n256 a311
  have u0_321 : ¬ Q {4, 5, 8, 9} := by
    intro hv
    exact c31216 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  exact c1735 h a311 n200 n256 n291 u0_321 u1_328 u2_329

theorem c31614 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {2, 6, 7, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {3, 6, 7, 9} → Q {1, 6, 7, 9} → False := by
  classical
  intro n293 n202 n313 a258
  have u0_323 : ¬ Q {4, 6, 7, 9} := by
    intro hv
    exact c31214 h h0 hv
  have u1_327 : ¬ Q {5, 6, 7, 9} := by
    intro hv
    exact c31210 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  exact c1761 h a258 n202 n293 n313 u0_323 u1_327 u2_330

theorem c31621 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 6, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {2, 6, 8, 9} → False := by
  classical
  intro a314 n259 n203 n294
  have u0_324 : ¬ Q {4, 6, 8, 9} := by
    intro hv
    exact c31213 h h0 hv
  have u1_328 : ¬ Q {5, 6, 8, 9} := by
    intro hv
    exact c31209 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  exact c1780 h a314 n203 n259 n294 u0_324 u1_328 u2_330

theorem c31622 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ Q {1, 7, 8, 9} → T {7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → ¬ Q {2, 7, 8, 9} → False := by
  classical
  intro n260 a120 n204 n315 n295
  have u0_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  exact c1787 h a120 n204 n260 n295 n315 u0_325 u1_329 u2_330

theorem c31624 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 7, 8, 9} → ¬ Q {2, 7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  classical
  intro a260 n295 n204 n315
  have u0_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  exact c1791 h a260 n204 n295 n315 u0_325 u1_329 u2_330

theorem c31625 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {1, 7, 8, 9} → False := by
  classical
  intro a295 n315 n204 n260
  have u0_325 : ¬ Q {4, 7, 8, 9} := by
    intro hv
    exact c31212 h h0 hv
  have u1_329 : ¬ Q {5, 7, 8, 9} := by
    intro hv
    exact c31208 h h0 hv
  have u2_330 : ¬ Q {6, 7, 8, 9} := by
    intro hv
    exact c31207 h h0 hv
  exact c1793 h a295 n204 n260 n315 u0_325 u1_329 u2_330

theorem c31627 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 6} → ¬ T {7, 8, 9} → False := by
  classical
  intro n101 n120
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1802 h u0_121 n101 n120

theorem c31628 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a101 a120
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1803 h u0_121 a101 a120

theorem c31629 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → ¬ T {6, 8, 9} → False := by
  classical
  intro n102 n119
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1804 h u0_121 n102 n119

theorem c31630 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 7} → T {6, 8, 9} → False := by
  classical
  intro a102 a119
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1805 h u0_121 a102 a119

theorem c31631 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 8} → ¬ T {6, 7, 9} → False := by
  classical
  intro n103 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1806 h u0_121 n103 n118

theorem c31632 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 8} → T {6, 7, 9} → False := by
  classical
  intro a103 a118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1807 h u0_121 a103 a118

theorem c31633 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 9} → ¬ T {6, 7, 8} → False := by
  classical
  intro n104 n117
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1808 h u0_121 n104 n117

theorem c31634 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 9} → T {6, 7, 8} → False := by
  classical
  intro a104 a117
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1809 h u0_121 a104 a117

theorem c31635 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 7} → ¬ T {5, 8, 9} → False := by
  classical
  intro n105 n116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1810 h u0_121 n105 n116

theorem c31636 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 7} → T {5, 8, 9} → False := by
  classical
  intro a105 a116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1811 h u0_121 a105 a116

theorem c31637 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → ¬ T {5, 7, 9} → False := by
  classical
  intro n106 n115
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1812 h u0_121 n106 n115

theorem c31639 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 9} → ¬ T {5, 7, 8} → False := by
  classical
  intro n107 n114
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1814 h u0_121 n107 n114

theorem c31640 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 9} → T {5, 7, 8} → False := by
  classical
  intro a107 a114
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1815 h u0_121 a107 a114

theorem c31641 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 8} → ¬ T {5, 6, 9} → False := by
  classical
  intro n108 n113
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1816 h u0_121 n108 n113

theorem c31642 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → T {5, 6, 9} → False := by
  classical
  intro a108 a113
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1817 h u0_121 a108 a113

theorem c31643 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 9} → ¬ T {5, 6, 8} → False := by
  classical
  intro n109 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1818 h u0_121 n109 n112

theorem c31644 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 9} → T {5, 6, 8} → False := by
  classical
  intro a109 a112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1819 h u0_121 a109 a112

theorem c31645 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 8, 9} → ¬ T {5, 6, 7} → False := by
  classical
  intro n110 n111
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1820 h u0_121 n110 n111

theorem c31646 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 8, 9} → T {5, 6, 7} → False := by
  classical
  intro a110 a111
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1821 h u0_121 a110 a111

theorem c31647 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → ¬ T {4, 5, 6} → ¬ T {4, 5, 8} → False := by
  classical
  intro n102 n101 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1822 h u0_121 n101 n102 n103

theorem c31649 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 6} → ¬ T {4, 5, 7} → ¬ T {4, 5, 9} → False := by
  classical
  intro n101 n102 n104
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1824 h u0_121 n101 n102 n104

theorem c31651 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 9} → ¬ T {4, 5, 6} → ¬ T {4, 5, 8} → False := by
  classical
  intro n104 n101 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1826 h u0_121 n101 n103 n104

theorem c31653 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → ¬ T {4, 5, 9} → ¬ T {4, 5, 8} → False := by
  classical
  intro n102 n104 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1828 h u0_121 n102 n103 n104

theorem c31655 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 6} → ¬ T {4, 6, 8} → ¬ T {4, 6, 7} → False := by
  classical
  intro n101 n106 n105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1830 h u0_121 n101 n105 n106

theorem c31657 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 6} → ¬ T {4, 6, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro n101 n107 n105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1832 h u0_121 n101 n105 n107

theorem c31658 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 6} → T {4, 6, 9} → T {4, 6, 7} → False := by
  classical
  intro a101 a107 a105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1833 h u0_121 a101 a105 a107

theorem c31659 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → ¬ T {4, 5, 6} → ¬ T {4, 6, 9} → False := by
  classical
  intro n106 n101 n107
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1834 h u0_121 n101 n106 n107

theorem c31660 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 6} → T {4, 6, 8} → T {4, 6, 9} → False := by
  classical
  intro a101 a106 a107
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1835 h u0_121 a101 a106 a107

theorem c31662 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 9} → T {4, 6, 8} → T {4, 6, 7} → False := by
  classical
  intro a107 a106 a105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1837 h u0_121 a105 a106 a107

theorem c31663 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → ¬ T {4, 7, 8} → ¬ T {4, 6, 7} → False := by
  classical
  intro n102 n108 n105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1838 h u0_121 n102 n105 n108

theorem c31665 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → ¬ T {4, 7, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro n102 n109 n105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1840 h u0_121 n102 n105 n109

theorem c31666 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  classical
  intro a102 a105 a109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1841 h u0_121 a102 a105 a109

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases105
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases105.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31667 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 7} → ¬ T {4, 7, 8} → ¬ T {4, 7, 9} → False := by
  classical
  intro n102 n108 n109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1842 h u0_121 n102 n108 n109

theorem c31668 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 7} → T {4, 7, 8} → T {4, 7, 9} → False := by
  classical
  intro a102 a108 a109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1843 h u0_121 a102 a108 a109

theorem c31669 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 8} → ¬ T {4, 7, 9} → ¬ T {4, 6, 7} → False := by
  classical
  intro n108 n109 n105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1844 h u0_121 n105 n108 n109

theorem c31670 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → T {4, 6, 7} → T {4, 7, 9} → False := by
  classical
  intro a108 a105 a109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1845 h u0_121 a105 a108 a109

theorem c31671 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → ¬ T {4, 7, 8} → ¬ T {4, 5, 8} → False := by
  classical
  intro n106 n108 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1846 h u0_121 n103 n106 n108

theorem c31672 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → T {4, 6, 8} → T {4, 5, 8} → False := by
  classical
  intro a108 a106 a103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1847 h u0_121 a103 a106 a108

theorem c31673 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 8, 9} → ¬ T {4, 6, 8} → ¬ T {4, 5, 8} → False := by
  classical
  intro n110 n106 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1848 h u0_121 n103 n106 n110

theorem c31675 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 8} → ¬ T {4, 8, 9} → ¬ T {4, 5, 8} → False := by
  classical
  intro n108 n110 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1850 h u0_121 n103 n108 n110

theorem c31677 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → ¬ T {4, 7, 8} → ¬ T {4, 8, 9} → False := by
  classical
  intro n106 n108 n110
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1852 h u0_121 n106 n108 n110

theorem c31678 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → T {4, 8, 9} → T {4, 6, 8} → False := by
  classical
  intro a108 a110 a106
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1853 h u0_121 a106 a108 a110

theorem c31680 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  classical
  intro a104 a107 a109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1855 h u0_121 a104 a107 a109

theorem c31681 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 9} → ¬ T {4, 8, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n104 n110 n107
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1856 h u0_121 n104 n107 n110

theorem c31683 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 8, 9} → ¬ T {4, 5, 9} → ¬ T {4, 7, 9} → False := by
  classical
  intro n110 n104 n109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1858 h u0_121 n104 n109 n110

theorem c31685 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 8, 9} → ¬ T {4, 7, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n110 n109 n107
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1860 h u0_121 n107 n109 n110

theorem c31690 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 5, 6} → T {5, 6, 9} → T {5, 6, 7} → False := by
  classical
  intro a101 a113 a111
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1865 h u0_121 a101 a111 a113

theorem c31691 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 9} → ¬ T {4, 5, 6} → ¬ T {5, 6, 8} → False := by
  classical
  intro n113 n101 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1866 h u0_121 n101 n112 n113

theorem c31692 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 9} → T {5, 6, 8} → T {4, 5, 6} → False := by
  classical
  intro a113 a112 a101
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1867 h u0_121 a101 a112 a113

theorem c31693 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 7} → ¬ T {5, 6, 9} → ¬ T {5, 6, 8} → False := by
  classical
  intro n111 n113 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1868 h u0_121 n111 n112 n113

theorem c31703 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 7, 8} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  classical
  intro n114 n103 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1878 h u0_121 n103 n112 n114

theorem c31704 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  classical
  intro a112 a103 a114
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1879 h u0_121 a103 a112 a114

theorem c31705 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  classical
  intro n116 n103 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1880 h u0_121 n103 n112 n116

theorem c31706 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  classical
  intro a112 a103 a116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1881 h u0_121 a103 a112 a116

theorem c31707 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ T {5, 7, 8} → ¬ T {4, 5, 8} → False := by
  classical
  intro n116 n114 n103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1882 h u0_121 n103 n114 n116

theorem c31708 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 8} → T {5, 8, 9} → T {4, 5, 8} → False := by
  classical
  intro a114 a116 a103
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1883 h u0_121 a103 a114 a116

theorem c31709 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 8, 9} → ¬ T {5, 7, 8} → ¬ T {5, 6, 8} → False := by
  classical
  intro n116 n114 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1884 h u0_121 n112 n114 n116

theorem c31710 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 8} → T {5, 7, 8} → T {5, 8, 9} → False := by
  classical
  intro a112 a114 a116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1885 h u0_121 a112 a114 a116

theorem c31711 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 9} → ¬ T {5, 7, 9} → ¬ T {4, 5, 9} → False := by
  classical
  intro n113 n115 n104
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1886 h u0_121 n104 n113 n115

theorem c31712 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 9} → T {4, 5, 9} → T {5, 6, 9} → False := by
  classical
  intro a115 a104 a113
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1887 h u0_121 a104 a113 a115

theorem c31714 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 9} → T {4, 5, 9} → T {5, 8, 9} → False := by
  classical
  intro a113 a104 a116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1889 h u0_121 a104 a113 a116

theorem c31715 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 5, 9} → ¬ T {5, 7, 9} → ¬ T {5, 8, 9} → False := by
  classical
  intro n104 n115 n116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1890 h u0_121 n104 n115 n116

theorem c31718 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 9} → T {5, 7, 9} → T {5, 8, 9} → False := by
  classical
  intro a113 a115 a116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1893 h u0_121 a113 a115 a116

theorem c31720 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 8} → T {5, 6, 7} → T {4, 6, 7} → False := by
  classical
  intro a117 a111 a105
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1895 h u0_121 a105 a111 a117

theorem c31721 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 7} → ¬ T {4, 6, 7} → ¬ T {6, 7, 9} → False := by
  classical
  intro n111 n105 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1896 h u0_121 n105 n111 n118

theorem c31722 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  classical
  intro a111 a105 a118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1897 h u0_121 a105 a111 a118

theorem c31723 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 8} → ¬ T {4, 6, 7} → ¬ T {6, 7, 9} → False := by
  classical
  intro n117 n105 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1898 h u0_121 n105 n117 n118

theorem c31724 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 8} → T {4, 6, 7} → T {6, 7, 9} → False := by
  classical
  intro a117 a105 a118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1899 h u0_121 a105 a117 a118

theorem c31725 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 8} → ¬ T {5, 6, 7} → ¬ T {6, 7, 9} → False := by
  classical
  intro n117 n111 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1900 h u0_121 n111 n117 n118

theorem c31726 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 6, 7} → T {6, 7, 8} → T {6, 7, 9} → False := by
  classical
  intro a111 a117 a118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1901 h u0_121 a111 a117 a118

theorem c31727 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 6, 8} → ¬ T {6, 7, 8} → ¬ T {5, 6, 8} → False := by
  classical
  intro n106 n117 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1902 h u0_121 n106 n112 n117

theorem c31731 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → ¬ T {4, 6, 8} → ¬ T {6, 7, 8} → False := by
  classical
  intro n119 n106 n117
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1906 h u0_121 n106 n117 n119

theorem c31732 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 6, 8} → T {6, 8, 9} → T {6, 7, 8} → False := by
  classical
  intro a106 a119 a117
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1907 h u0_121 a106 a117 a119

theorem c31733 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 8} → ¬ T {6, 8, 9} → ¬ T {5, 6, 8} → False := by
  classical
  intro n117 n119 n112
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1908 h u0_121 n112 n117 n119

theorem c31735 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 6, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  classical
  intro n113 n107 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1910 h u0_121 n107 n113 n118

theorem c31737 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → ¬ T {5, 6, 9} → ¬ T {4, 6, 9} → False := by
  classical
  intro n119 n113 n107
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1912 h u0_121 n107 n113 n119

theorem c31738 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 8, 9} → T {5, 6, 9} → T {4, 6, 9} → False := by
  classical
  intro a119 a113 a107
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1913 h u0_121 a107 a113 a119

theorem c31739 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  classical
  intro n119 n107 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1914 h u0_121 n107 n118 n119

theorem c31741 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → ¬ T {5, 6, 9} → ¬ T {6, 7, 9} → False := by
  classical
  intro n119 n113 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1916 h u0_121 n113 n118 n119

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases106
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases106.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31742 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 8, 9} → T {5, 6, 9} → T {6, 7, 9} → False := by
  classical
  intro a119 a113 a118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1917 h u0_121 a113 a118 a119

theorem c31744 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 8} → T {4, 7, 8} → T {5, 7, 8} → False := by
  classical
  intro a117 a108 a114
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1919 h u0_121 a108 a114 a117

theorem c31745 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {4, 7, 8} → ¬ T {7, 8, 9} → ¬ T {5, 7, 8} → False := by
  classical
  intro n108 n120 n114
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1920 h u0_121 n108 n114 n120

theorem c31747 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 8} → ¬ T {7, 8, 9} → ¬ T {4, 7, 8} → False := by
  classical
  intro n117 n120 n108
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1922 h u0_121 n108 n117 n120

theorem c31748 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {4, 7, 8} → T {7, 8, 9} → T {6, 7, 8} → False := by
  classical
  intro a108 a120 a117
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1923 h u0_121 a108 a117 a120

theorem c31750 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {6, 7, 8} → T {7, 8, 9} → T {5, 7, 8} → False := by
  classical
  intro a117 a120 a114
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1925 h u0_121 a114 a117 a120

theorem c31751 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 9} → ¬ T {5, 7, 9} → ¬ T {4, 7, 9} → False := by
  classical
  intro n118 n115 n109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1926 h u0_121 n109 n115 n118

theorem c31752 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {5, 7, 9} → T {6, 7, 9} → T {4, 7, 9} → False := by
  classical
  intro a115 a118 a109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1927 h u0_121 a109 a115 a118

theorem c31755 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 7, 9} → ¬ T {4, 7, 9} → ¬ T {7, 8, 9} → False := by
  classical
  intro n118 n109 n120
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1930 h u0_121 n109 n118 n120

theorem c31756 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {7, 8, 9} → T {6, 7, 9} → T {4, 7, 9} → False := by
  classical
  intro a120 a118 a109
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1931 h u0_121 a109 a118 a120

theorem c31757 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {5, 7, 9} → ¬ T {7, 8, 9} → ¬ T {6, 7, 9} → False := by
  classical
  intro n115 n120 n118
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1932 h u0_121 n115 n118 n120

theorem c31764 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {7, 8, 9} → T {4, 8, 9} → T {6, 8, 9} → False := by
  classical
  intro a120 a110 a119
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1939 h u0_121 a110 a119 a120

theorem c31765 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    ¬ T {6, 8, 9} → ¬ T {7, 8, 9} → ¬ T {5, 8, 9} → False := by
  classical
  intro n119 n120 n116
  have u0_121 : Q {0, 1, 2, 3} := by
    by_contra hv
    exact c31202 h0 hv
  exact c1940 h u0_121 n116 n119 n120

theorem c31767 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a185 a120
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c10763 h a185 u0_37 a120

theorem c31769 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → Q {0, 4, 5, 6} → T {1, 2, 9} → False := by
  classical
  intro a41 a185 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c10785 h a185 u0_37 a41 a43

theorem c31777 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 7} → T {6, 8, 9} → False := by
  classical
  intro a186 a119
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c10903 h a186 u0_37 a119

theorem c31779 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 7} → T {1, 2, 9} → T {1, 2, 6} → False := by
  classical
  intro a186 a43 a40
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c10925 h a186 u0_37 a40 a43

theorem c31785 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 7} → T {2, 3, 6} → T {2, 3, 9} → False := by
  classical
  intro a186 a67 a70
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c10965 h a186 u0_37 a67 a70

theorem c31787 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 8} → T {6, 7, 9} → False := by
  classical
  intro a187 a118
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11043 h a187 u0_37 a118

theorem c31789 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 8} → T {1, 2, 6} → T {1, 2, 9} → False := by
  classical
  intro a187 a40 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11065 h a187 u0_37 a40 a43

theorem c31790 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 8} → T {1, 2, 7} → T {1, 2, 9} → False := by
  classical
  intro a187 a41 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11067 h a187 u0_37 a41 a43

theorem c31797 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 5, 9} → T {6, 7, 8} → False := by
  classical
  intro a188 a117
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11183 h a188 u0_37 a117

theorem c31807 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → T {5, 8, 9} → False := by
  classical
  intro a189 a116
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11323 h a189 u0_37 a116

theorem c31809 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → T {1, 2, 5} → T {1, 2, 9} → False := by
  classical
  intro a189 a39 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11345 h a189 u0_37 a39 a43

theorem c31810 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → T {1, 2, 8} → T {1, 2, 9} → False := by
  classical
  intro a189 a42 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11347 h a189 u0_37 a42 a43

theorem c31815 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → T {2, 3, 5} → T {2, 3, 9} → False := by
  classical
  intro a189 a66 a70
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11385 h a189 u0_37 a66 a70

theorem c31816 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 7} → T {2, 3, 8} → T {2, 3, 9} → False := by
  classical
  intro a189 a69 a70
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11387 h a189 u0_37 a69 a70

theorem c31817 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 6, 8} → T {5, 7, 9} → False := by
  classical
  intro a190 a115
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11463 h a190 u0_37 a115

theorem c31819 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → Q {0, 4, 6, 8} → T {1, 2, 9} → False := by
  classical
  intro a39 a190 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11485 h a190 u0_37 a39 a43

theorem c31820 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → Q {0, 4, 6, 8} → T {1, 2, 9} → False := by
  classical
  intro a41 a190 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11487 h a190 u0_37 a41 a43

theorem c31837 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 8} → T {5, 6, 9} → False := by
  classical
  intro a192 a113
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11743 h a192 u0_37 a113

theorem c31840 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 8} → T {1, 2, 9} → T {1, 2, 6} → False := by
  classical
  intro a192 a43 a40
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11767 h a192 u0_37 a40 a43

theorem c31846 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 8} → T {2, 3, 6} → T {2, 3, 9} → False := by
  classical
  intro a192 a67 a70
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11807 h a192 u0_37 a67 a70

theorem c31847 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 9} → T {5, 6, 8} → False := by
  classical
  intro a193 a112
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11883 h a193 u0_37 a112

theorem c31848 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → Q {0, 4, 7, 9} → T {1, 2, 6} → False := by
  classical
  intro a39 a193 a40
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11903 h a193 u0_37 a39 a40

theorem c31851 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 9} → T {1, 3, 5} → T {1, 3, 6} → False := by
  classical
  intro a193 a45 a46
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11911 h a193 u0_37 a45 a46

theorem c31853 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 7, 9} → T {1, 3, 8} → T {1, 3, 6} → False := by
  classical
  intro a193 a48 a46
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c11915 h a193 u0_37 a46 a48

theorem c31857 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 4, 8, 9} → T {5, 6, 7} → False := by
  classical
  intro a194 a111
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12023 h a194 u0_37 a111

theorem c31869 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 6, 7} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a195 a38 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12185 h a195 u0_37 a38 a43

theorem c31877 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 6, 8} → T {4, 7, 9} → False := by
  classical
  intro a196 a109
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12303 h a196 u0_37 a109

theorem c31880 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → T {1, 2, 9} → Q {0, 5, 6, 8} → False := by
  classical
  intro a41 a43 a196
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12327 h a196 u0_37 a41 a43

theorem c31881 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 4} → T {1, 3, 7} → Q {0, 5, 6, 8} → False := by
  classical
  intro a44 a47 a196
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12331 h a196 u0_37 a44 a47

theorem c31884 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 4} → Q {0, 5, 6, 8} → T {2, 3, 7} → False := by
  classical
  intro a65 a196 a68
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12363 h a196 u0_37 a65 a68

theorem c31885 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 4} → T {2, 3, 9} → Q {0, 5, 6, 8} → False := by
  classical
  intro a65 a70 a196
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12365 h a196 u0_37 a65 a70

theorem c31886 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 7} → T {2, 3, 9} → Q {0, 5, 6, 8} → False := by
  classical
  intro a68 a70 a196
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12367 h a196 u0_37 a68 a70

theorem c31887 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 6, 9} → T {4, 7, 8} → False := by
  classical
  intro a197 a108
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12443 h a197 u0_37 a108

theorem c31897 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → T {4, 6, 9} → False := by
  classical
  intro a198 a107
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12583 h a198 u0_37 a107

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases107
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases107.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c31899 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a198 a38 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12605 h a198 u0_37 a38 a43

theorem c31900 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → T {1, 2, 6} → T {1, 2, 9} → False := by
  classical
  intro a198 a40 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12607 h a198 u0_37 a40 a43

theorem c31905 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → T {2, 3, 4} → T {2, 3, 9} → False := by
  classical
  intro a198 a65 a70
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12645 h a198 u0_37 a65 a70

theorem c31906 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 7, 8} → T {2, 3, 6} → T {2, 3, 9} → False := by
  classical
  intro a198 a67 a70
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12647 h a198 u0_37 a67 a70

theorem c31917 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → T {4, 6, 7} → False := by
  classical
  intro a200 a105
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12863 h a200 u0_37 a105

theorem c31918 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → T {1, 2, 6} → T {1, 2, 4} → False := by
  classical
  intro a200 a40 a38
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12883 h a200 u0_37 a38 a40

theorem c31919 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → T {1, 2, 7} → T {1, 2, 4} → False := by
  classical
  intro a200 a41 a38
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12885 h a200 u0_37 a38 a41

theorem c31920 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → T {1, 2, 6} → T {1, 2, 7} → False := by
  classical
  intro a200 a40 a41
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12887 h a200 u0_37 a40 a41

theorem c31923 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → T {1, 3, 6} → T {1, 3, 7} → False := by
  classical
  intro a200 a46 a47
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12895 h a200 u0_37 a46 a47

theorem c31926 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 5, 8, 9} → T {2, 3, 6} → T {2, 3, 7} → False := by
  classical
  intro a200 a67 a68
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c12927 h a200 u0_37 a67 a68

theorem c31929 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 6, 7, 8} → T {1, 2, 4} → T {1, 2, 9} → False := by
  classical
  intro a201 a38 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c13025 h a201 u0_37 a38 a43

theorem c31930 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 6, 7, 8} → T {1, 2, 5} → T {1, 2, 9} → False := by
  classical
  intro a201 a39 a43
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c13027 h a201 u0_37 a39 a43

theorem c31947 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 6, 8, 9} → T {4, 5, 7} → False := by
  classical
  intro a203 a102
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c13283 h a203 u0_37 a102

theorem c31957 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {0, 7, 8, 9} → T {4, 5, 6} → False := by
  classical
  intro a204 a101
  have u0_37 : T {1, 2, 3} := by
    by_contra hv
    exact c31206 h h0 hv
  exact c13423 h a204 u0_37 a101

theorem c31967 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a241 a120
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c18603 h a241 u0_9 a120

theorem c31976 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 5, 6} → T {2, 3, 8} → T {2, 3, 9} → False := by
  classical
  intro a241 a69 a70
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c18667 h a241 u0_9 a69 a70

theorem c31993 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 7} → T {0, 3, 9} → Q {1, 4, 5, 8} → False := by
  classical
  intro a19 a21 a243
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c18915 h a243 u0_9 a19 a21

theorem c32011 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 8} → T {0, 3, 5} → Q {1, 4, 6, 7} → False := by
  classical
  intro a20 a17 a245
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19191 h a245 u0_9 a17 a20

theorem c32015 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 5} → Q {1, 4, 6, 7} → T {2, 3, 9} → False := by
  classical
  intro a66 a245 a70
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19225 h a245 u0_9 a66 a70

theorem c32016 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 8} → Q {1, 4, 6, 7} → T {2, 3, 9} → False := by
  classical
  intro a69 a245 a70
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19227 h a245 u0_9 a69 a70

theorem c32025 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 6, 8} → T {2, 3, 5} → T {2, 3, 9} → False := by
  classical
  intro a246 a66 a70
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19365 h a246 u0_9 a66 a70

theorem c32033 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 8} → T {0, 3, 7} → Q {1, 4, 6, 9} → False := by
  classical
  intro a20 a19 a247
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19475 h a247 u0_9 a19 a20

theorem c32047 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 4, 7, 9} → T {5, 6, 8} → False := by
  classical
  intro a249 a112
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19723 h a249 u0_9 a112

theorem c32052 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 5} → T {0, 3, 8} → Q {1, 4, 7, 9} → False := by
  classical
  intro a17 a20 a249
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c19753 h a249 u0_9 a17 a20

theorem c32085 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 6, 8} → T {2, 3, 4} → T {2, 3, 9} → False := by
  classical
  intro a252 a65 a70
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20205 h a252 u0_9 a65 a70

theorem c32086 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 6, 8} → T {2, 3, 9} → T {2, 3, 7} → False := by
  classical
  intro a252 a70 a68
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20207 h a252 u0_9 a68 a70

theorem c32087 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 6, 9} → T {4, 7, 8} → False := by
  classical
  intro a253 a108
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20283 h a253 u0_9 a108

theorem c32101 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 4} → Q {1, 5, 7, 8} → T {0, 3, 6} → False := by
  classical
  intro a16 a254 a18
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20451 h a254 u0_9 a16 a18

theorem c32117 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 5, 8, 9} → T {4, 6, 7} → False := by
  classical
  intro a256 a105
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20703 h a256 u0_9 a105

theorem c32121 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 4} → T {0, 3, 6} → Q {1, 5, 8, 9} → False := by
  classical
  intro a16 a18 a256
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20731 h a256 u0_9 a16 a18

theorem c32123 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 7} → T {0, 3, 6} → Q {1, 5, 8, 9} → False := by
  classical
  intro a19 a18 a256
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20735 h a256 u0_9 a18 a19

theorem c32126 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 6} → T {2, 3, 7} → Q {1, 5, 8, 9} → False := by
  classical
  intro a67 a68 a256
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20767 h a256 u0_9 a67 a68

theorem c32137 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 6, 7, 9} → T {4, 5, 8} → False := by
  classical
  intro a258 a103
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c20983 h a258 u0_9 a103

theorem c32147 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 6, 8, 9} → T {4, 5, 7} → False := by
  classical
  intro a259 a102
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c21123 h a259 u0_9 a102

theorem c32148 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 6, 8, 9} → T {0, 2, 5} → T {0, 2, 4} → False := by
  classical
  intro a259 a11 a10
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c21143 h a259 u0_9 a10 a11

theorem c32157 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {1, 7, 8, 9} → T {4, 5, 6} → False := by
  classical
  intro a260 a101
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c21263 h a260 u0_9 a101

theorem c32166 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {2, 3, 5} → Q {1, 7, 8, 9} → T {2, 3, 6} → False := by
  classical
  intro a66 a260 a67
  have u0_9 : T {0, 2, 3} := by
    by_contra hv
    exact c31205 h h0 hv
  exact c21327 h a260 u0_9 a66 a67

theorem c32167 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a276 a120
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c23503 h a276 u0_2 a120

theorem c32176 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 6} → T {1, 3, 8} → T {1, 3, 9} → False := by
  classical
  intro a276 a48 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c23567 h a276 u0_2 a48 a49

theorem c32182 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 7} → T {0, 3, 6} → T {0, 3, 9} → False := by
  classical
  intro a277 a18 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c23673 h a277 u0_2 a18 a21

theorem c32192 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 8} → T {0, 3, 6} → T {0, 3, 9} → False := by
  classical
  intro a278 a18 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c23813 h a278 u0_2 a18 a21

theorem c32193 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 8} → T {0, 3, 7} → T {0, 3, 9} → False := by
  classical
  intro a278 a19 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c23815 h a278 u0_2 a19 a21

theorem c32197 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 5, 9} → T {6, 7, 8} → False := by
  classical
  intro a279 a117
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c23923 h a279 u0_2 a117

theorem c32207 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {5, 8, 9} → False := by
  classical
  intro a280 a116
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24063 h a280 u0_2 a116

theorem c32209 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {0, 1, 5} → T {0, 1, 9} → False := by
  classical
  intro a280 a4 a8
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24085 h a280 u0_2 a4 a8

theorem c32210 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {0, 1, 8} → T {0, 1, 9} → False := by
  classical
  intro a280 a7 a8
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24087 h a280 u0_2 a7 a8

theorem c32211 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {0, 3, 8} → T {0, 3, 5} → False := by
  classical
  intro a280 a20 a17
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24091 h a280 u0_2 a17 a20

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases108
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases108.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c32212 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {0, 3, 5} → T {0, 3, 9} → False := by
  classical
  intro a280 a17 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24093 h a280 u0_2 a17 a21

theorem c32213 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {0, 3, 8} → T {0, 3, 9} → False := by
  classical
  intro a280 a20 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24095 h a280 u0_2 a20 a21

theorem c32215 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 5} → Q {2, 4, 6, 7} → T {1, 3, 9} → False := by
  classical
  intro a45 a280 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24125 h a280 u0_2 a45 a49

theorem c32216 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 7} → T {1, 3, 8} → T {1, 3, 9} → False := by
  classical
  intro a280 a48 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24127 h a280 u0_2 a48 a49

theorem c32225 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 8} → T {1, 3, 5} → T {1, 3, 9} → False := by
  classical
  intro a281 a45 a49
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24265 h a281 u0_2 a45 a49

theorem c32227 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 9} → T {5, 7, 8} → False := by
  classical
  intro a282 a114
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24343 h a282 u0_2 a114

theorem c32229 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 9} → T {0, 1, 8} → T {0, 1, 5} → False := by
  classical
  intro a282 a7 a4
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24365 h a282 u0_2 a4 a7

theorem c32235 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 6, 9} → T {1, 3, 5} → T {1, 3, 8} → False := by
  classical
  intro a282 a45 a48
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24405 h a282 u0_2 a45 a48

theorem c32243 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 7, 8} → T {0, 3, 6} → T {0, 3, 9} → False := by
  classical
  intro a283 a18 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24515 h a283 u0_2 a18 a21

theorem c32247 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 7, 9} → T {5, 6, 8} → False := by
  classical
  intro a284 a112
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24623 h a284 u0_2 a112

theorem c32248 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 1, 5} → Q {2, 4, 7, 9} → T {0, 1, 6} → False := by
  classical
  intro a4 a284 a5
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24643 h a284 u0_2 a4 a5

theorem c32250 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 1, 8} → Q {2, 4, 7, 9} → T {0, 1, 6} → False := by
  classical
  intro a7 a284 a5
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24647 h a284 u0_2 a5 a7

theorem c32252 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 4, 7, 9} → T {0, 3, 5} → T {0, 3, 8} → False := by
  classical
  intro a284 a17 a20
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24653 h a284 u0_2 a17 a20

theorem c32267 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 6, 7} → T {4, 8, 9} → False := by
  classical
  intro a286 a110
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c24903 h a286 u0_2 a110

theorem c32277 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 6, 8} → T {4, 7, 9} → False := by
  classical
  intro a287 a109
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25043 h a287 u0_2 a109

theorem c32282 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 6, 8} → T {0, 3, 4} → T {0, 3, 9} → False := by
  classical
  intro a287 a16 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25073 h a287 u0_2 a16 a21

theorem c32283 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 6, 8} → T {0, 3, 7} → T {0, 3, 9} → False := by
  classical
  intro a287 a19 a21
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25075 h a287 u0_2 a19 a21

theorem c32287 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 6, 9} → T {4, 7, 8} → False := by
  classical
  intro a288 a108
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25183 h a288 u0_2 a108

theorem c32301 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 4} → T {0, 3, 6} → Q {2, 5, 7, 8} → False := by
  classical
  intro a16 a18 a289
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25351 h a289 u0_2 a16 a18

theorem c32303 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 6} → T {0, 3, 9} → Q {2, 5, 7, 8} → False := by
  classical
  intro a18 a21 a289
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25355 h a289 u0_2 a18 a21

theorem c32317 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 5, 8, 9} → T {4, 6, 7} → False := by
  classical
  intro a291 a105
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25603 h a291 u0_2 a105

theorem c32323 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 3, 7} → T {0, 3, 6} → Q {2, 5, 8, 9} → False := by
  classical
  intro a19 a18 a291
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25635 h a291 u0_2 a18 a19

theorem c32324 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 6} → T {1, 3, 4} → Q {2, 5, 8, 9} → False := by
  classical
  intro a46 a44 a291
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25663 h a291 u0_2 a44 a46

theorem c32326 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 3, 6} → T {1, 3, 7} → Q {2, 5, 8, 9} → False := by
  classical
  intro a46 a47 a291
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25667 h a291 u0_2 a46 a47

theorem c32337 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 6, 7, 9} → T {4, 5, 8} → False := by
  classical
  intro a293 a103
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c25883 h a293 u0_2 a103

theorem c32347 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {2, 6, 8, 9} → T {4, 5, 7} → False := by
  classical
  intro a294 a102
  have u0_2 : T {0, 1, 3} := by
    by_contra hv
    exact c31204 h h0 hv
  exact c26023 h a294 u0_2 a102

theorem c32367 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 6} → T {7, 8, 9} → False := by
  classical
  intro a296 a120
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26303 h a296 u0_1 a120

theorem c32374 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → Q {3, 4, 5, 6} → T {1, 2, 8} → False := by
  classical
  intro a41 a296 a42
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26363 h a296 u0_1 a41 a42

theorem c32375 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → Q {3, 4, 5, 6} → T {1, 2, 9} → False := by
  classical
  intro a41 a296 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26365 h a296 u0_1 a41 a43

theorem c32382 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 7} → T {0, 2, 6} → T {0, 2, 9} → False := by
  classical
  intro a297 a12 a15
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26473 h a297 u0_1 a12 a15

theorem c32385 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 7} → T {1, 2, 9} → T {1, 2, 6} → False := by
  classical
  intro a297 a43 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26505 h a297 u0_1 a40 a43

theorem c32387 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 8} → T {6, 7, 9} → False := by
  classical
  intro a298 a118
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26583 h a298 u0_1 a118

theorem c32395 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 8} → T {1, 2, 9} → T {1, 2, 6} → False := by
  classical
  intro a298 a43 a40
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26645 h a298 u0_1 a40 a43

theorem c32396 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 7} → Q {3, 4, 5, 8} → T {1, 2, 9} → False := by
  classical
  intro a41 a298 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26647 h a298 u0_1 a41 a43

theorem c32397 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 9} → T {6, 7, 8} → False := by
  classical
  intro a299 a117
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26723 h a299 u0_1 a117

theorem c32398 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 9} → T {0, 1, 7} → T {0, 1, 6} → False := by
  classical
  intro a299 a6 a5
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26743 h a299 u0_1 a5 a6

theorem c32405 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 9} → T {1, 2, 6} → T {1, 2, 8} → False := by
  classical
  intro a299 a40 a42
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26785 h a299 u0_1 a40 a42

theorem c32406 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 5, 9} → T {1, 2, 7} → T {1, 2, 8} → False := by
  classical
  intro a299 a41 a42
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26787 h a299 u0_1 a41 a42

theorem c32407 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 7} → T {5, 8, 9} → False := by
  classical
  intro a300 a116
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26863 h a300 u0_1 a116

theorem c32411 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {0, 2, 8} → T {0, 2, 5} → Q {3, 4, 6, 7} → False := by
  classical
  intro a14 a11 a300
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26891 h a300 u0_1 a11 a14

theorem c32412 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 7} → T {0, 2, 9} → T {0, 2, 5} → False := by
  classical
  intro a300 a15 a11
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26893 h a300 u0_1 a11 a15

theorem c32415 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 5} → Q {3, 4, 6, 7} → T {1, 2, 9} → False := by
  classical
  intro a39 a300 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26925 h a300 u0_1 a39 a43

theorem c32416 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    T {1, 2, 8} → Q {3, 4, 6, 7} → T {1, 2, 9} → False := by
  classical
  intro a42 a300 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c26927 h a300 u0_1 a42 a43

theorem c32424 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 8} → T {1, 2, 5} → T {1, 2, 7} → False := by
  classical
  intro a301 a39 a41
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27063 h a301 u0_1 a39 a41

theorem c32425 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 8} → T {1, 2, 5} → T {1, 2, 9} → False := by
  classical
  intro a301 a39 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27065 h a301 u0_1 a39 a43

theorem c32426 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 8} → T {1, 2, 7} → T {1, 2, 9} → False := by
  classical
  intro a301 a41 a43
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27067 h a301 u0_1 a41 a43

theorem c32427 (h : TenSystem T Q) (h0 : Q {0, 1, 2, 3}) :
    Q {3, 4, 6, 9} → T {5, 7, 8} → False := by
  classical
  intro a302 a114
  have u0_1 : T {0, 1, 2} := by
    by_contra hv
    exact c31203 h h0 hv
  exact c27143 h a302 u0_1 a114

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

