import Mathlib
import OpenProofs.Lib.BorsukImported.Part02

/-!
Proof sources adapted from openai/math, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, under Apache 2.0.
Individual source links and notices are retained below.

The original files are grouped in dependency order, with a section around each
file to preserve command scope. Local aliases are expanded, conditional lemma
names are updated, and the signed-vertex equivalence has a distinct name.
The sphere rotation homeomorphism is constructed directly.
-/

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases047
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases047.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c15261 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → T {0, 8, 9} → T {3, 4, 6} → False := by
  intro a217 a36 a87
  have hc := h.complementary {1, 2, 5, 7} {0, 8, 9} a217 (by decide) (by decide)
  have he : ( {1, 2, 5, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a36 a87

theorem c15273 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → T {0, 3, 4} → T {0, 4, 6} → T {0, 4, 9} → False := by
  intro a217 a16 a23 a26
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 7} {0, 4} {3, 6, 9} a217 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) a16)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 4} = {0, 4, 9} by decide)) a26)

theorem c15336 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {0, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 9} → False := by
  intro a217 n23 n87 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 7} {4, 6} {0, 3, 9} a217 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c15337 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → T {0, 4, 6} → T {3, 4, 6} → T {4, 6, 9} → False := by
  intro a217 a23 a87 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 7} {4, 6} {0, 3, 9} a217 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c15360 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {0, 6, 8} → ¬ T {3, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a217 n32 n96 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 7} {6, 8} {0, 3, 9} a217 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n32 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c15364 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {3, 6, 8} → ¬ T {4, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a217 n96 n106 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 7} {6, 8} {3, 4, 9} a217 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c15391 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {0, 4, 6} → T {3, 7, 9} → False := by
  intro a218 a23 a99
  have hc := h.complementary {1, 2, 5, 8} {0, 4, 6} a218 (by decide) (by decide)
  have he : ( {1, 2, 5, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a99

theorem c15397 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {0, 6, 7} → T {3, 4, 9} → False := by
  intro a218 a31 a90
  have hc := h.complementary {1, 2, 5, 8} {0, 6, 7} a218 (by decide) (by decide)
  have he : ( {1, 2, 5, 8} : Finset Labels)ᶜ \ {0, 6, 7} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a31 a90

theorem c15437 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {0, 3, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a218 a21 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {0, 9} {3, 4, 7} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c15483 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {0, 4, 7} → T {3, 4, 7} → T {4, 6, 7} → False := by
  intro a218 a24 a88 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {4, 7} {0, 3, 6} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c15489 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {3, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a218 a88 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {4, 7} {3, 6, 9} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c15497 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {3, 4, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a218 a90 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {4, 9} {3, 6, 7} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c15505 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {3, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  intro a218 a95 a105 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {6, 7} {3, 4, 9} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c15510 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → ¬ T {0, 6, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a218 n33 n107 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 8} {6, 9} {0, 4, 7} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n33 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c15519 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {0, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a218 a35 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {7, 9} {0, 4, 6} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c15521 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → T {3, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a218 a99 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 8} {7, 9} {3, 4, 6} a218 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) a99)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c15528 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {0, 3, 8} → ¬ T {4, 6, 7} → False := by
  intro a219 n20 n105
  have hc := h.complementary {1, 2, 5, 9} {0, 3, 8} a219 (by decide) (by decide)
  have he : ( {1, 2, 5, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n105)

theorem c15529 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → T {0, 3, 8} → T {4, 6, 7} → False := by
  intro a219 a20 a105
  have hc := h.complementary {1, 2, 5, 9} {0, 3, 8} a219 (by decide) (by decide)
  have he : ( {1, 2, 5, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a20 a105

theorem c15532 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {0, 4, 7} → ¬ T {3, 6, 8} → False := by
  intro a219 n24 n96
  have hc := h.complementary {1, 2, 5, 9} {0, 4, 7} a219 (by decide) (by decide)
  have he : ( {1, 2, 5, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {3, 6, 8} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n96)

theorem c15533 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → T {0, 4, 7} → T {3, 6, 8} → False := by
  intro a219 a24 a96
  have hc := h.complementary {1, 2, 5, 9} {0, 4, 7} a219 (by decide) (by decide)
  have he : ( {1, 2, 5, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {3, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a24 a96

theorem c15537 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → T {0, 6, 7} → T {3, 4, 8} → False := by
  intro a219 a31 a89
  have hc := h.complementary {1, 2, 5, 9} {0, 6, 7} a219 (by decide) (by decide)
  have he : ( {1, 2, 5, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {3, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a31 a89

theorem c15538 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {0, 6, 8} → ¬ T {3, 4, 7} → False := by
  intro a219 n32 n88
  have hc := h.complementary {1, 2, 5, 9} {0, 6, 8} a219 (by decide) (by decide)
  have he : ( {1, 2, 5, 9} : Finset Labels)ᶜ \ {0, 6, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n32 (hc.mpr n88)

theorem c15567 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → T {0, 3, 7} → T {0, 4, 7} → T {0, 6, 7} → False := by
  intro a219 a19 a24 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 9} {0, 7} {3, 4, 6} a219 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 7} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 7} = {0, 6, 7} by decide)) a31)

theorem c15614 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {0, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a219 n23 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 9} {4, 6} {0, 3, 7} a219 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c15622 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {0, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a219 n24 n88 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 9} {4, 7} {0, 3, 6} a219 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c15623 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → T {0, 4, 7} → T {3, 4, 7} → T {4, 6, 7} → False := by
  intro a219 a24 a88 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 9} {4, 7} {0, 3, 6} a219 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c15638 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {0, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a219 n31 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 5, 9} {6, 7} {0, 3, 4} a219 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c15651 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → T {0, 6, 8} → T {4, 6, 8} → T {6, 7, 8} → False := by
  intro a219 a32 a106 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 9} {6, 8} {0, 4, 7} a219 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) a32)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)

theorem c15662 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → ¬ T {0, 3, 4} → ¬ T {5, 8, 9} → False := by
  intro a220 n16 n116
  have hc := h.complementary {1, 2, 6, 7} {0, 3, 4} a220 (by decide) (by decide)
  have he : ( {1, 2, 6, 7} : Finset Labels)ᶜ \ {0, 3, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n16 (hc.mpr n116)

theorem c15669 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → T {0, 3, 9} → T {4, 5, 8} → False := by
  intro a220 a21 a103
  have hc := h.complementary {1, 2, 6, 7} {0, 3, 9} a220 (by decide) (by decide)
  have he : ( {1, 2, 6, 7} : Finset Labels)ᶜ \ {0, 3, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a21 a103

theorem c15719 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → T {0, 3, 9} → T {0, 5, 9} → T {0, 8, 9} → False := by
  intro a220 a21 a30 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 7} {0, 9} {3, 5, 8} a220 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c15738 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → ¬ T {0, 3, 8} → ¬ T {3, 4, 8} → ¬ T {3, 5, 8} → False := by
  intro a220 n20 n89 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 7} {3, 8} {0, 4, 5} a220 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n20 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 8} = {0, 3, 8} by decide)) ht)
  · exact n89 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 8} = {3, 4, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 8} = {3, 5, 8} by decide)) ht)

theorem c15758 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → ¬ T {0, 4, 5} → ¬ T {4, 5, 8} → ¬ T {4, 5, 9} → False := by
  intro a220 n22 n103 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 7} {4, 5} {0, 8, 9} a220 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c15766 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → ¬ T {0, 4, 8} → ¬ T {4, 5, 8} → ¬ T {4, 8, 9} → False := by
  intro a220 n25 n103 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 7} {4, 8} {0, 5, 9} a220 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) ht)

theorem c15781 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → T {0, 5, 8} → T {3, 5, 8} → T {5, 8, 9} → False := by
  intro a220 a29 a93 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 7} {5, 8} {0, 3, 9} a220 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c15783 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → T {0, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a220 a29 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 7} {5, 8} {0, 4, 9} a220 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c15811 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → T {0, 4, 5} → T {3, 7, 9} → False := by
  intro a221 a22 a99
  have hc := h.complementary {1, 2, 6, 8} {0, 4, 5} a221 (by decide) (by decide)
  have he : ( {1, 2, 6, 8} : Finset Labels)ᶜ \ {0, 4, 5} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a22 a99

theorem c15857 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → T {0, 3, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a221 a21 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 8} {0, 9} {3, 4, 7} a221 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c15869 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → T {3, 4, 5} → T {3, 4, 7} → T {3, 4, 9} → False := by
  intro a221 a86 a88 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 8} {3, 4} {5, 7, 9} a221 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c15888 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → ¬ T {0, 3, 9} → ¬ T {3, 4, 9} → ¬ T {3, 7, 9} → False := by
  intro a221 n21 n90 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 8} {3, 9} {0, 4, 7} a221 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n21 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)

theorem c15915 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → T {0, 4, 9} → T {4, 5, 9} → T {4, 7, 9} → False := by
  intro a221 a26 a104 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 8} {4, 9} {0, 5, 7} a221 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c15939 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → T {0, 7, 9} → T {4, 7, 9} → T {5, 7, 9} → False := by
  intro a221 a35 a109 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 8} {7, 9} {0, 4, 5} a221 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) a115)

theorem c15945 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {0, 3, 5} → T {4, 7, 8} → False := by
  intro a222 a17 a108
  have hc := h.complementary {1, 2, 6, 9} {0, 3, 5} a222 (by decide) (by decide)
  have he : ( {1, 2, 6, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a17 a108

theorem c15946 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ T {0, 3, 7} → ¬ T {4, 5, 8} → False := by
  intro a222 n19 n103
  have hc := h.complementary {1, 2, 6, 9} {0, 3, 7} a222 (by decide) (by decide)
  have he : ( {1, 2, 6, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n103)

theorem c15947 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {0, 3, 7} → T {4, 5, 8} → False := by
  intro a222 a19 a103
  have hc := h.complementary {1, 2, 6, 9} {0, 3, 7} a222 (by decide) (by decide)
  have he : ( {1, 2, 6, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a19 a103

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases049
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases049.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c16605 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → T {0, 6, 8} → T {2, 6, 8} → T {6, 8, 9} → False := by
  intro a226 a32 a81 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 5} {6, 8} {0, 2, 9} a226 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) a32)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 8} = {2, 6, 8} by decide)) a81)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) a119)

theorem c16607 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → T {0, 6, 8} → T {6, 7, 8} → T {6, 8, 9} → False := by
  intro a226 a32 a117 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 5} {6, 8} {0, 7, 9} a226 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) a32)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) a119)

theorem c16611 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → T {0, 6, 9} → T {2, 6, 9} → T {6, 7, 9} → False := by
  intro a226 a33 a82 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 5} {6, 9} {0, 2, 7} a226 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c16639 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → T {0, 8, 9} → T {6, 8, 9} → T {7, 8, 9} → False := by
  intro a226 a36 a119 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 5} {8, 9} {0, 6, 7} a226 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c16645 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {0, 2, 7} → T {5, 8, 9} → False := by
  intro a227 a13 a116
  have hc := h.complementary {1, 3, 4, 6} {0, 2, 7} a227 (by decide) (by decide)
  have he : ( {1, 3, 4, 6} : Finset Labels)ᶜ \ {0, 2, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a13 a116

theorem c16649 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {0, 2, 9} → T {5, 7, 8} → False := by
  intro a227 a15 a114
  have hc := h.complementary {1, 3, 4, 6} {0, 2, 9} a227 (by decide) (by decide)
  have he : ( {1, 3, 4, 6} : Finset Labels)ᶜ \ {0, 2, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a15 a114

theorem c16651 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {0, 5, 7} → T {2, 8, 9} → False := by
  intro a227 a28 a85
  have hc := h.complementary {1, 3, 4, 6} {0, 5, 7} a227 (by decide) (by decide)
  have he : ( {1, 3, 4, 6} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a28 a85

theorem c16745 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {0, 5, 8} → T {2, 5, 8} → T {5, 8, 9} → False := by
  intro a227 a29 a78 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 6} {5, 8} {0, 2, 9} a227 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c16746 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → ¬ T {0, 5, 8} → ¬ T {5, 7, 8} → ¬ T {5, 8, 9} → False := by
  intro a227 n29 n114 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 6} {5, 8} {0, 7, 9} a227 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c16749 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {2, 5, 8} → T {5, 7, 8} → T {5, 8, 9} → False := by
  intro a227 a78 a114 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 6} {5, 8} {2, 7, 9} a227 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c16755 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {0, 5, 9} → T {5, 7, 9} → T {5, 8, 9} → False := by
  intro a227 a30 a115 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 6} {5, 9} {0, 7, 8} a227 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c16779 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → T {0, 8, 9} → T {5, 8, 9} → T {7, 8, 9} → False := by
  intro a227 a36 a116 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 6} {8, 9} {0, 5, 7} a227 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c16782 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → ¬ T {0, 2, 5} → ¬ T {6, 8, 9} → False := by
  intro a228 n11 n119
  have hc := h.complementary {1, 3, 4, 7} {0, 2, 5} a228 (by decide) (by decide)
  have he : ( {1, 3, 4, 7} : Finset Labels)ᶜ \ {0, 2, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n119)

theorem c16784 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → ¬ T {0, 2, 6} → ¬ T {5, 8, 9} → False := by
  intro a228 n12 n116
  have hc := h.complementary {1, 3, 4, 7} {0, 2, 6} a228 (by decide) (by decide)
  have he : ( {1, 3, 4, 7} : Finset Labels)ᶜ \ {0, 2, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n116)

theorem c16788 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → ¬ T {0, 2, 9} → ¬ T {5, 6, 8} → False := by
  intro a228 n15 n112
  have hc := h.complementary {1, 3, 4, 7} {0, 2, 9} a228 (by decide) (by decide)
  have he : ( {1, 3, 4, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n15 (hc.mpr n112)

theorem c16789 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 2, 9} → T {5, 6, 8} → False := by
  intro a228 a15 a112
  have hc := h.complementary {1, 3, 4, 7} {0, 2, 9} a228 (by decide) (by decide)
  have he : ( {1, 3, 4, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a15 a112

theorem c16797 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 6, 8} → T {2, 5, 9} → False := by
  intro a228 a32 a79
  have hc := h.complementary {1, 3, 4, 7} {0, 6, 8} a228 (by decide) (by decide)
  have he : ( {1, 3, 4, 7} : Finset Labels)ᶜ \ {0, 6, 8} = {2, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a32 a79

theorem c16837 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 2, 9} → T {0, 5, 9} → T {0, 8, 9} → False := by
  intro a228 a15 a30 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {0, 9} {2, 5, 8} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c16883 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 5, 8} → T {2, 5, 8} → T {5, 6, 8} → False := by
  intro a228 a29 a78 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {5, 8} {0, 2, 6} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c16885 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 5, 8} → T {2, 5, 8} → T {5, 8, 9} → False := by
  intro a228 a29 a78 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {5, 8} {0, 2, 9} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c16886 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a228 n29 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 7} {5, 8} {0, 6, 9} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c16887 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a228 a29 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {5, 8} {0, 6, 9} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c16889 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {2, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a228 a78 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {5, 8} {2, 6, 9} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c16901 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {0, 6, 8} → T {2, 6, 8} → T {6, 8, 9} → False := by
  intro a228 a32 a81 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {6, 8} {0, 2, 9} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) a32)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 8} = {2, 6, 8} by decide)) a81)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) a119)

theorem c16921 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → T {2, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a228 a85 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 7} {8, 9} {2, 5, 6} a228 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) a85)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c16923 (h : TenSystem T Q) :
    Q {1, 3, 4, 8} → T {0, 2, 5} → T {6, 7, 9} → False := by
  intro a229 a11 a118
  have hc := h.complementary {1, 3, 4, 8} {0, 2, 5} a229 (by decide) (by decide)
  have he : ( {1, 3, 4, 8} : Finset Labels)ᶜ \ {0, 2, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a11 a118

theorem c16924 (h : TenSystem T Q) :
    Q {1, 3, 4, 8} → ¬ T {0, 2, 6} → ¬ T {5, 7, 9} → False := by
  intro a229 n12 n115
  have hc := h.complementary {1, 3, 4, 8} {0, 2, 6} a229 (by decide) (by decide)
  have he : ( {1, 3, 4, 8} : Finset Labels)ᶜ \ {0, 2, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n115)

theorem c16926 (h : TenSystem T Q) :
    Q {1, 3, 4, 8} → ¬ T {0, 2, 7} → ¬ T {5, 6, 9} → False := by
  intro a229 n13 n113
  have hc := h.complementary {1, 3, 4, 8} {0, 2, 7} a229 (by decide) (by decide)
  have he : ( {1, 3, 4, 8} : Finset Labels)ᶜ \ {0, 2, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n113)

theorem c17049 (h : TenSystem T Q) :
    Q {1, 3, 4, 8} → T {0, 6, 9} → T {2, 6, 9} → T {6, 7, 9} → False := by
  intro a229 a33 a82 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 8} {6, 9} {0, 2, 7} a229 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c17062 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 5} → ¬ T {6, 7, 8} → False := by
  intro a230 n11 n117
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 5} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n117)

theorem c17063 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 2, 5} → T {6, 7, 8} → False := by
  intro a230 a11 a117
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 5} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a11 a117

theorem c17064 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 6} → ¬ T {5, 7, 8} → False := by
  intro a230 n12 n114
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 6} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n114)

theorem c17065 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 2, 6} → T {5, 7, 8} → False := by
  intro a230 a12 a114
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 6} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a114

theorem c17066 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 7} → ¬ T {5, 6, 8} → False := by
  intro a230 n13 n112
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 7} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n112)

theorem c17067 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 2, 7} → T {5, 6, 8} → False := by
  intro a230 a13 a112
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 7} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a13 a112

theorem c17068 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 8} → ¬ T {5, 6, 7} → False := by
  intro a230 n14 n111
  have hc := h.complementary {1, 3, 4, 9} {0, 2, 8} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n111)

theorem c17074 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 5, 8} → ¬ T {2, 6, 7} → False := by
  intro a230 n29 n80
  have hc := h.complementary {1, 3, 4, 9} {0, 5, 8} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 6, 7} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n80)

theorem c17075 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 5, 8} → T {2, 6, 7} → False := by
  intro a230 a29 a80
  have hc := h.complementary {1, 3, 4, 9} {0, 5, 8} a230 (by decide) (by decide)
  have he : ( {1, 3, 4, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a80

theorem c17082 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 5} → ¬ T {0, 2, 6} → ¬ T {0, 2, 7} → False := by
  intro a230 n11 n12 n13
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {0, 2} {5, 6, 7} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) ht)

theorem c17083 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 2, 5} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a230 a11 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 9} {0, 2} {5, 6, 7} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c17084 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 5} → ¬ T {0, 2, 6} → ¬ T {0, 2, 8} → False := by
  intro a230 n11 n12 n14
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {0, 2} {5, 6, 8} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n14 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) ht)

theorem c17085 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 2, 5} → T {0, 2, 6} → T {0, 2, 8} → False := by
  intro a230 a11 a12 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 9} {0, 2} {5, 6, 8} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c17088 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 6} → ¬ T {0, 2, 7} → ¬ T {0, 2, 8} → False := by
  intro a230 n12 n13 n14
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {0, 2} {6, 7, 8} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) ht)
  · exact n14 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) ht)

theorem c17089 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → T {0, 2, 6} → T {0, 2, 7} → T {0, 2, 8} → False := by
  intro a230 a12 a13 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 4, 9} {0, 2} {6, 7, 8} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c17130 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 6} → ¬ T {2, 5, 6} → ¬ T {2, 6, 7} → False := by
  intro a230 n12 n76 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {2, 6} {0, 5, 7} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)

theorem c17134 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 2, 6} → ¬ T {2, 6, 7} → ¬ T {2, 6, 8} → False := by
  intro a230 n12 n80 n81
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {2, 6} {0, 7, 8} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)
  · exact n81 (Eq.mp (congrArg T (show insert (8 : Labels) {2, 6} = {2, 6, 8} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases051
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases051.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c17587 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a233 a24 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 7} {0, 6, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c17594 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 4, 9} → ¬ T {4, 6, 9} → ¬ T {4, 7, 9} → False := by
  intro a233 n26 n107 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {4, 9} {0, 6, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n26 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)

theorem c17596 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {2, 4, 9} → ¬ T {4, 6, 9} → ¬ T {4, 7, 9} → False := by
  intro a233 n75 n107 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {4, 9} {2, 6, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n75 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)

theorem c17602 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 6, 7} → ¬ T {4, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a233 n31 n105 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {6, 7} {0, 4, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c17603 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  intro a233 a31 a105 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {6, 7} {0, 4, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c17611 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 6, 9} → T {4, 6, 9} → T {6, 7, 9} → False := by
  intro a233 a33 a107 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {6, 9} {0, 4, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c17612 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {2, 6, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a233 n82 n107 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {6, 9} {2, 4, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n82 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c17619 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a233 a35 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {7, 9} {0, 4, 6} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c17621 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {2, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a233 a84 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {7, 9} {2, 4, 6} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c17622 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 2, 4} → ¬ T {6, 7, 8} → False := by
  intro a234 n10 n117
  have hc := h.complementary {1, 3, 5, 9} {0, 2, 4} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n117)

theorem c17624 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 2, 6} → ¬ T {4, 7, 8} → False := by
  intro a234 n12 n108
  have hc := h.complementary {1, 3, 5, 9} {0, 2, 6} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n108)

theorem c17625 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → T {0, 2, 6} → T {4, 7, 8} → False := by
  intro a234 a12 a108
  have hc := h.complementary {1, 3, 5, 9} {0, 2, 6} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a108

theorem c17626 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 2, 7} → ¬ T {4, 6, 8} → False := by
  intro a234 n13 n106
  have hc := h.complementary {1, 3, 5, 9} {0, 2, 7} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n106)

theorem c17627 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → T {0, 2, 7} → T {4, 6, 8} → False := by
  intro a234 a13 a106
  have hc := h.complementary {1, 3, 5, 9} {0, 2, 7} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a13 a106

theorem c17628 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 2, 8} → ¬ T {4, 6, 7} → False := by
  intro a234 n14 n105
  have hc := h.complementary {1, 3, 5, 9} {0, 2, 8} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n105)

theorem c17634 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 4, 8} → ¬ T {2, 6, 7} → False := by
  intro a234 n25 n80
  have hc := h.complementary {1, 3, 5, 9} {0, 4, 8} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 4, 8} = {2, 6, 7} := by decide
  rw [he] at hc
  exact n25 (hc.mpr n80)

theorem c17636 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 6, 7} → ¬ T {2, 4, 8} → False := by
  intro a234 n31 n74
  have hc := h.complementary {1, 3, 5, 9} {0, 6, 7} a234 (by decide) (by decide)
  have he : ( {1, 3, 5, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {2, 4, 8} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n74)

theorem c17645 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → T {0, 2, 4} → T {0, 2, 6} → T {0, 2, 8} → False := by
  intro a234 a10 a12 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 9} {0, 2} {4, 6, 8} a234 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c17651 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → T {0, 2, 4} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a234 a10 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 9} {0, 4} {2, 6, 7} a234 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c17675 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → T {0, 2, 8} → T {0, 4, 8} → T {0, 6, 8} → False := by
  intro a234 a14 a25 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 9} {0, 8} {2, 4, 6} a234 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 8} = {0, 2, 8} by decide)) a14)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c17730 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 4, 8} → ¬ T {2, 4, 8} → ¬ T {4, 6, 8} → False := by
  intro a234 n25 n74 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 9} {4, 8} {0, 2, 6} a234 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n74 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 8} = {2, 4, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) ht)

theorem c17732 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {0, 4, 8} → ¬ T {2, 4, 8} → ¬ T {4, 7, 8} → False := by
  intro a234 n25 n74 n108
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 9} {4, 8} {0, 2, 7} a234 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n74 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 8} = {2, 4, 8} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) ht)

theorem c17735 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → T {0, 4, 8} → T {4, 6, 8} → T {4, 7, 8} → False := by
  intro a234 a25 a106 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 9} {4, 8} {0, 6, 7} a234 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)

theorem c17762 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {0, 2, 4} → ¬ T {5, 8, 9} → False := by
  intro a235 n10 n116
  have hc := h.complementary {1, 3, 6, 7} {0, 2, 4} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n116)

theorem c17763 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 2, 4} → T {5, 8, 9} → False := by
  intro a235 a10 a116
  have hc := h.complementary {1, 3, 6, 7} {0, 2, 4} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a10 a116

theorem c17768 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {0, 2, 9} → ¬ T {4, 5, 8} → False := by
  intro a235 n15 n103
  have hc := h.complementary {1, 3, 6, 7} {0, 2, 9} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n15 (hc.mpr n103)

theorem c17769 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 2, 9} → T {4, 5, 8} → False := by
  intro a235 a15 a103
  have hc := h.complementary {1, 3, 6, 7} {0, 2, 9} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a15 a103

theorem c17774 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {0, 4, 9} → ¬ T {2, 5, 8} → False := by
  intro a235 n26 n78
  have hc := h.complementary {1, 3, 6, 7} {0, 4, 9} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 4, 9} = {2, 5, 8} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n78)

theorem c17777 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 5, 8} → T {2, 4, 9} → False := by
  intro a235 a29 a75
  have hc := h.complementary {1, 3, 6, 7} {0, 5, 8} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a75

theorem c17779 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 5, 9} → T {2, 4, 8} → False := by
  intro a235 a30 a74
  have hc := h.complementary {1, 3, 6, 7} {0, 5, 9} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 5, 9} = {2, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a30 a74

theorem c17781 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 8, 9} → T {2, 4, 5} → False := by
  intro a235 a36 a71
  have hc := h.complementary {1, 3, 6, 7} {0, 8, 9} a235 (by decide) (by decide)
  have he : ( {1, 3, 6, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a36 a71

theorem c17790 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {0, 2, 4} → ¬ T {0, 4, 5} → ¬ T {0, 4, 8} → False := by
  intro a235 n10 n22 n25
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 6, 7} {0, 4} {2, 5, 8} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)
  · exact n25 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 4} = {0, 4, 8} by decide)) ht)

theorem c17817 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 2, 9} → T {0, 4, 9} → T {0, 8, 9} → False := by
  intro a235 a15 a26 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 7} {0, 9} {2, 4, 8} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c17824 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {0, 2, 4} → ¬ T {2, 4, 5} → ¬ T {2, 4, 9} → False := by
  intro a235 n10 n71 n75
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 6, 7} {2, 4} {0, 5, 9} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 4} = {2, 4, 9} by decide)) ht)

theorem c17826 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {0, 2, 4} → ¬ T {2, 4, 8} → ¬ T {2, 4, 9} → False := by
  intro a235 n10 n74 n75
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 6, 7} {2, 4} {0, 8, 9} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n74 (Eq.mp (congrArg T (show insert (8 : Labels) {2, 4} = {2, 4, 8} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 4} = {2, 4, 9} by decide)) ht)

theorem c17860 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {2, 4, 5} → ¬ T {4, 5, 8} → ¬ T {4, 5, 9} → False := by
  intro a235 n71 n103 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 6, 7} {4, 5} {2, 8, 9} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c17879 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 5, 8} → T {2, 5, 8} → T {4, 5, 8} → False := by
  intro a235 a29 a78 a103
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 7} {5, 8} {0, 2, 4} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)

theorem c17881 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 5, 8} → T {2, 5, 8} → T {5, 8, 9} → False := by
  intro a235 a29 a78 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 7} {5, 8} {0, 2, 9} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c17883 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a235 a29 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 7} {5, 8} {0, 4, 9} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c17885 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {2, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a235 a78 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 7} {5, 8} {2, 4, 9} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c17899 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → T {0, 8, 9} → T {4, 8, 9} → T {5, 8, 9} → False := by
  intro a235 a36 a110 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 7} {8, 9} {0, 4, 5} a235 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)

theorem c17902 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → ¬ T {0, 2, 4} → ¬ T {5, 7, 9} → False := by
  intro a236 n10 n115
  have hc := h.complementary {1, 3, 6, 8} {0, 2, 4} a236 (by decide) (by decide)
  have he : ( {1, 3, 6, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n115)

theorem c17908 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → ¬ T {0, 2, 9} → ¬ T {4, 5, 7} → False := by
  intro a236 n15 n102
  have hc := h.complementary {1, 3, 6, 8} {0, 2, 9} a236 (by decide) (by decide)
  have he : ( {1, 3, 6, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n15 (hc.mpr n102)

theorem c17957 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a236 a15 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 8} {0, 9} {2, 4, 7} a236 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c18005 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → T {0, 4, 7} → T {2, 4, 7} → T {4, 7, 9} → False := by
  intro a236 a24 a73 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 8} {4, 7} {0, 2, 9} a236 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c18007 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → T {0, 4, 7} → T {4, 5, 7} → T {4, 7, 9} → False := by
  intro a236 a24 a102 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 8} {4, 7} {0, 5, 9} a236 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases052
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases052.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c18039 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → T {0, 7, 9} → T {4, 7, 9} → T {5, 7, 9} → False := by
  intro a236 a35 a109 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 8} {7, 9} {0, 4, 5} a236 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) a115)

theorem c18042 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {0, 2, 4} → ¬ T {5, 7, 8} → False := by
  intro a237 n10 n114
  have hc := h.complementary {1, 3, 6, 9} {0, 2, 4} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n114)

theorem c18043 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → T {0, 2, 4} → T {5, 7, 8} → False := by
  intro a237 a10 a114
  have hc := h.complementary {1, 3, 6, 9} {0, 2, 4} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a10 a114

theorem c18044 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {0, 2, 5} → ¬ T {4, 7, 8} → False := by
  intro a237 n11 n108
  have hc := h.complementary {1, 3, 6, 9} {0, 2, 5} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n108)

theorem c18045 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → T {0, 2, 5} → T {4, 7, 8} → False := by
  intro a237 a11 a108
  have hc := h.complementary {1, 3, 6, 9} {0, 2, 5} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a11 a108

theorem c18046 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {0, 2, 7} → ¬ T {4, 5, 8} → False := by
  intro a237 n13 n103
  have hc := h.complementary {1, 3, 6, 9} {0, 2, 7} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n103)

theorem c18047 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → T {0, 2, 7} → T {4, 5, 8} → False := by
  intro a237 a13 a103
  have hc := h.complementary {1, 3, 6, 9} {0, 2, 7} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a13 a103

theorem c18054 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {0, 4, 8} → ¬ T {2, 5, 7} → False := by
  intro a237 n25 n77
  have hc := h.complementary {1, 3, 6, 9} {0, 4, 8} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 4, 8} = {2, 5, 7} := by decide
  rw [he] at hc
  exact n25 (hc.mpr n77)

theorem c18055 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → T {0, 4, 8} → T {2, 5, 7} → False := by
  intro a237 a25 a77
  have hc := h.complementary {1, 3, 6, 9} {0, 4, 8} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 4, 8} = {2, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a25 a77

theorem c18056 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {0, 5, 7} → ¬ T {2, 4, 8} → False := by
  intro a237 n28 n74
  have hc := h.complementary {1, 3, 6, 9} {0, 5, 7} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 4, 8} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n74)

theorem c18057 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → T {0, 5, 7} → T {2, 4, 8} → False := by
  intro a237 a28 a74
  have hc := h.complementary {1, 3, 6, 9} {0, 5, 7} a237 (by decide) (by decide)
  have he : ( {1, 3, 6, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a28 a74

theorem c18153 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → T {0, 4, 8} → T {2, 4, 8} → T {4, 7, 8} → False := by
  intro a237 a25 a74 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 6, 9} {4, 8} {0, 2, 7} a237 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 8} = {2, 4, 8} by decide)) a74)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)

theorem c18158 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {0, 5, 7} → ¬ T {2, 5, 7} → ¬ T {4, 5, 7} → False := by
  intro a237 n28 n77 n102
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 6, 9} {5, 7} {0, 2, 4} a237 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n28 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 7} = {0, 5, 7} by decide)) ht)
  · exact n77 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 7} = {2, 5, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)

theorem c18182 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → ¬ T {0, 2, 4} → ¬ T {5, 6, 9} → False := by
  intro a238 n10 n113
  have hc := h.complementary {1, 3, 7, 8} {0, 2, 4} a238 (by decide) (by decide)
  have he : ( {1, 3, 7, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 6, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n113)

theorem c18184 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → ¬ T {0, 2, 5} → ¬ T {4, 6, 9} → False := by
  intro a238 n11 n107
  have hc := h.complementary {1, 3, 7, 8} {0, 2, 5} a238 (by decide) (by decide)
  have he : ( {1, 3, 7, 8} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n107)

theorem c18186 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → ¬ T {0, 2, 6} → ¬ T {4, 5, 9} → False := by
  intro a238 n12 n104
  have hc := h.complementary {1, 3, 7, 8} {0, 2, 6} a238 (by decide) (by decide)
  have he : ( {1, 3, 7, 8} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 5, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n104)

theorem c18237 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 6, 9} → False := by
  intro a238 a15 a26 a33
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 7, 8} {0, 9} {2, 4, 6} a238 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)

theorem c18268 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → ¬ T {0, 2, 9} → ¬ T {2, 4, 9} → ¬ T {2, 6, 9} → False := by
  intro a238 n15 n75 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 7, 8} {2, 9} {0, 4, 6} a238 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) ht)

theorem c18275 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → T {0, 4, 5} → T {2, 4, 5} → T {4, 5, 6} → False := by
  intro a238 a22 a71 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 7, 8} {4, 5} {0, 2, 6} a238 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c18285 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → T {0, 4, 6} → T {2, 4, 6} → T {4, 6, 9} → False := by
  intro a238 a23 a72 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 7, 8} {4, 6} {0, 2, 9} a238 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c18322 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 2, 4} → ¬ T {5, 6, 8} → False := by
  intro a239 n10 n112
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 4} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n112)

theorem c18323 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 2, 4} → T {5, 6, 8} → False := by
  intro a239 a10 a112
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 4} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a10 a112

theorem c18324 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 2, 5} → ¬ T {4, 6, 8} → False := by
  intro a239 n11 n106
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 5} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n106)

theorem c18325 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 2, 5} → T {4, 6, 8} → False := by
  intro a239 a11 a106
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 5} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a11 a106

theorem c18326 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 2, 6} → ¬ T {4, 5, 8} → False := by
  intro a239 n12 n103
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 6} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n103)

theorem c18327 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 2, 6} → T {4, 5, 8} → False := by
  intro a239 a12 a103
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 6} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a103

theorem c18328 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 2, 8} → ¬ T {4, 5, 6} → False := by
  intro a239 n14 n101
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 8} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n101)

theorem c18329 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 2, 8} → T {4, 5, 6} → False := by
  intro a239 a14 a101
  have hc := h.complementary {1, 3, 7, 9} {0, 2, 8} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a14 a101

theorem c18336 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 5, 6} → ¬ T {2, 4, 8} → False := by
  intro a239 n27 n74
  have hc := h.complementary {1, 3, 7, 9} {0, 5, 6} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {2, 4, 8} := by decide
  rw [he] at hc
  exact n27 (hc.mpr n74)

theorem c18337 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 5, 6} → T {2, 4, 8} → False := by
  intro a239 a27 a74
  have hc := h.complementary {1, 3, 7, 9} {0, 5, 6} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {2, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a27 a74

theorem c18339 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 5, 8} → T {2, 4, 6} → False := by
  intro a239 a29 a72
  have hc := h.complementary {1, 3, 7, 9} {0, 5, 8} a239 (by decide) (by decide)
  have he : ( {1, 3, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a29 a72

theorem c18397 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {2, 4, 5} → T {2, 5, 6} → T {2, 5, 8} → False := by
  intro a239 a71 a76 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 7, 9} {2, 5} {4, 6, 8} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 5} = {2, 5, 8} by decide)) a78)

theorem c18405 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {2, 4, 6} → T {2, 5, 6} → T {2, 6, 8} → False := by
  intro a239 a72 a76 a81
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 7, 9} {2, 6} {4, 5, 8} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 6} = {2, 6, 8} by decide)) a81)

theorem c18427 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → T {0, 4, 6} → T {4, 5, 6} → T {4, 6, 8} → False := by
  intro a239 a23 a101 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 7, 9} {4, 6} {0, 5, 8} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c18430 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 4, 8} → ¬ T {2, 4, 8} → ¬ T {4, 5, 8} → False := by
  intro a239 n25 n74 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 7, 9} {4, 8} {0, 2, 5} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n74 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 8} = {2, 4, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) ht)

theorem c18438 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 5, 6} → ¬ T {2, 5, 6} → ¬ T {4, 5, 6} → False := by
  intro a239 n27 n76 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 7, 9} {5, 6} {0, 2, 4} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) ht)

theorem c18440 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 5, 6} → ¬ T {2, 5, 6} → ¬ T {5, 6, 8} → False := by
  intro a239 n27 n76 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 7, 9} {5, 6} {0, 2, 8} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c18450 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {0, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a239 n29 n103 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 7, 9} {5, 8} {0, 4, 6} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c18452 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {2, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a239 n78 n103 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 7, 9} {5, 8} {2, 4, 6} a239 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c18462 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 4} → ¬ T {5, 6, 7} → False := by
  intro a240 n10 n111
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 4} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n111)

theorem c18463 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 4} → T {5, 6, 7} → False := by
  intro a240 a10 a111
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 4} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a10 a111

theorem c18464 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 5} → ¬ T {4, 6, 7} → False := by
  intro a240 n11 n105
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 5} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n105)

theorem c18465 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 5} → T {4, 6, 7} → False := by
  intro a240 a11 a105
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 5} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a11 a105

theorem c18466 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 6} → ¬ T {4, 5, 7} → False := by
  intro a240 n12 n102
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 6} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n102)

theorem c18467 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 6} → T {4, 5, 7} → False := by
  intro a240 a12 a102
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 6} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a12 a102

theorem c18468 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 7} → ¬ T {4, 5, 6} → False := by
  intro a240 n13 n101
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 7} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n101)

theorem c18469 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 7} → T {4, 5, 6} → False := by
  intro a240 a13 a101
  have hc := h.complementary {1, 3, 8, 9} {0, 2, 7} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a13 a101

theorem c18470 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 4, 5} → ¬ T {2, 6, 7} → False := by
  intro a240 n22 n80
  have hc := h.complementary {1, 3, 8, 9} {0, 4, 5} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {2, 6, 7} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n80)

theorem c18471 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 4, 5} → T {2, 6, 7} → False := by
  intro a240 a22 a80
  have hc := h.complementary {1, 3, 8, 9} {0, 4, 5} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a22 a80

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases053
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases053.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c18472 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 4, 6} → ¬ T {2, 5, 7} → False := by
  intro a240 n23 n77
  have hc := h.complementary {1, 3, 8, 9} {0, 4, 6} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {2, 5, 7} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n77)

theorem c18474 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 4, 7} → ¬ T {2, 5, 6} → False := by
  intro a240 n24 n76
  have hc := h.complementary {1, 3, 8, 9} {0, 4, 7} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 5, 6} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n76)

theorem c18476 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 5, 6} → ¬ T {2, 4, 7} → False := by
  intro a240 n27 n73
  have hc := h.complementary {1, 3, 8, 9} {0, 5, 6} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n27 (hc.mpr n73)

theorem c18477 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 5, 6} → T {2, 4, 7} → False := by
  intro a240 a27 a73
  have hc := h.complementary {1, 3, 8, 9} {0, 5, 6} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a27 a73

theorem c18478 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 5, 7} → ¬ T {2, 4, 6} → False := by
  intro a240 n28 n72
  have hc := h.complementary {1, 3, 8, 9} {0, 5, 7} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n72)

theorem c18479 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 5, 7} → T {2, 4, 6} → False := by
  intro a240 a28 a72
  have hc := h.complementary {1, 3, 8, 9} {0, 5, 7} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a28 a72

theorem c18481 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 6, 7} → T {2, 4, 5} → False := by
  intro a240 a31 a71
  have hc := h.complementary {1, 3, 8, 9} {0, 6, 7} a240 (by decide) (by decide)
  have he : ( {1, 3, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a31 a71

theorem c18485 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 4} → T {0, 2, 5} → T {0, 2, 7} → False := by
  intro a240 a10 a11 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {0, 2} {4, 5, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c18487 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 4} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a240 a10 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {0, 2} {4, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c18488 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 5} → ¬ T {0, 2, 6} → ¬ T {0, 2, 7} → False := by
  intro a240 n11 n12 n13
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {0, 2} {5, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) ht)

theorem c18489 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 5} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a240 a11 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {0, 2} {5, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c18500 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 5} → ¬ T {0, 4, 5} → ¬ T {0, 5, 7} → False := by
  intro a240 n11 n22 n28
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {0, 5} {2, 4, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 5} = {0, 4, 5} by decide)) ht)
  · exact n28 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 5} = {0, 5, 7} by decide)) ht)

theorem c18530 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 5} → ¬ T {2, 4, 5} → ¬ T {2, 5, 6} → False := by
  intro a240 n11 n71 n76
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {2, 5} {0, 4, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 5} = {0, 2, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) ht)

theorem c18531 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 5} → T {2, 4, 5} → T {2, 5, 6} → False := by
  intro a240 a11 a71 a76
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {2, 5} {0, 4, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 5} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)

theorem c18533 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 5} → T {2, 4, 5} → T {2, 5, 7} → False := by
  intro a240 a11 a71 a77
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {2, 5} {0, 4, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 5} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) a77)

theorem c18537 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {2, 4, 5} → T {2, 5, 6} → T {2, 5, 7} → False := by
  intro a240 a71 a76 a77
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {2, 5} {4, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) a77)

theorem c18540 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 6} → ¬ T {2, 4, 6} → ¬ T {2, 6, 7} → False := by
  intro a240 n12 n72 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {2, 6} {0, 4, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)

theorem c18548 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 2, 7} → ¬ T {2, 4, 7} → ¬ T {2, 6, 7} → False := by
  intro a240 n13 n73 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {2, 7} {0, 4, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 7} = {2, 4, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) ht)

theorem c18549 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 7} → T {2, 4, 7} → T {2, 6, 7} → False := by
  intro a240 a13 a73 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {2, 7} {0, 4, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c18551 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 2, 7} → T {2, 5, 7} → T {2, 6, 7} → False := by
  intro a240 a13 a77 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {2, 7} {0, 5, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 7} = {2, 5, 7} by decide)) a77)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c18554 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 6} → False := by
  intro a240 n22 n71 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {4, 5} {0, 2, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)

theorem c18555 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 4, 5} → T {2, 4, 5} → T {4, 5, 6} → False := by
  intro a240 a22 a71 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {4, 5} {0, 2, 6} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c18556 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 7} → False := by
  intro a240 n22 n71 n102
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {4, 5} {0, 2, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) ht)

theorem c18558 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {0, 4, 5} → ¬ T {4, 5, 6} → ¬ T {4, 5, 7} → False := by
  intro a240 n22 n101 n102
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {4, 5} {0, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) ht)

theorem c18559 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 4, 5} → T {4, 5, 6} → T {4, 5, 7} → False := by
  intro a240 a22 a101 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {4, 5} {0, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c18561 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {2, 4, 5} → T {4, 5, 6} → T {4, 5, 7} → False := by
  intro a240 a71 a101 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {4, 5} {2, 6, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c18565 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 4, 6} → T {2, 4, 6} → T {4, 6, 7} → False := by
  intro a240 a23 a72 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {4, 6} {0, 2, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c18567 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → T {0, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a240 a23 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 8, 9} {4, 6} {0, 5, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c18568 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {2, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → False := by
  intro a240 n72 n101 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {4, 6} {2, 5, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n72 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c18584 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {2, 5, 6} → ¬ T {4, 5, 6} → ¬ T {5, 6, 7} → False := by
  intro a240 n76 n101 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 8, 9} {5, 6} {2, 4, 7} a240 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)

theorem c18603 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 2, 3} → T {7, 8, 9} → False := by
  intro a241 a9 a120
  have hc := h.complementary {1, 4, 5, 6} {0, 2, 3} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 2, 3} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a120

theorem c18604 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {0, 2, 7} → ¬ T {3, 8, 9} → False := by
  intro a241 n13 n100
  have hc := h.complementary {1, 4, 5, 6} {0, 2, 7} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 2, 7} = {3, 8, 9} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n100)

theorem c18605 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 2, 7} → T {3, 8, 9} → False := by
  intro a241 a13 a100
  have hc := h.complementary {1, 4, 5, 6} {0, 2, 7} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 2, 7} = {3, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a13 a100

theorem c18612 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {0, 3, 8} → ¬ T {2, 7, 9} → False := by
  intro a241 n20 n84
  have hc := h.complementary {1, 4, 5, 6} {0, 3, 8} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 3, 8} = {2, 7, 9} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n84)

theorem c18614 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {0, 3, 9} → ¬ T {2, 7, 8} → False := by
  intro a241 n21 n83
  have hc := h.complementary {1, 4, 5, 6} {0, 3, 9} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 3, 9} = {2, 7, 8} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n83)

theorem c18618 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {0, 7, 9} → ¬ T {2, 3, 8} → False := by
  intro a241 n35 n69
  have hc := h.complementary {1, 4, 5, 6} {0, 7, 9} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 7, 9} = {2, 3, 8} := by decide
  rw [he] at hc
  exact n35 (hc.mpr n69)

theorem c18621 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 8, 9} → T {2, 3, 7} → False := by
  intro a241 a36 a68
  have hc := h.complementary {1, 4, 5, 6} {0, 8, 9} a241 (by decide) (by decide)
  have he : ( {1, 4, 5, 6} : Finset Labels)ᶜ \ {0, 8, 9} = {2, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a36 a68

theorem c18631 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 2, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a241 a9 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 6} {0, 3} {2, 7, 8} a241 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c18655 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 2, 9} → T {0, 3, 9} → T {0, 7, 9} → False := by
  intro a241 a15 a21 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 6} {0, 9} {2, 3, 7} a241 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c18667 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 2, 3} → T {2, 3, 8} → T {2, 3, 9} → False := by
  intro a241 a9 a69 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 6} {2, 3} {0, 8, 9} a241 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 3} = {2, 3, 8} by decide)) a69)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c18715 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 3, 9} → T {3, 7, 9} → T {3, 8, 9} → False := by
  intro a241 a21 a99 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 6} {3, 9} {0, 7, 8} a241 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

theorem c18727 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → T {0, 7, 9} → T {2, 7, 9} → T {3, 7, 9} → False := by
  intro a241 a35 a84 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 6} {7, 9} {0, 2, 3} a241 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) a99)

theorem c18743 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → T {0, 2, 3} → T {6, 8, 9} → False := by
  intro a242 a9 a119
  have hc := h.complementary {1, 4, 5, 7} {0, 2, 3} a242 (by decide) (by decide)
  have he : ( {1, 4, 5, 7} : Finset Labels)ᶜ \ {0, 2, 3} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a119

theorem c18757 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → T {0, 6, 8} → T {2, 3, 9} → False := by
  intro a242 a32 a70
  have hc := h.complementary {1, 4, 5, 7} {0, 6, 8} a242 (by decide) (by decide)
  have he : ( {1, 4, 5, 7} : Finset Labels)ᶜ \ {0, 6, 8} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a32 a70

theorem c18765 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → T {0, 2, 3} → T {0, 2, 6} → T {0, 2, 9} → False := by
  intro a242 a9 a12 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 7} {0, 2} {3, 6, 9} a242 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c18767 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → T {0, 2, 3} → T {0, 2, 8} → T {0, 2, 9} → False := by
  intro a242 a9 a14 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 7} {0, 2} {3, 8, 9} a242 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases056
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases056.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c19943 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 6} → T {2, 5, 6} → T {2, 6, 7} → False := by
  intro a250 a12 a76 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {2, 6} {0, 5, 7} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

theorem c19949 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 7} → T {2, 3, 7} → T {2, 6, 7} → False := by
  intro a250 a13 a68 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {2, 7} {0, 3, 6} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c19951 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 7} → T {2, 5, 7} → T {2, 6, 7} → False := by
  intro a250 a13 a77 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {2, 7} {0, 5, 6} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 7} = {2, 5, 7} by decide)) a77)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c19980 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → ¬ T {0, 5, 6} → ¬ T {2, 5, 6} → ¬ T {5, 6, 7} → False := by
  intro a250 n27 n76 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 8, 9} {5, 6} {0, 2, 7} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)

theorem c19982 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → ¬ T {0, 5, 6} → ¬ T {3, 5, 6} → ¬ T {5, 6, 7} → False := by
  intro a250 n27 n91 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 8, 9} {5, 6} {0, 3, 7} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n91 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)

theorem c19995 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 6, 7} → T {2, 6, 7} → T {3, 6, 7} → False := by
  intro a250 a31 a80 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {6, 7} {0, 2, 3} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)

theorem c20003 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → T {0, 2, 3} → T {4, 8, 9} → False := by
  intro a251 a9 a110
  have hc := h.complementary {1, 5, 6, 7} {0, 2, 3} a251 (by decide) (by decide)
  have he : ( {1, 5, 6, 7} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a110

theorem c20004 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {0, 2, 4} → ¬ T {3, 8, 9} → False := by
  intro a251 n10 n100
  have hc := h.complementary {1, 5, 6, 7} {0, 2, 4} a251 (by decide) (by decide)
  have he : ( {1, 5, 6, 7} : Finset Labels)ᶜ \ {0, 2, 4} = {3, 8, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n100)

theorem c20008 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {0, 2, 9} → ¬ T {3, 4, 8} → False := by
  intro a251 n15 n89
  have hc := h.complementary {1, 5, 6, 7} {0, 2, 9} a251 (by decide) (by decide)
  have he : ( {1, 5, 6, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {3, 4, 8} := by decide
  rw [he] at hc
  exact n15 (hc.mpr n89)

theorem c20010 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {0, 3, 4} → ¬ T {2, 8, 9} → False := by
  intro a251 n16 n85
  have hc := h.complementary {1, 5, 6, 7} {0, 3, 4} a251 (by decide) (by decide)
  have he : ( {1, 5, 6, 7} : Finset Labels)ᶜ \ {0, 3, 4} = {2, 8, 9} := by decide
  rw [he] at hc
  exact n16 (hc.mpr n85)

theorem c20016 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {0, 4, 8} → ¬ T {2, 3, 9} → False := by
  intro a251 n25 n70
  have hc := h.complementary {1, 5, 6, 7} {0, 4, 8} a251 (by decide) (by decide)
  have he : ( {1, 5, 6, 7} : Finset Labels)ᶜ \ {0, 4, 8} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n25 (hc.mpr n70)

theorem c20025 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → T {0, 2, 3} → T {0, 2, 4} → T {0, 2, 9} → False := by
  intro a251 a9 a10 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 7} {0, 2} {3, 4, 9} a251 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c20028 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {0, 2, 4} → ¬ T {0, 2, 8} → ¬ T {0, 2, 9} → False := by
  intro a251 n10 n14 n15
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 7} {0, 2} {4, 8, 9} a251 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) ht)
  · exact n14 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) ht)

theorem c20055 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → T {0, 2, 9} → T {0, 3, 9} → T {0, 4, 9} → False := by
  intro a251 a15 a21 a26
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 7} {0, 9} {2, 3, 4} a251 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)

theorem c20117 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → T {2, 3, 9} → T {3, 4, 9} → T {3, 8, 9} → False := by
  intro a251 a70 a90 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 7} {3, 9} {2, 4, 8} a251 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

theorem c20127 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → T {0, 4, 9} → T {2, 4, 9} → T {3, 4, 9} → False := by
  intro a251 a26 a75 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 7} {4, 9} {0, 2, 3} a251 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)

theorem c20135 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → T {0, 8, 9} → T {2, 8, 9} → T {3, 8, 9} → False := by
  intro a251 a36 a85 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 7} {8, 9} {0, 2, 3} a251 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) a85)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)

theorem c20143 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 2, 3} → T {4, 7, 9} → False := by
  intro a252 a9 a109
  have hc := h.complementary {1, 5, 6, 8} {0, 2, 3} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a109

theorem c20149 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 2, 9} → T {3, 4, 7} → False := by
  intro a252 a15 a88
  have hc := h.complementary {1, 5, 6, 8} {0, 2, 9} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a15 a88

theorem c20151 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 3, 4} → T {2, 7, 9} → False := by
  intro a252 a16 a84
  have hc := h.complementary {1, 5, 6, 8} {0, 3, 4} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 3, 4} = {2, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a16 a84

theorem c20154 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 3, 9} → ¬ T {2, 4, 7} → False := by
  intro a252 n21 n73
  have hc := h.complementary {1, 5, 6, 8} {0, 3, 9} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n73)

theorem c20155 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 3, 9} → T {2, 4, 7} → False := by
  intro a252 a21 a73
  have hc := h.complementary {1, 5, 6, 8} {0, 3, 9} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a21 a73

theorem c20156 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {2, 3, 9} → False := by
  intro a252 n24 n70
  have hc := h.complementary {1, 5, 6, 8} {0, 4, 7} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n70)

theorem c20157 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 4, 7} → T {2, 3, 9} → False := by
  intro a252 a24 a70
  have hc := h.complementary {1, 5, 6, 8} {0, 4, 7} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a70

theorem c20158 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 4, 9} → ¬ T {2, 3, 7} → False := by
  intro a252 n26 n68
  have hc := h.complementary {1, 5, 6, 8} {0, 4, 9} a252 (by decide) (by decide)
  have he : ( {1, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 9} = {2, 3, 7} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n68)

theorem c20163 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 2, 3} → T {0, 2, 4} → T {0, 2, 7} → False := by
  intro a252 a9 a10 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 8} {0, 2} {3, 4, 7} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c20205 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 2, 3} → T {2, 3, 4} → T {2, 3, 9} → False := by
  intro a252 a9 a65 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 8} {2, 3} {0, 4, 9} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c20207 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 2, 3} → T {2, 3, 7} → T {2, 3, 9} → False := by
  intro a252 a9 a68 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 8} {2, 3} {0, 7, 9} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c20220 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 2, 7} → ¬ T {2, 3, 7} → ¬ T {2, 7, 9} → False := by
  intro a252 n13 n68 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {2, 7} {0, 3, 9} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 7} = {2, 7, 9} by decide)) ht)

theorem c20226 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 2, 9} → ¬ T {2, 3, 9} → ¬ T {2, 4, 9} → False := by
  intro a252 n15 n70 n75
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {2, 9} {0, 3, 4} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) ht)

theorem c20228 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 2, 9} → ¬ T {2, 3, 9} → ¬ T {2, 7, 9} → False := by
  intro a252 n15 n70 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {2, 9} {0, 3, 7} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) ht)

theorem c20234 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 3, 4} → ¬ T {2, 3, 4} → ¬ T {3, 4, 7} → False := by
  intro a252 n16 n65 n88
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {3, 4} {0, 2, 7} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n16 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 4} = {0, 3, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) ht)

theorem c20236 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 3, 4} → ¬ T {2, 3, 4} → ¬ T {3, 4, 9} → False := by
  intro a252 n16 n65 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {3, 4} {0, 2, 9} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n16 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 4} = {0, 3, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) ht)

theorem c20251 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 3, 9} → T {2, 3, 9} → T {3, 4, 9} → False := by
  intro a252 a21 a70 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 8} {3, 9} {0, 2, 4} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)

theorem c20255 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 3, 9} → T {3, 4, 9} → T {3, 7, 9} → False := by
  intro a252 a21 a90 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 8} {3, 9} {0, 4, 7} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c20259 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → T {0, 4, 7} → T {2, 4, 7} → T {3, 4, 7} → False := by
  intro a252 a24 a73 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 8} {4, 7} {0, 2, 3} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c20260 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {2, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a252 n24 n73 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {4, 7} {0, 2, 9} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c20262 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a252 n24 n88 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 8} {4, 7} {0, 3, 9} a252 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c20283 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → T {0, 2, 3} → T {4, 7, 8} → False := by
  intro a253 a9 a108
  have hc := h.complementary {1, 5, 6, 9} {0, 2, 3} a253 (by decide) (by decide)
  have he : ( {1, 5, 6, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a9 a108

theorem c20288 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → ¬ T {0, 2, 8} → ¬ T {3, 4, 7} → False := by
  intro a253 n14 n88
  have hc := h.complementary {1, 5, 6, 9} {0, 2, 8} a253 (by decide) (by decide)
  have he : ( {1, 5, 6, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n88)

theorem c20294 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → ¬ T {0, 3, 8} → ¬ T {2, 4, 7} → False := by
  intro a253 n20 n73
  have hc := h.complementary {1, 5, 6, 9} {0, 3, 8} a253 (by decide) (by decide)
  have he : ( {1, 5, 6, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n73)

theorem c20303 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → T {0, 2, 3} → T {0, 2, 4} → T {0, 2, 7} → False := by
  intro a253 a9 a10 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 9} {0, 2} {3, 4, 7} a253 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c20315 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → T {0, 2, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a253 a9 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 9} {0, 3} {2, 7, 8} a253 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c20350 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → ¬ T {0, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 7} → False := by
  intro a253 n10 n65 n73
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 6, 9} {2, 4} {0, 3, 7} a253 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) ht)

theorem c20399 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → T {0, 4, 7} → T {2, 4, 7} → T {3, 4, 7} → False := by
  intro a253 a24 a73 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 6, 9} {4, 7} {0, 2, 3} a253 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c20425 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 4} → T {3, 6, 9} → False := by
  intro a254 a10 a97
  have hc := h.complementary {1, 5, 7, 8} {0, 2, 4} a254 (by decide) (by decide)
  have he : ( {1, 5, 7, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {3, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a10 a97

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases057
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases057.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c20427 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 6} → T {3, 4, 9} → False := by
  intro a254 a12 a90
  have hc := h.complementary {1, 5, 7, 8} {0, 2, 6} a254 (by decide) (by decide)
  have he : ( {1, 5, 7, 8} : Finset Labels)ᶜ \ {0, 2, 6} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a12 a90

theorem c20431 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 3, 4} → T {2, 6, 9} → False := by
  intro a254 a16 a82
  have hc := h.complementary {1, 5, 7, 8} {0, 3, 4} a254 (by decide) (by decide)
  have he : ( {1, 5, 7, 8} : Finset Labels)ᶜ \ {0, 3, 4} = {2, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a16 a82

theorem c20434 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {0, 3, 9} → ¬ T {2, 4, 6} → False := by
  intro a254 n21 n72
  have hc := h.complementary {1, 5, 7, 8} {0, 3, 9} a254 (by decide) (by decide)
  have he : ( {1, 5, 7, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n72)

theorem c20436 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {0, 4, 6} → ¬ T {2, 3, 9} → False := by
  intro a254 n23 n70
  have hc := h.complementary {1, 5, 7, 8} {0, 4, 6} a254 (by decide) (by decide)
  have he : ( {1, 5, 7, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n70)

theorem c20437 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 4, 6} → T {2, 3, 9} → False := by
  intro a254 a23 a70
  have hc := h.complementary {1, 5, 7, 8} {0, 4, 6} a254 (by decide) (by decide)
  have he : ( {1, 5, 7, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a70

theorem c20445 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 3} → T {0, 2, 4} → T {0, 2, 9} → False := by
  intro a254 a9 a10 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 8} {0, 2} {3, 4, 9} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c20448 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {0, 2, 4} → ¬ T {0, 2, 6} → ¬ T {0, 2, 9} → False := by
  intro a254 n10 n12 n15
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 7, 8} {0, 2} {4, 6, 9} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) ht)

theorem c20451 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 3} → T {0, 3, 4} → T {0, 3, 6} → False := by
  intro a254 a9 a16 a18
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 8} {0, 3} {2, 4, 6} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)

theorem c20475 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 9} → T {0, 3, 9} → T {0, 4, 9} → False := by
  intro a254 a15 a21 a26
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 8} {0, 9} {2, 3, 4} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)

theorem c20479 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 6, 9} → False := by
  intro a254 a15 a26 a33
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 8} {0, 9} {2, 4, 6} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)

theorem c20483 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 3} → T {2, 3, 4} → T {2, 3, 6} → False := by
  intro a254 a9 a65 a67
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 8} {2, 3} {0, 4, 6} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)

theorem c20500 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {0, 2, 6} → ¬ T {2, 3, 6} → ¬ T {2, 6, 9} → False := by
  intro a254 n12 n67 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 7, 8} {2, 6} {0, 3, 9} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) ht)

theorem c20507 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → T {0, 2, 9} → T {2, 3, 9} → T {2, 4, 9} → False := by
  intro a254 a15 a70 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 8} {2, 9} {0, 3, 4} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) a75)

theorem c20510 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {0, 2, 9} → ¬ T {2, 4, 9} → ¬ T {2, 6, 9} → False := by
  intro a254 n15 n75 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 7, 8} {2, 9} {0, 4, 6} a254 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) ht)

theorem c20563 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 2, 3} → T {4, 6, 8} → False := by
  intro a255 a9 a106
  have hc := h.complementary {1, 5, 7, 9} {0, 2, 3} a255 (by decide) (by decide)
  have he : ( {1, 5, 7, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a9 a106

theorem c20567 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 2, 6} → T {3, 4, 8} → False := by
  intro a255 a12 a89
  have hc := h.complementary {1, 5, 7, 9} {0, 2, 6} a255 (by decide) (by decide)
  have he : ( {1, 5, 7, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {3, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a89

theorem c20571 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 3, 4} → T {2, 6, 8} → False := by
  intro a255 a16 a81
  have hc := h.complementary {1, 5, 7, 9} {0, 3, 4} a255 (by decide) (by decide)
  have he : ( {1, 5, 7, 9} : Finset Labels)ᶜ \ {0, 3, 4} = {2, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a16 a81

theorem c20575 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 3, 8} → T {2, 4, 6} → False := by
  intro a255 a20 a72
  have hc := h.complementary {1, 5, 7, 9} {0, 3, 8} a255 (by decide) (by decide)
  have he : ( {1, 5, 7, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a20 a72

theorem c20581 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 6, 8} → T {2, 3, 4} → False := by
  intro a255 a32 a65
  have hc := h.complementary {1, 5, 7, 9} {0, 6, 8} a255 (by decide) (by decide)
  have he : ( {1, 5, 7, 9} : Finset Labels)ᶜ \ {0, 6, 8} = {2, 3, 4} := by decide
  rw [he] at hc
  exact hc.mp a32 a65

theorem c20623 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 2, 3} → T {2, 3, 4} → T {2, 3, 6} → False := by
  intro a255 a9 a65 a67
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 9} {2, 3} {0, 4, 6} a255 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)

theorem c20630 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ T {0, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 6} → False := by
  intro a255 n10 n65 n72
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 7, 9} {2, 4} {0, 3, 6} a255 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) ht)

theorem c20679 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → T {0, 4, 6} → T {2, 4, 6} → T {3, 4, 6} → False := by
  intro a255 a23 a72 a87
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 7, 9} {4, 6} {0, 2, 3} a255 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)

theorem c20698 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ T {0, 6, 8} → ¬ T {3, 6, 8} → ¬ T {4, 6, 8} → False := by
  intro a255 n32 n96 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 7, 9} {6, 8} {0, 3, 4} a255 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n32 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)

theorem c20700 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ T {2, 6, 8} → ¬ T {3, 6, 8} → ¬ T {4, 6, 8} → False := by
  intro a255 n81 n96 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 7, 9} {6, 8} {2, 3, 4} a255 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n81 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 8} = {2, 6, 8} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)

theorem c20703 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 3} → T {4, 6, 7} → False := by
  intro a256 a9 a105
  have hc := h.complementary {1, 5, 8, 9} {0, 2, 3} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a9 a105

theorem c20704 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 2, 4} → ¬ T {3, 6, 7} → False := by
  intro a256 n10 n95
  have hc := h.complementary {1, 5, 8, 9} {0, 2, 4} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {3, 6, 7} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n95)

theorem c20705 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 4} → T {3, 6, 7} → False := by
  intro a256 a10 a95
  have hc := h.complementary {1, 5, 8, 9} {0, 2, 4} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a10 a95

theorem c20707 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 6} → T {3, 4, 7} → False := by
  intro a256 a12 a88
  have hc := h.complementary {1, 5, 8, 9} {0, 2, 6} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a12 a88

theorem c20709 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 7} → T {3, 4, 6} → False := by
  intro a256 a13 a87
  have hc := h.complementary {1, 5, 8, 9} {0, 2, 7} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a13 a87

theorem c20713 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 3, 6} → T {2, 4, 7} → False := by
  intro a256 a18 a73
  have hc := h.complementary {1, 5, 8, 9} {0, 3, 6} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a18 a73

theorem c20716 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 4, 6} → ¬ T {2, 3, 7} → False := by
  intro a256 n23 n68
  have hc := h.complementary {1, 5, 8, 9} {0, 4, 6} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {2, 3, 7} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n68)

theorem c20717 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 4, 6} → T {2, 3, 7} → False := by
  intro a256 a23 a68
  have hc := h.complementary {1, 5, 8, 9} {0, 4, 6} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {2, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a23 a68

theorem c20718 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {2, 3, 6} → False := by
  intro a256 n24 n67
  have hc := h.complementary {1, 5, 8, 9} {0, 4, 7} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 3, 6} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n67)

theorem c20719 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 4, 7} → T {2, 3, 6} → False := by
  intro a256 a24 a67
  have hc := h.complementary {1, 5, 8, 9} {0, 4, 7} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 3, 6} := by decide
  rw [he] at hc
  exact hc.mp a24 a67

theorem c20720 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 6, 7} → ¬ T {2, 3, 4} → False := by
  intro a256 n31 n65
  have hc := h.complementary {1, 5, 8, 9} {0, 6, 7} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {2, 3, 4} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n65)

theorem c20721 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 6, 7} → T {2, 3, 4} → False := by
  intro a256 a31 a65
  have hc := h.complementary {1, 5, 8, 9} {0, 6, 7} a256 (by decide) (by decide)
  have he : ( {1, 5, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {2, 3, 4} := by decide
  rw [he] at hc
  exact hc.mp a31 a65

theorem c20727 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 3} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a256 a9 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 8, 9} {0, 2} {3, 6, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c20731 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 3} → T {0, 3, 4} → T {0, 3, 6} → False := by
  intro a256 a9 a16 a18
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 8, 9} {0, 3} {2, 4, 6} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)

theorem c20735 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 3} → T {0, 3, 6} → T {0, 3, 7} → False := by
  intro a256 a9 a18 a19
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 8, 9} {0, 3} {2, 6, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)

theorem c20743 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 4} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a256 a10 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 8, 9} {0, 4} {2, 6, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c20752 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 3, 6} → ¬ T {0, 4, 6} → ¬ T {0, 6, 7} → False := by
  intro a256 n18 n23 n31
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {0, 6} {3, 4, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)
  · exact n23 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) ht)
  · exact n31 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) ht)

theorem c20763 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 3} → T {2, 3, 4} → T {2, 3, 6} → False := by
  intro a256 a9 a65 a67
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 8, 9} {2, 3} {0, 4, 6} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)

theorem c20767 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → T {0, 2, 3} → T {2, 3, 6} → T {2, 3, 7} → False := by
  intro a256 a9 a67 a68
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 5, 8, 9} {2, 3} {0, 6, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) a68)

theorem c20768 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {2, 3, 4} → ¬ T {2, 3, 6} → ¬ T {2, 3, 7} → False := by
  intro a256 n65 n67 n68
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {2, 3} {4, 6, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n65 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) ht)

theorem c20772 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 7} → False := by
  intro a256 n10 n65 n73
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {2, 4} {0, 3, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) ht)

theorem c20804 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 6, 7} → False := by
  intro a256 n18 n67 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {3, 6} {0, 2, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n18 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 6} = {0, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

theorem c20808 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {2, 3, 6} → ¬ T {3, 4, 6} → ¬ T {3, 6, 7} → False := by
  intro a256 n67 n87 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {3, 6} {2, 4, 7} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases060
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases060.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c22090 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {0, 6, 8} → ¬ T {5, 6, 8} → ¬ T {6, 7, 8} → False := by
  intro a265 n32 n112 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 9} {6, 8} {0, 5, 7} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n32 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) ht)

theorem c22103 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 1, 4} → T {7, 8, 9} → False := by
  intro a266 a3 a120
  have hc := h.complementary {2, 3, 5, 6} {0, 1, 4} a266 (by decide) (by decide)
  have he : ( {2, 3, 5, 6} : Finset Labels)ᶜ \ {0, 1, 4} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a3 a120

theorem c22104 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → ¬ T {0, 1, 7} → ¬ T {4, 8, 9} → False := by
  intro a266 n6 n110
  have hc := h.complementary {2, 3, 5, 6} {0, 1, 7} a266 (by decide) (by decide)
  have he : ( {2, 3, 5, 6} : Finset Labels)ᶜ \ {0, 1, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n6 (hc.mpr n110)

theorem c22105 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 1, 7} → T {4, 8, 9} → False := by
  intro a266 a6 a110
  have hc := h.complementary {2, 3, 5, 6} {0, 1, 7} a266 (by decide) (by decide)
  have he : ( {2, 3, 5, 6} : Finset Labels)ᶜ \ {0, 1, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a6 a110

theorem c22111 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 4, 7} → T {1, 8, 9} → False := by
  intro a266 a24 a64
  have hc := h.complementary {2, 3, 5, 6} {0, 4, 7} a266 (by decide) (by decide)
  have he : ( {2, 3, 5, 6} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a64

theorem c22193 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {1, 4, 9} → T {1, 7, 9} → T {1, 8, 9} → False := by
  intro a266 a54 a63 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 6} {1, 9} {4, 7, 8} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c22196 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → ¬ T {0, 4, 7} → ¬ T {1, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a266 n24 n52 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 6} {4, 7} {0, 1, 9} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c22197 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 4, 7} → T {1, 4, 7} → T {4, 7, 9} → False := by
  intro a266 a24 a52 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 6} {4, 7} {0, 1, 9} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c22198 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → ¬ T {0, 4, 7} → ¬ T {4, 7, 8} → ¬ T {4, 7, 9} → False := by
  intro a266 n24 n108 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 6} {4, 7} {0, 8, 9} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c22199 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 4, 7} → T {4, 7, 8} → T {4, 7, 9} → False := by
  intro a266 a24 a108 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 6} {4, 7} {0, 8, 9} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c22215 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 4, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a266 a26 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 6} {4, 9} {0, 7, 8} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c22231 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → T {0, 7, 9} → T {4, 7, 9} → T {7, 8, 9} → False := by
  intro a266 a35 a109 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 6} {7, 9} {0, 4, 8} a266 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) a120)

theorem c22242 (h : TenSystem T Q) :
    Q {2, 3, 5, 7} → ¬ T {0, 1, 4} → ¬ T {6, 8, 9} → False := by
  intro a267 n3 n119
  have hc := h.complementary {2, 3, 5, 7} {0, 1, 4} a267 (by decide) (by decide)
  have he : ( {2, 3, 5, 7} : Finset Labels)ᶜ \ {0, 1, 4} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n119)

theorem c22244 (h : TenSystem T Q) :
    Q {2, 3, 5, 7} → ¬ T {0, 1, 6} → ¬ T {4, 8, 9} → False := by
  intro a267 n5 n110
  have hc := h.complementary {2, 3, 5, 7} {0, 1, 6} a267 (by decide) (by decide)
  have he : ( {2, 3, 5, 7} : Finset Labels)ᶜ \ {0, 1, 6} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n110)

theorem c22357 (h : TenSystem T Q) :
    Q {2, 3, 5, 7} → T {1, 4, 9} → T {4, 6, 9} → T {4, 8, 9} → False := by
  intro a267 a54 a107 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 7} {4, 9} {1, 6, 8} a267 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c22382 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 1, 4} → ¬ T {6, 7, 9} → False := by
  intro a268 n3 n118
  have hc := h.complementary {2, 3, 5, 8} {0, 1, 4} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 1, 4} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n118)

theorem c22383 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 1, 4} → T {6, 7, 9} → False := by
  intro a268 a3 a118
  have hc := h.complementary {2, 3, 5, 8} {0, 1, 4} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 1, 4} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a3 a118

theorem c22384 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 1, 6} → ¬ T {4, 7, 9} → False := by
  intro a268 n5 n109
  have hc := h.complementary {2, 3, 5, 8} {0, 1, 6} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 1, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n109)

theorem c22386 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 1, 7} → ¬ T {4, 6, 9} → False := by
  intro a268 n6 n107
  have hc := h.complementary {2, 3, 5, 8} {0, 1, 7} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 1, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n6 (hc.mpr n107)

theorem c22388 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 1, 9} → ¬ T {4, 6, 7} → False := by
  intro a268 n8 n105
  have hc := h.complementary {2, 3, 5, 8} {0, 1, 9} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n105)

theorem c22389 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 1, 9} → T {4, 6, 7} → False := by
  intro a268 a8 a105
  have hc := h.complementary {2, 3, 5, 8} {0, 1, 9} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a8 a105

theorem c22393 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 7} → T {1, 6, 9} → False := by
  intro a268 a24 a61
  have hc := h.complementary {2, 3, 5, 8} {0, 4, 7} a268 (by decide) (by decide)
  have he : ( {2, 3, 5, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a61

theorem c22402 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 1, 4} → ¬ T {0, 1, 6} → ¬ T {0, 1, 7} → False := by
  intro a268 n3 n5 n6
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {0, 1} {4, 6, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)
  · exact n6 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) ht)

theorem c22423 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 1, 6} → T {0, 6, 7} → T {0, 6, 9} → False := by
  intro a268 a5 a31 a33
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {0, 6} {1, 7, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 6} = {0, 6, 9} by decide)) a33)

theorem c22451 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 1, 6} → T {1, 4, 6} → T {1, 6, 7} → False := by
  intro a268 a5 a51 a59
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {1, 6} {0, 4, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 6} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) a59)

theorem c22475 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 6} → T {1, 4, 6} → T {4, 6, 7} → False := by
  intro a268 a23 a51 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 6} {0, 1, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c22477 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 6} → T {1, 4, 6} → T {4, 6, 9} → False := by
  intro a268 a23 a51 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 6} {0, 1, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c22478 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a268 n23 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {4, 6} {0, 7, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c22479 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a268 a23 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 6} {0, 7, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c22481 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {1, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a268 a51 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 6} {1, 7, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c22483 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 7} → T {1, 4, 7} → T {4, 6, 7} → False := by
  intro a268 a24 a52 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 7} {0, 1, 6} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c22485 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 7} → T {1, 4, 7} → T {4, 7, 9} → False := by
  intro a268 a24 a52 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 7} {0, 1, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c22486 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a268 n24 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {4, 7} {0, 6, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c22487 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a268 a24 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 7} {0, 6, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c22494 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 4, 9} → ¬ T {4, 6, 9} → ¬ T {4, 7, 9} → False := by
  intro a268 n26 n107 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {4, 9} {0, 6, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n26 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)

theorem c22497 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {1, 4, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a268 a54 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {4, 9} {1, 6, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c22502 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 6, 7} → ¬ T {4, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a268 n31 n105 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {6, 7} {0, 4, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c22503 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  intro a268 a31 a105 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {6, 7} {0, 4, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c22505 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {1, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  intro a268 a59 a105 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {6, 7} {1, 4, 9} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c22506 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 6, 9} → ¬ T {1, 6, 9} → ¬ T {4, 6, 9} → False := by
  intro a268 n33 n61 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {6, 9} {0, 1, 4} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n33 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) ht)
  · exact n61 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)

theorem c22510 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {0, 6, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a268 n33 n107 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {6, 9} {0, 4, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n33 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c22511 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {0, 6, 9} → T {4, 6, 9} → T {6, 7, 9} → False := by
  intro a268 a33 a107 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {6, 9} {0, 4, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c22512 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {1, 6, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a268 n61 n107 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 8} {6, 9} {1, 4, 7} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n61 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c22521 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → T {1, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a268 a63 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 8} {7, 9} {1, 4, 6} a268 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c22522 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {0, 1, 4} → ¬ T {6, 7, 8} → False := by
  intro a269 n3 n117
  have hc := h.complementary {2, 3, 5, 9} {0, 1, 4} a269 (by decide) (by decide)
  have he : ( {2, 3, 5, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n117)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases061
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases061.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c22528 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {0, 1, 8} → ¬ T {4, 6, 7} → False := by
  intro a269 n7 n105
  have hc := h.complementary {2, 3, 5, 9} {0, 1, 8} a269 (by decide) (by decide)
  have he : ( {2, 3, 5, 9} : Finset Labels)ᶜ \ {0, 1, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n7 (hc.mpr n105)

theorem c22542 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {0, 1, 4} → ¬ T {0, 1, 6} → ¬ T {0, 1, 7} → False := by
  intro a269 n3 n5 n6
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 9} {0, 1} {4, 6, 7} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)
  · exact n6 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) ht)

theorem c22565 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → T {0, 4, 6} → T {0, 6, 7} → T {0, 6, 8} → False := by
  intro a269 a23 a31 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 9} {0, 6} {4, 7, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) a32)

theorem c22597 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → T {1, 4, 6} → T {1, 6, 7} → T {1, 6, 8} → False := by
  intro a269 a51 a59 a60
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 9} {1, 6} {4, 7, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 6} = {1, 6, 8} by decide)) a60)

theorem c22615 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → T {0, 4, 6} → T {1, 4, 6} → T {4, 6, 7} → False := by
  intro a269 a23 a51 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 9} {4, 6} {0, 1, 7} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c22618 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {0, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 8} → False := by
  intro a269 n23 n105 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 9} {4, 6} {0, 7, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) ht)

theorem c22621 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → T {1, 4, 6} → T {4, 6, 7} → T {4, 6, 8} → False := by
  intro a269 a51 a105 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 9} {4, 6} {1, 7, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c22627 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → T {0, 4, 7} → T {4, 6, 7} → T {4, 7, 8} → False := by
  intro a269 a24 a105 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 9} {4, 7} {0, 6, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)

theorem c22640 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {0, 6, 7} → ¬ T {1, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a269 n31 n59 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 9} {6, 7} {0, 1, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c22642 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {0, 6, 7} → ¬ T {4, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a269 n31 n105 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 5, 9} {6, 7} {0, 4, 8} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c22651 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → T {0, 6, 8} → T {4, 6, 8} → T {6, 7, 8} → False := by
  intro a269 a32 a106 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 5, 9} {6, 8} {0, 4, 7} a269 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) a32)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)

theorem c22663 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 1, 4} → T {5, 8, 9} → False := by
  intro a270 a3 a116
  have hc := h.complementary {2, 3, 6, 7} {0, 1, 4} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 1, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a3 a116

theorem c22664 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 1, 5} → ¬ T {4, 8, 9} → False := by
  intro a270 n4 n110
  have hc := h.complementary {2, 3, 6, 7} {0, 1, 5} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 1, 5} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n110)

theorem c22665 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 1, 5} → T {4, 8, 9} → False := by
  intro a270 a4 a110
  have hc := h.complementary {2, 3, 6, 7} {0, 1, 5} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 1, 5} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a4 a110

theorem c22668 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 1, 9} → ¬ T {4, 5, 8} → False := by
  intro a270 n8 n103
  have hc := h.complementary {2, 3, 6, 7} {0, 1, 9} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 1, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n103)

theorem c22670 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 4, 5} → ¬ T {1, 8, 9} → False := by
  intro a270 n22 n64
  have hc := h.complementary {2, 3, 6, 7} {0, 4, 5} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n64)

theorem c22674 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 4, 9} → ¬ T {1, 5, 8} → False := by
  intro a270 n26 n57
  have hc := h.complementary {2, 3, 6, 7} {0, 4, 9} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 4, 9} = {1, 5, 8} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n57)

theorem c22677 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 5, 8} → T {1, 4, 9} → False := by
  intro a270 a29 a54
  have hc := h.complementary {2, 3, 6, 7} {0, 5, 8} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a54

theorem c22679 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 5, 9} → T {1, 4, 8} → False := by
  intro a270 a30 a53
  have hc := h.complementary {2, 3, 6, 7} {0, 5, 9} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 5, 9} = {1, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a30 a53

theorem c22681 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 8, 9} → T {1, 4, 5} → False := by
  intro a270 a36 a50
  have hc := h.complementary {2, 3, 6, 7} {0, 8, 9} a270 (by decide) (by decide)
  have he : ( {2, 3, 6, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {1, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a36 a50

theorem c22690 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 1, 4} → ¬ T {0, 4, 5} → ¬ T {0, 4, 8} → False := by
  intro a270 n3 n22 n25
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 7} {0, 4} {1, 5, 8} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)
  · exact n25 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 4} = {0, 4, 8} by decide)) ht)

theorem c22723 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 1, 4} → T {1, 4, 5} → T {1, 4, 8} → False := by
  intro a270 a3 a50 a53
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {1, 4} {0, 5, 8} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 4} = {1, 4, 8} by decide)) a53)

theorem c22724 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 1, 4} → ¬ T {1, 4, 5} → ¬ T {1, 4, 9} → False := by
  intro a270 n3 n50 n54
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 7} {1, 4} {0, 5, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) ht)
  · exact n50 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) ht)
  · exact n54 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) ht)

theorem c22725 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 1, 4} → T {1, 4, 5} → T {1, 4, 9} → False := by
  intro a270 a3 a50 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {1, 4} {0, 5, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) a54)

theorem c22726 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 1, 4} → ¬ T {1, 4, 8} → ¬ T {1, 4, 9} → False := by
  intro a270 n3 n53 n54
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 7} {1, 4} {0, 8, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) ht)
  · exact n53 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 4} = {1, 4, 8} by decide)) ht)
  · exact n54 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) ht)

theorem c22766 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 4, 8} → ¬ T {4, 5, 8} → ¬ T {4, 8, 9} → False := by
  intro a270 n25 n103 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 7} {4, 8} {0, 5, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) ht)

theorem c22777 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {1, 4, 9} → T {4, 5, 9} → T {4, 8, 9} → False := by
  intro a270 a54 a104 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {4, 9} {1, 5, 8} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c22780 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a270 n29 n57 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 7} {5, 8} {0, 1, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c22781 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 5, 8} → T {1, 5, 8} → T {5, 8, 9} → False := by
  intro a270 a29 a57 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {5, 8} {0, 1, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c22783 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a270 a29 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {5, 8} {0, 4, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c22784 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a270 n57 n103 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 7} {5, 8} {1, 4, 9} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c22799 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {0, 8, 9} → T {4, 8, 9} → T {5, 8, 9} → False := by
  intro a270 a36 a110 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {8, 9} {0, 4, 5} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)

theorem c22801 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → T {1, 8, 9} → T {4, 8, 9} → T {5, 8, 9} → False := by
  intro a270 a64 a110 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 7} {8, 9} {1, 4, 5} a270 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)

theorem c22802 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → ¬ T {0, 1, 4} → ¬ T {5, 7, 9} → False := by
  intro a271 n3 n115
  have hc := h.complementary {2, 3, 6, 8} {0, 1, 4} a271 (by decide) (by decide)
  have he : ( {2, 3, 6, 8} : Finset Labels)ᶜ \ {0, 1, 4} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n115)

theorem c22804 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → ¬ T {0, 1, 5} → ¬ T {4, 7, 9} → False := by
  intro a271 n4 n109
  have hc := h.complementary {2, 3, 6, 8} {0, 1, 5} a271 (by decide) (by decide)
  have he : ( {2, 3, 6, 8} : Finset Labels)ᶜ \ {0, 1, 5} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n109)

theorem c22805 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 1, 5} → T {4, 7, 9} → False := by
  intro a271 a4 a109
  have hc := h.complementary {2, 3, 6, 8} {0, 1, 5} a271 (by decide) (by decide)
  have he : ( {2, 3, 6, 8} : Finset Labels)ᶜ \ {0, 1, 5} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a4 a109

theorem c22811 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 4, 5} → T {1, 7, 9} → False := by
  intro a271 a22 a63
  have hc := h.complementary {2, 3, 6, 8} {0, 4, 5} a271 (by decide) (by decide)
  have he : ( {2, 3, 6, 8} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a22 a63

theorem c22813 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 4, 7} → T {1, 5, 9} → False := by
  intro a271 a24 a58
  have hc := h.complementary {2, 3, 6, 8} {0, 4, 7} a271 (by decide) (by decide)
  have he : ( {2, 3, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a58

theorem c22831 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 1, 4} → T {0, 4, 5} → T {0, 4, 7} → False := by
  intro a271 a3 a22 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {0, 4} {1, 5, 7} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c22838 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → ¬ T {0, 1, 5} → ¬ T {0, 4, 5} → ¬ T {0, 5, 7} → False := by
  intro a271 n4 n22 n28
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 8} {0, 5} {1, 4, 7} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 5} = {0, 4, 5} by decide)) ht)
  · exact n28 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 5} = {0, 5, 7} by decide)) ht)

theorem c22840 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → ¬ T {0, 1, 5} → ¬ T {0, 4, 5} → ¬ T {0, 5, 9} → False := by
  intro a271 n4 n22 n30
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 8} {0, 5} {1, 4, 9} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 5} = {0, 4, 5} by decide)) ht)
  · exact n30 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 5} = {0, 5, 9} by decide)) ht)

theorem c22847 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 1, 7} → T {0, 4, 7} → T {0, 5, 7} → False := by
  intro a271 a6 a24 a28
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {0, 7} {1, 4, 5} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 7} = {0, 1, 7} by decide)) a6)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 7} = {0, 5, 7} by decide)) a28)

theorem c22861 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 4, 9} → T {0, 5, 9} → T {0, 7, 9} → False := by
  intro a271 a26 a30 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {0, 9} {4, 5, 7} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c22863 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 1, 4} → T {1, 4, 5} → T {1, 4, 7} → False := by
  intro a271 a3 a50 a52
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {1, 4} {0, 5, 7} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 4} = {1, 4, 7} by decide)) a52)

theorem c22871 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 1, 5} → T {1, 4, 5} → T {1, 5, 7} → False := by
  intro a271 a4 a50 a56
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {1, 5} {0, 4, 7} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases070
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases070.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c27508 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 8} → ¬ T {1, 2, 8} → ¬ T {1, 6, 8} → False := by
  intro a304 n7 n42 n60
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {1, 8} {0, 2, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n7 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 8} = {0, 1, 8} by decide)) ht)
  · exact n42 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 8} = {1, 2, 8} by decide)) ht)
  · exact n60 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 8} = {1, 6, 8} by decide)) ht)

theorem c27540 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 5, 6} → ¬ T {1, 5, 6} → ¬ T {5, 6, 8} → False := by
  intro a304 n27 n55 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {5, 6} {0, 1, 8} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n55 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c27548 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a304 n29 n57 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {5, 8} {0, 1, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c27550 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a304 n29 n78 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {5, 8} {0, 2, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c27563 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 1, 2} → T {5, 6, 7} → False := by
  intro a305 a1 a111
  have hc := h.complementary {3, 4, 8, 9} {0, 1, 2} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a1 a111

theorem c27566 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 1, 6} → ¬ T {2, 5, 7} → False := by
  intro a305 n5 n77
  have hc := h.complementary {3, 4, 8, 9} {0, 1, 6} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 5, 7} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n77)

theorem c27569 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 1, 7} → T {2, 5, 6} → False := by
  intro a305 a6 a76
  have hc := h.complementary {3, 4, 8, 9} {0, 1, 7} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 1, 7} = {2, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a6 a76

theorem c27571 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 2, 5} → T {1, 6, 7} → False := by
  intro a305 a11 a59
  have hc := h.complementary {3, 4, 8, 9} {0, 2, 5} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {1, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a11 a59

theorem c27572 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 2, 6} → ¬ T {1, 5, 7} → False := by
  intro a305 n12 n56
  have hc := h.complementary {3, 4, 8, 9} {0, 2, 6} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 5, 7} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n56)

theorem c27573 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 2, 6} → T {1, 5, 7} → False := by
  intro a305 a12 a56
  have hc := h.complementary {3, 4, 8, 9} {0, 2, 6} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a12 a56

theorem c27575 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 2, 7} → T {1, 5, 6} → False := by
  intro a305 a13 a55
  have hc := h.complementary {3, 4, 8, 9} {0, 2, 7} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a13 a55

theorem c27578 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 5, 7} → ¬ T {1, 2, 6} → False := by
  intro a305 n28 n40
  have hc := h.complementary {3, 4, 8, 9} {0, 5, 7} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 2, 6} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n40)

theorem c27580 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 6, 7} → ¬ T {1, 2, 5} → False := by
  intro a305 n31 n39
  have hc := h.complementary {3, 4, 8, 9} {0, 6, 7} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n39)

theorem c27581 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 6, 7} → T {1, 2, 5} → False := by
  intro a305 a31 a39
  have hc := h.complementary {3, 4, 8, 9} {0, 6, 7} a305 (by decide) (by decide)
  have he : ( {3, 4, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 2, 5} := by decide
  rw [he] at hc
  exact hc.mp a31 a39

theorem c27587 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 1, 2} → T {0, 1, 6} → T {0, 1, 7} → False := by
  intro a305 a1 a5 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {0, 1} {2, 6, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c27588 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 1, 5} → ¬ T {0, 1, 6} → ¬ T {0, 1, 7} → False := by
  intro a305 n4 n5 n6
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 8, 9} {0, 1} {5, 6, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)
  · exact n6 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) ht)

theorem c27595 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a305 a1 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {0, 2} {1, 6, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c27621 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 2, 7} → T {0, 5, 7} → T {0, 6, 7} → False := by
  intro a305 a13 a28 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {0, 7} {2, 5, 6} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 7} = {0, 5, 7} by decide)) a28)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 7} = {0, 6, 7} by decide)) a31)

theorem c27623 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 6} → False := by
  intro a305 a1 a39 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {1, 2} {0, 5, 6} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c27628 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {1, 2, 5} → ¬ T {1, 2, 6} → ¬ T {1, 2, 7} → False := by
  intro a305 n39 n40 n41
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 8, 9} {1, 2} {5, 6, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n39 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) ht)

theorem c27640 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 1, 6} → ¬ T {1, 2, 6} → ¬ T {1, 6, 7} → False := by
  intro a305 n5 n40 n59
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 8, 9} {1, 6} {0, 2, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 6} = {0, 1, 6} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 6} = {1, 2, 6} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) ht)

theorem c27667 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 2, 6} → T {2, 5, 6} → T {2, 6, 7} → False := by
  intro a305 a12 a76 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {2, 6} {0, 5, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

theorem c27675 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 2, 7} → T {2, 5, 7} → T {2, 6, 7} → False := by
  intro a305 a13 a77 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {2, 7} {0, 5, 6} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 7} = {2, 5, 7} by decide)) a77)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c27680 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 5, 6} → ¬ T {1, 5, 6} → ¬ T {5, 6, 7} → False := by
  intro a305 n27 n55 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 8, 9} {5, 6} {0, 1, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n55 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)

theorem c27682 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {0, 5, 6} → ¬ T {2, 5, 6} → ¬ T {5, 6, 7} → False := by
  intro a305 n27 n76 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 8, 9} {5, 6} {0, 2, 7} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)

theorem c27695 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → T {0, 6, 7} → T {1, 6, 7} → T {2, 6, 7} → False := by
  intro a305 a31 a59 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 8, 9} {6, 7} {0, 1, 2} a305 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)

theorem c27703 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → T {0, 1, 2} → T {4, 8, 9} → False := by
  intro a306 a1 a110
  have hc := h.complementary {3, 5, 6, 7} {0, 1, 2} a306 (by decide) (by decide)
  have he : ( {3, 5, 6, 7} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a110

theorem c27704 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {0, 1, 4} → ¬ T {2, 8, 9} → False := by
  intro a306 n3 n85
  have hc := h.complementary {3, 5, 6, 7} {0, 1, 4} a306 (by decide) (by decide)
  have he : ( {3, 5, 6, 7} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 8, 9} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n85)

theorem c27710 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {0, 2, 4} → ¬ T {1, 8, 9} → False := by
  intro a306 n10 n64
  have hc := h.complementary {3, 5, 6, 7} {0, 2, 4} a306 (by decide) (by decide)
  have he : ( {3, 5, 6, 7} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n64)

theorem c27718 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {0, 4, 9} → ¬ T {1, 2, 8} → False := by
  intro a306 n26 n42
  have hc := h.complementary {3, 5, 6, 7} {0, 4, 9} a306 (by decide) (by decide)
  have he : ( {3, 5, 6, 7} : Finset Labels)ᶜ \ {0, 4, 9} = {1, 2, 8} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n42)

theorem c27720 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {0, 8, 9} → ¬ T {1, 2, 4} → False := by
  intro a306 n36 n38
  have hc := h.complementary {3, 5, 6, 7} {0, 8, 9} a306 (by decide) (by decide)
  have he : ( {3, 5, 6, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n36 (hc.mpr n38)

theorem c27721 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → T {0, 8, 9} → T {1, 2, 4} → False := by
  intro a306 a36 a38
  have hc := h.complementary {3, 5, 6, 7} {0, 8, 9} a306 (by decide) (by decide)
  have he : ( {3, 5, 6, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {1, 2, 4} := by decide
  rw [he] at hc
  exact hc.mp a36 a38

theorem c27765 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a306 a1 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 7} {1, 2} {0, 4, 9} a306 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c27827 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → T {0, 4, 9} → T {1, 4, 9} → T {2, 4, 9} → False := by
  intro a306 a26 a54 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 7} {4, 9} {0, 1, 2} a306 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)

theorem c27838 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {0, 8, 9} → ¬ T {2, 8, 9} → ¬ T {4, 8, 9} → False := by
  intro a306 n36 n85 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 7} {8, 9} {0, 2, 4} a306 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n36 (Eq.mp (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) ht)
  · exact n85 (Eq.mp (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) ht)

theorem c27843 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {4, 7, 9} → False := by
  intro a307 a1 a109
  have hc := h.complementary {3, 5, 6, 8} {0, 1, 2} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a109

theorem c27849 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 9} → T {2, 4, 7} → False := by
  intro a307 a8 a73
  have hc := h.complementary {3, 5, 6, 8} {0, 1, 9} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a8 a73

theorem c27854 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 2, 9} → ¬ T {1, 4, 7} → False := by
  intro a307 n15 n52
  have hc := h.complementary {3, 5, 6, 8} {0, 2, 9} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {1, 4, 7} := by decide
  rw [he] at hc
  exact n15 (hc.mpr n52)

theorem c27855 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 2, 9} → T {1, 4, 7} → False := by
  intro a307 a15 a52
  have hc := h.complementary {3, 5, 6, 8} {0, 2, 9} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {1, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a15 a52

theorem c27856 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {1, 2, 9} → False := by
  intro a307 n24 n43
  have hc := h.complementary {3, 5, 6, 8} {0, 4, 7} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 2, 9} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n43)

theorem c27857 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 4, 7} → T {1, 2, 9} → False := by
  intro a307 a24 a43
  have hc := h.complementary {3, 5, 6, 8} {0, 4, 7} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 2, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a43

theorem c27858 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 4, 9} → ¬ T {1, 2, 7} → False := by
  intro a307 n26 n41
  have hc := h.complementary {3, 5, 6, 8} {0, 4, 9} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 9} = {1, 2, 7} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n41)

theorem c27859 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 4, 9} → T {1, 2, 7} → False := by
  intro a307 a26 a41
  have hc := h.complementary {3, 5, 6, 8} {0, 4, 9} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 9} = {1, 2, 7} := by decide
  rw [he] at hc
  exact hc.mp a26 a41

theorem c27860 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 7, 9} → ¬ T {1, 2, 4} → False := by
  intro a307 n35 n38
  have hc := h.complementary {3, 5, 6, 8} {0, 7, 9} a307 (by decide) (by decide)
  have he : ( {3, 5, 6, 8} : Finset Labels)ᶜ \ {0, 7, 9} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n35 (hc.mpr n38)

theorem c27863 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 7} → False := by
  intro a307 a1 a3 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {0, 1} {2, 4, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c27865 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 9} → False := by
  intro a307 a1 a3 a8
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {0, 1} {2, 4, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 1} = {0, 1, 9} by decide)) a8)

theorem c27871 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {0, 2, 4} → T {0, 2, 7} → False := by
  intro a307 a1 a10 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {0, 2} {1, 4, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases072
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases072.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c28213 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {1, 2, 9} → T {1, 4, 9} → T {1, 6, 9} → False := by
  intro a309 a43 a54 a61
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 9} {2, 4, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) a61)

theorem c28239 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 4, 6} → T {1, 4, 6} → T {2, 4, 6} → False := by
  intro a309 a23 a51 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {4, 6} {0, 1, 2} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)

theorem c28240 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 4, 6} → ¬ T {1, 4, 6} → ¬ T {4, 6, 9} → False := by
  intro a309 n23 n51 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 7, 8} {4, 6} {0, 1, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c28242 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 4, 6} → ¬ T {2, 4, 6} → ¬ T {4, 6, 9} → False := by
  intro a309 n23 n72 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 7, 8} {4, 6} {0, 2, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c28244 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {1, 4, 6} → ¬ T {2, 4, 6} → ¬ T {4, 6, 9} → False := by
  intro a309 n51 n72 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 7, 8} {4, 6} {1, 2, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c28263 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → T {0, 1, 2} → T {4, 6, 8} → False := by
  intro a310 a1 a106
  have hc := h.complementary {3, 5, 7, 9} {0, 1, 2} a310 (by decide) (by decide)
  have he : ( {3, 5, 7, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a1 a106

theorem c28274 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → ¬ T {0, 2, 8} → ¬ T {1, 4, 6} → False := by
  intro a310 n14 n51
  have hc := h.complementary {3, 5, 7, 9} {0, 2, 8} a310 (by decide) (by decide)
  have he : ( {3, 5, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n51)

theorem c28278 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → ¬ T {0, 4, 8} → ¬ T {1, 2, 6} → False := by
  intro a310 n25 n40
  have hc := h.complementary {3, 5, 7, 9} {0, 4, 8} a310 (by decide) (by decide)
  have he : ( {3, 5, 7, 9} : Finset Labels)ᶜ \ {0, 4, 8} = {1, 2, 6} := by decide
  rw [he] at hc
  exact n25 (hc.mpr n40)

theorem c28291 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → T {0, 1, 2} → T {0, 2, 4} → T {0, 2, 6} → False := by
  intro a310 a1 a10 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 9} {0, 2} {1, 4, 6} a310 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c28295 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 8} → False := by
  intro a310 a1 a12 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 9} {0, 2} {1, 6, 8} a310 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c28327 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 8} → False := by
  intro a310 a1 a40 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 9} {1, 2} {0, 6, 8} a310 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c28355 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → T {0, 2, 4} → T {1, 2, 4} → T {2, 4, 6} → False := by
  intro a310 a10 a38 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 9} {2, 4} {0, 1, 6} a310 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)

theorem c28379 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → T {0, 4, 6} → T {1, 4, 6} → T {2, 4, 6} → False := by
  intro a310 a23 a51 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 9} {4, 6} {0, 1, 2} a310 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)

theorem c28403 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {4, 6, 7} → False := by
  intro a311 a1 a105
  have hc := h.complementary {3, 5, 8, 9} {0, 1, 2} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a1 a105

theorem c28404 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 1, 4} → ¬ T {2, 6, 7} → False := by
  intro a311 n3 n80
  have hc := h.complementary {3, 5, 8, 9} {0, 1, 4} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 6, 7} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n80)

theorem c28405 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 4} → T {2, 6, 7} → False := by
  intro a311 a3 a80
  have hc := h.complementary {3, 5, 8, 9} {0, 1, 4} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a3 a80

theorem c28407 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 6} → T {2, 4, 7} → False := by
  intro a311 a5 a73
  have hc := h.complementary {3, 5, 8, 9} {0, 1, 6} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a5 a73

theorem c28408 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 1, 7} → ¬ T {2, 4, 6} → False := by
  intro a311 n6 n72
  have hc := h.complementary {3, 5, 8, 9} {0, 1, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 7} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n6 (hc.mpr n72)

theorem c28411 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 2, 4} → T {1, 6, 7} → False := by
  intro a311 a10 a59
  have hc := h.complementary {3, 5, 8, 9} {0, 2, 4} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a10 a59

theorem c28412 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 2, 6} → ¬ T {1, 4, 7} → False := by
  intro a311 n12 n52
  have hc := h.complementary {3, 5, 8, 9} {0, 2, 6} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 4, 7} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n52)

theorem c28413 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 2, 6} → T {1, 4, 7} → False := by
  intro a311 a12 a52
  have hc := h.complementary {3, 5, 8, 9} {0, 2, 6} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a12 a52

theorem c28414 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 2, 7} → ¬ T {1, 4, 6} → False := by
  intro a311 n13 n51
  have hc := h.complementary {3, 5, 8, 9} {0, 2, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n51)

theorem c28415 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 2, 7} → T {1, 4, 6} → False := by
  intro a311 a13 a51
  have hc := h.complementary {3, 5, 8, 9} {0, 2, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a13 a51

theorem c28416 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 4, 6} → ¬ T {1, 2, 7} → False := by
  intro a311 n23 n41
  have hc := h.complementary {3, 5, 8, 9} {0, 4, 6} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 2, 7} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n41)

theorem c28417 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 4, 6} → T {1, 2, 7} → False := by
  intro a311 a23 a41
  have hc := h.complementary {3, 5, 8, 9} {0, 4, 6} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 2, 7} := by decide
  rw [he] at hc
  exact hc.mp a23 a41

theorem c28418 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 2, 6} → False := by
  intro a311 n24 n40
  have hc := h.complementary {3, 5, 8, 9} {0, 4, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 2, 6} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n40)

theorem c28419 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 4, 7} → T {1, 2, 6} → False := by
  intro a311 a24 a40
  have hc := h.complementary {3, 5, 8, 9} {0, 4, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 2, 6} := by decide
  rw [he] at hc
  exact hc.mp a24 a40

theorem c28420 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 6, 7} → ¬ T {1, 2, 4} → False := by
  intro a311 n31 n38
  have hc := h.complementary {3, 5, 8, 9} {0, 6, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n38)

theorem c28421 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 6, 7} → T {1, 2, 4} → False := by
  intro a311 a31 a38
  have hc := h.complementary {3, 5, 8, 9} {0, 6, 7} a311 (by decide) (by decide)
  have he : ( {3, 5, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 2, 4} := by decide
  rw [he] at hc
  exact hc.mp a31 a38

theorem c28423 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 6} → False := by
  intro a311 a1 a3 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 1} {2, 4, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c28425 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 7} → False := by
  intro a311 a1 a3 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 1} {2, 4, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c28428 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 1, 6} → ¬ T {0, 1, 7} → False := by
  intro a311 n3 n5 n6
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {0, 1} {4, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)
  · exact n6 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) ht)

theorem c28431 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {0, 2, 4} → T {0, 2, 6} → False := by
  intro a311 a1 a10 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 2} {1, 4, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c28435 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a311 a1 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 2} {1, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c28436 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 2, 4} → ¬ T {0, 2, 6} → ¬ T {0, 2, 7} → False := by
  intro a311 n10 n12 n13
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {0, 2} {4, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) ht)

theorem c28443 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 4} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a311 a3 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 4} {1, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c28445 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 2, 4} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a311 a10 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 4} {2, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c28459 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 7} → T {0, 4, 7} → T {0, 6, 7} → False := by
  intro a311 a6 a24 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 7} {1, 4, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 7} = {0, 1, 7} by decide)) a6)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 7} = {0, 6, 7} by decide)) a31)

theorem c28461 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 2, 7} → T {0, 4, 7} → T {0, 6, 7} → False := by
  intro a311 a13 a24 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {0, 7} {2, 4, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 7} = {0, 6, 7} by decide)) a31)

theorem c28463 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 6} → False := by
  intro a311 a1 a38 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {1, 2} {0, 4, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c28465 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 7} → False := by
  intro a311 a1 a38 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {1, 2} {0, 4, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c28467 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 7} → False := by
  intro a311 a1 a40 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {1, 2} {0, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c28468 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {1, 2, 4} → ¬ T {1, 2, 6} → ¬ T {1, 2, 7} → False := by
  intro a311 n38 n40 n41
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {1, 2} {4, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) ht)

theorem c28499 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 2, 4} → T {2, 4, 6} → T {2, 4, 7} → False := by
  intro a311 a10 a72 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {2, 4} {0, 6, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) a73)

theorem c28502 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 2, 6} → ¬ T {1, 2, 6} → ¬ T {2, 4, 6} → False := by
  intro a311 n12 n40 n72
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {2, 6} {0, 1, 4} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)

theorem c28504 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 2, 6} → ¬ T {1, 2, 6} → ¬ T {2, 6, 7} → False := by
  intro a311 n12 n40 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {2, 6} {0, 1, 7} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases003
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases003.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c226 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → False := by
  intro a169 n127 n154 n159 n163 n166 n168
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 8, 9} {0, 2, 9} a169 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n127 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n154 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n159 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 9} = {0, 2, 4, 9} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 9} = {0, 2, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c227 (h : TenSystem T Q) :
    T {0, 3, 4} → ¬ Q {0, 1, 3, 4} → ¬ Q {0, 2, 3, 4} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 3, 4, 9} → False := by
  intro a16 n128 n149 n170 n171 n172 n173 n174
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 3, 4} a16
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n128 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact n149 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n170 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 4} = {0, 3, 4, 5} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 4} = {0, 3, 4, 6} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 4} = {0, 3, 4, 7} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 4} = {0, 3, 4, 8} by decide)) hS)
  · exact n174 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 4} = {0, 3, 4, 9} by decide)) hS)

theorem c228 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → ¬ T {0, 3, 4} → False := by
  intro a128 n16
  exact n16 (h.down {0, 1, 3, 4} {0, 3, 4} a128 (by decide) (by decide))

theorem c231 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ Q {0, 1, 3, 4} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 3, 4, 9} → False := by
  intro a149 n128 n170 n171 n172 n173 n174
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 4} {0, 3, 4} a149 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n128 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n170 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 4} = {0, 3, 4, 5} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 4} = {0, 3, 4, 6} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 4} = {0, 3, 4, 7} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 4} = {0, 3, 4, 8} by decide)) hS)
  · exact n174 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 4} = {0, 3, 4, 9} by decide)) hS)

theorem c236 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ T {0, 3, 4} → False := by
  intro a172 n16
  exact n16 (h.down {0, 3, 4, 7} {0, 3, 4} a172 (by decide) (by decide))

theorem c241 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ Q {0, 1, 3, 4} → ¬ Q {0, 2, 3, 4} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 4, 8} → False := by
  intro a174 n128 n149 n170 n171 n172 n173
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 4, 9} {0, 3, 4} a174 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n128 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact n149 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n170 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 4} = {0, 3, 4, 5} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 4} = {0, 3, 4, 6} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 4} = {0, 3, 4, 7} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 4} = {0, 3, 4, 8} by decide)) hS)
  · exact hne (by decide)

theorem c253 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {0, 3, 5} → False := by
  intro a177 n17
  exact n17 (h.down {0, 3, 5, 8} {0, 3, 5} a177 (by decide) (by decide))

theorem c254 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ Q {0, 1, 3, 5} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 3, 5, 9} → False := by
  intro a177 n129 n150 n170 n175 n176 n178
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 5, 8} {0, 3, 5} a177 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n129 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 5} = {0, 1, 3, 5} by decide)) hS)
  · exact n150 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 5} = {0, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n170 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 5} = {0, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n175 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 5} = {0, 3, 5, 6} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 5} = {0, 3, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n178 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 5} = {0, 3, 5, 9} by decide)) hS)

theorem c257 (h : TenSystem T Q) :
    T {0, 3, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 2, 3, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 3, 6, 9} → False := by
  intro a18 n130 n151 n171 n175 n179 n180 n181
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 3, 6} a18
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n130 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact n151 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 6} = {0, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n171 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n175 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n179 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 6} = {0, 3, 6, 7} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 6} = {0, 3, 6, 8} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 6} = {0, 3, 6, 9} by decide)) hS)

theorem c258 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {0, 3, 6} → False := by
  intro a130 n18
  exact n18 (h.down {0, 1, 3, 6} {0, 3, 6} a130 (by decide) (by decide))

theorem c263 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 2, 3, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 3, 6, 9} → False := by
  intro a171 n130 n151 n175 n179 n180 n181
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 4, 6} {0, 3, 6} a171 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n130 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact n151 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 6} = {0, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n175 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n179 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 6} = {0, 3, 6, 7} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 6} = {0, 3, 6, 8} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 6} = {0, 3, 6, 9} by decide)) hS)

theorem c264 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → ¬ T {0, 3, 6} → False := by
  intro a175 n18
  exact n18 (h.down {0, 3, 5, 6} {0, 3, 6} a175 (by decide) (by decide))

theorem c266 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {0, 3, 6} → False := by
  intro a179 n18
  exact n18 (h.down {0, 3, 6, 7} {0, 3, 6} a179 (by decide) (by decide))

theorem c268 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → ¬ T {0, 3, 6} → False := by
  intro a180 n18
  exact n18 (h.down {0, 3, 6, 8} {0, 3, 6} a180 (by decide) (by decide))

theorem c271 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ Q {0, 1, 3, 6} → ¬ Q {0, 2, 3, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 6, 8} → False := by
  intro a181 n130 n151 n171 n175 n179 n180
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 6, 9} {0, 3, 6} a181 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n130 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact n151 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 6} = {0, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n171 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n175 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n179 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 6} = {0, 3, 6, 7} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 6} = {0, 3, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c272 (h : TenSystem T Q) :
    T {0, 3, 7} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 7, 9} → False := by
  intro a19 n131 n152 n172 n176 n179 n182 n183
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 3, 7} a19
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n131 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact n152 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n172 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n182 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 7} = {0, 3, 7, 8} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 7} = {0, 3, 7, 9} by decide)) hS)

theorem c276 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 7, 9} → False := by
  intro a152 n131 n172 n176 n179 n182 n183
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 7} {0, 3, 7} a152 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n131 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n172 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n182 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 7} = {0, 3, 7, 8} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 7} = {0, 3, 7, 9} by decide)) hS)

theorem c279 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → ¬ T {0, 3, 7} → False := by
  intro a176 n19
  exact n19 (h.down {0, 3, 5, 7} {0, 3, 7} a176 (by decide) (by decide))

theorem c281 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {0, 3, 7} → False := by
  intro a179 n19
  exact n19 (h.down {0, 3, 6, 7} {0, 3, 7} a179 (by decide) (by decide))

theorem c282 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 7, 9} → False := by
  intro a179 n131 n152 n172 n176 n182 n183
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 6, 7} {0, 3, 7} a179 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n131 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact n152 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n172 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n182 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 7} = {0, 3, 7, 8} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 7} = {0, 3, 7, 9} by decide)) hS)

theorem c283 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → ¬ T {0, 3, 7} → False := by
  intro a182 n19
  exact n19 (h.down {0, 3, 7, 8} {0, 3, 7} a182 (by decide) (by decide))

theorem c284 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 7, 9} → False := by
  intro a182 n131 n152 n172 n176 n179 n183
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 7, 8} {0, 3, 7} a182 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n131 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact n152 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n172 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n183 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 7} = {0, 3, 7, 9} by decide)) hS)

theorem c285 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {0, 3, 7} → False := by
  intro a183 n19
  exact n19 (h.down {0, 3, 7, 9} {0, 3, 7} a183 (by decide) (by decide))

theorem c286 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ Q {0, 1, 3, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 3, 7, 8} → False := by
  intro a183 n131 n152 n172 n176 n179 n182
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 7, 9} {0, 3, 7} a183 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n131 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact n152 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n172 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n182 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 7} = {0, 3, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c287 (h : TenSystem T Q) :
    T {0, 3, 8} → ¬ Q {0, 1, 3, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 8, 9} → False := by
  intro a20 n132 n153 n173 n177 n180 n182 n184
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 3, 8} a20
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n132 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 8} = {0, 1, 3, 8} by decide)) hS)
  · exact n153 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n173 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n182 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n184 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 8} = {0, 3, 8, 9} by decide)) hS)

theorem c291 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ Q {0, 1, 3, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 8, 9} → False := by
  intro a153 n132 n173 n177 n180 n182 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 8} {0, 3, 8} a153 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n132 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 8} = {0, 1, 3, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n173 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n182 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n184 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 8} = {0, 3, 8, 9} by decide)) hS)

theorem c292 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → ¬ T {0, 3, 8} → False := by
  intro a173 n20
  exact n20 (h.down {0, 3, 4, 8} {0, 3, 8} a173 (by decide) (by decide))

theorem c293 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → ¬ Q {0, 1, 3, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 8, 9} → False := by
  intro a173 n132 n153 n177 n180 n182 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 4, 8} {0, 3, 8} a173 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n132 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 8} = {0, 1, 3, 8} by decide)) hS)
  · exact n153 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n177 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n182 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n184 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 8} = {0, 3, 8, 9} by decide)) hS)

theorem c294 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {0, 3, 8} → False := by
  intro a177 n20
  exact n20 (h.down {0, 3, 5, 8} {0, 3, 8} a177 (by decide) (by decide))

theorem c295 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ Q {0, 1, 3, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {0, 3, 8, 9} → False := by
  intro a177 n132 n153 n173 n180 n182 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 5, 8} {0, 3, 8} a177 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n132 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 8} = {0, 1, 3, 8} by decide)) hS)
  · exact n153 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n173 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n180 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n182 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n184 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 3, 8} = {0, 3, 8, 9} by decide)) hS)

theorem c296 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → ¬ T {0, 3, 8} → False := by
  intro a180 n20
  exact n20 (h.down {0, 3, 6, 8} {0, 3, 8} a180 (by decide) (by decide))

theorem c298 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → ¬ T {0, 3, 8} → False := by
  intro a182 n20
  exact n20 (h.down {0, 3, 7, 8} {0, 3, 8} a182 (by decide) (by decide))

theorem c300 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {0, 3, 8} → False := by
  intro a184 n20
  exact n20 (h.down {0, 3, 8, 9} {0, 3, 8} a184 (by decide) (by decide))

theorem c302 (h : TenSystem T Q) :
    T {0, 3, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 3, 8, 9} → False := by
  intro a21 n133 n154 n174 n178 n181 n183 n184
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 3, 9} a21
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n133 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact n154 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n174 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n178 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n184 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c303 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {0, 3, 9} → False := by
  intro a133 n21
  exact n21 (h.down {0, 1, 3, 9} {0, 3, 9} a133 (by decide) (by decide))

theorem c305 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {0, 3, 9} → False := by
  intro a154 n21
  exact n21 (h.down {0, 2, 3, 9} {0, 3, 9} a154 (by decide) (by decide))

theorem c306 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 3, 8, 9} → False := by
  intro a154 n133 n174 n178 n181 n183 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 9} {0, 3, 9} a154 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n133 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n174 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n178 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n184 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c307 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {0, 3, 9} → False := by
  intro a174 n21
  exact n21 (h.down {0, 3, 4, 9} {0, 3, 9} a174 (by decide) (by decide))

theorem c308 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 3, 8, 9} → False := by
  intro a174 n133 n154 n178 n181 n183 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 4, 9} {0, 3, 9} a174 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n133 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact n154 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n178 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n183 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n184 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases012
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases012.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c993 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ T {2, 3, 6} → False := by
  intro a151 n67
  exact n67 (h.down {0, 2, 3, 6} {2, 3, 6} a151 (by decide) (by decide))

theorem c995 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {2, 3, 6} → False := by
  intro a207 n67
  exact n67 (h.down {1, 2, 3, 6} {2, 3, 6} a207 (by decide) (by decide))

theorem c996 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ Q {0, 2, 3, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 3, 6, 7} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 3, 6, 9} → False := by
  intro a207 n151 n262 n266 n270 n271 n272
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 3, 6} {2, 3, 6} a207 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n151 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 6} = {0, 2, 3, 6} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n262 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact n266 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n270 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 6} = {2, 3, 6, 7} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 6} = {2, 3, 6, 8} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 6} = {2, 3, 6, 9} by decide)) hS)

theorem c997 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ T {2, 3, 6} → False := by
  intro a262 n67
  exact n67 (h.down {2, 3, 4, 6} {2, 3, 6} a262 (by decide) (by decide))

theorem c999 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → ¬ T {2, 3, 6} → False := by
  intro a266 n67
  exact n67 (h.down {2, 3, 5, 6} {2, 3, 6} a266 (by decide) (by decide))

theorem c1001 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {2, 3, 6} → False := by
  intro a270 n67
  exact n67 (h.down {2, 3, 6, 7} {2, 3, 6} a270 (by decide) (by decide))

theorem c1006 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → ¬ Q {0, 2, 3, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 3, 6, 7} → ¬ Q {2, 3, 6, 8} → False := by
  intro a272 n151 n207 n262 n266 n270 n271
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 6, 9} {2, 3, 6} a272 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n151 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 6} = {0, 2, 3, 6} by decide)) hS)
  · exact n207 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n262 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact n266 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n270 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 6} = {2, 3, 6, 7} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 6} = {2, 3, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c1008 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ T {2, 3, 7} → False := by
  intro a152 n68
  exact n68 (h.down {0, 2, 3, 7} {2, 3, 7} a152 (by decide) (by decide))

theorem c1010 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {2, 3, 7} → False := by
  intro a208 n68
  exact n68 (h.down {1, 2, 3, 7} {2, 3, 7} a208 (by decide) (by decide))

theorem c1012 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → ¬ T {2, 3, 7} → False := by
  intro a263 n68
  exact n68 (h.down {2, 3, 4, 7} {2, 3, 7} a263 (by decide) (by decide))

theorem c1016 (h : TenSystem T Q) :
    Q {2, 3, 6, 7} → ¬ T {2, 3, 7} → False := by
  intro a270 n68
  exact n68 (h.down {2, 3, 6, 7} {2, 3, 7} a270 (by decide) (by decide))

theorem c1020 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ T {2, 3, 7} → False := by
  intro a274 n68
  exact n68 (h.down {2, 3, 7, 9} {2, 3, 7} a274 (by decide) (by decide))

theorem c1022 (h : TenSystem T Q) :
    T {2, 3, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {1, 2, 3, 8} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 3, 7, 8} → ¬ Q {2, 3, 8, 9} → False := by
  intro a69 n153 n209 n264 n268 n271 n273 n275
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 3, 8} a69
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n153 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n209 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 8} = {1, 2, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n264 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 8} = {2, 3, 4, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact n273 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 8} = {2, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n275 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 8} = {2, 3, 8, 9} by decide)) hS)

theorem c1025 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {2, 3, 8} → False := by
  intro a209 n69
  exact n69 (h.down {1, 2, 3, 8} {2, 3, 8} a209 (by decide) (by decide))

theorem c1029 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {2, 3, 8} → False := by
  intro a268 n69
  exact n69 (h.down {2, 3, 5, 8} {2, 3, 8} a268 (by decide) (by decide))

theorem c1030 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {1, 2, 3, 8} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 3, 7, 8} → ¬ Q {2, 3, 8, 9} → False := by
  intro a268 n153 n209 n264 n271 n273 n275
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 5, 8} {2, 3, 8} a268 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n153 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n209 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 8} = {1, 2, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n264 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 8} = {2, 3, 4, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n271 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact n273 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 8} = {2, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n275 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 8} = {2, 3, 8, 9} by decide)) hS)

theorem c1035 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {2, 3, 8} → False := by
  intro a275 n69
  exact n69 (h.down {2, 3, 8, 9} {2, 3, 8} a275 (by decide) (by decide))

theorem c1037 (h : TenSystem T Q) :
    T {2, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {2, 3, 8, 9} → False := by
  intro a70 n154 n210 n265 n269 n272 n274 n275
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 3, 9} a70
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n154 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n210 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n265 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1038 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {2, 3, 9} → False := by
  intro a154 n70
  exact n70 (h.down {0, 2, 3, 9} {2, 3, 9} a154 (by decide) (by decide))

theorem c1040 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {2, 3, 9} → False := by
  intro a210 n70
  exact n70 (h.down {1, 2, 3, 9} {2, 3, 9} a210 (by decide) (by decide))

theorem c1042 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {2, 3, 9} → False := by
  intro a265 n70
  exact n70 (h.down {2, 3, 4, 9} {2, 3, 9} a265 (by decide) (by decide))

theorem c1043 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {2, 3, 8, 9} → False := by
  intro a265 n154 n210 n269 n272 n274 n275
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 9} {2, 3, 9} a265 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n154 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n210 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n269 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1044 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {2, 3, 9} → False := by
  intro a269 n70
  exact n70 (h.down {2, 3, 5, 9} {2, 3, 9} a269 (by decide) (by decide))

theorem c1047 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {2, 3, 8, 9} → False := by
  intro a272 n154 n210 n265 n269 n274 n275
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 6, 9} {2, 3, 9} a272 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n154 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n210 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n265 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n274 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1049 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {2, 3, 8, 9} → False := by
  intro a274 n154 n210 n265 n269 n272 n275
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 7, 9} {2, 3, 9} a274 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n154 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n210 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n265 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n275 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1050 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {2, 3, 9} → False := by
  intro a275 n70
  exact n70 (h.down {2, 3, 8, 9} {2, 3, 9} a275 (by decide) (by decide))

theorem c1053 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → ¬ T {2, 4, 5} → False := by
  intro a155 n71
  exact n71 (h.down {0, 2, 4, 5} {2, 4, 5} a155 (by decide) (by decide))

theorem c1059 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {2, 4, 5} → False := by
  intro a276 n71
  exact n71 (h.down {2, 4, 5, 6} {2, 4, 5} a276 (by decide) (by decide))

theorem c1063 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → ¬ T {2, 4, 5} → False := by
  intro a278 n71
  exact n71 (h.down {2, 4, 5, 8} {2, 4, 5} a278 (by decide) (by decide))

theorem c1067 (h : TenSystem T Q) :
    T {2, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {2, 4, 6, 7} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 4, 6, 9} → False := by
  intro a72 n156 n212 n262 n276 n280 n281 n282
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 4, 6} a72
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n156 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n262 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n276 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n280 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 4, 6} = {2, 4, 6, 7} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 6} = {2, 4, 6, 8} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 4, 6} = {2, 4, 6, 9} by decide)) hS)

theorem c1073 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {2, 4, 6, 7} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 4, 6, 9} → False := by
  intro a262 n156 n212 n276 n280 n281 n282
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 6} {2, 4, 6} a262 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n156 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n276 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n280 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 4, 6} = {2, 4, 6, 7} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 6} = {2, 4, 6, 8} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 4, 6} = {2, 4, 6, 9} by decide)) hS)

theorem c1076 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {2, 4, 6} → False := by
  intro a280 n72
  exact n72 (h.down {2, 4, 6, 7} {2, 4, 6} a280 (by decide) (by decide))

theorem c1077 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ Q {0, 2, 4, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 4, 6, 9} → False := by
  intro a280 n156 n212 n262 n276 n281 n282
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 6, 7} {2, 4, 6} a280 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n156 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n262 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n276 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n281 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 6} = {2, 4, 6, 8} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 4, 6} = {2, 4, 6, 9} by decide)) hS)

theorem c1078 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {2, 4, 6} → False := by
  intro a281 n72
  exact n72 (h.down {2, 4, 6, 8} {2, 4, 6} a281 (by decide) (by decide))

theorem c1082 (h : TenSystem T Q) :
    T {2, 4, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {1, 2, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 4, 5, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {2, 4, 7, 8} → ¬ Q {2, 4, 7, 9} → False := by
  intro a73 n157 n213 n263 n277 n280 n283 n284
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 4, 7} a73
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n157 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n213 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 7} = {1, 2, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n263 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n277 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 7} = {2, 4, 5, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 4, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n283 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 7} = {2, 4, 7, 8} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 4, 7} = {2, 4, 7, 9} by decide)) hS)

theorem c1091 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {2, 4, 7} → False := by
  intro a280 n73
  exact n73 (h.down {2, 4, 6, 7} {2, 4, 7} a280 (by decide) (by decide))

theorem c1092 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {1, 2, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 4, 5, 7} → ¬ Q {2, 4, 7, 8} → ¬ Q {2, 4, 7, 9} → False := by
  intro a280 n157 n213 n263 n277 n283 n284
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 6, 7} {2, 4, 7} a280 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n157 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n213 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 7} = {1, 2, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n263 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n277 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 7} = {2, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n283 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 7} = {2, 4, 7, 8} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 4, 7} = {2, 4, 7, 9} by decide)) hS)

theorem c1095 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {2, 4, 7} → False := by
  intro a284 n73
  exact n73 (h.down {2, 4, 7, 9} {2, 4, 7} a284 (by decide) (by decide))

theorem c1096 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ Q {0, 2, 4, 7} → ¬ Q {1, 2, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 4, 5, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {2, 4, 7, 8} → False := by
  intro a284 n157 n213 n263 n277 n280 n283
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 7, 9} {2, 4, 7} a284 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n157 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n213 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 7} = {1, 2, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n263 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n277 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 7} = {2, 4, 5, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 4, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n283 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 7} = {2, 4, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c1097 (h : TenSystem T Q) :
    T {2, 4, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {1, 2, 4, 8} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 4, 7, 8} → ¬ Q {2, 4, 8, 9} → False := by
  intro a74 n158 n214 n264 n278 n281 n283 n285
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 4, 8} a74
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n158 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n214 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 8} = {1, 2, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n264 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 8} = {2, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n278 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 4, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n283 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 4, 8} = {2, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n285 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 4, 8} = {2, 4, 8, 9} by decide)) hS)

theorem c1111 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → ¬ Q {0, 2, 4, 8} → ¬ Q {1, 2, 4, 8} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 4, 7, 8} → False := by
  intro a285 n158 n214 n264 n278 n281 n283
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 8, 9} {2, 4, 8} a285 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n158 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n214 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 8} = {1, 2, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n264 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 8} = {2, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n278 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 4, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n283 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 4, 8} = {2, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c1112 (h : TenSystem T Q) :
    T {2, 4, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {2, 4, 8, 9} → False := by
  intro a75 n159 n215 n265 n279 n282 n284 n285
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 4, 9} a75
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n159 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 4, 9} = {0, 2, 4, 9} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 4, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n265 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 4, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n279 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 4, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 4, 9} = {2, 4, 6, 9} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 4, 9} = {2, 4, 7, 9} by decide)) hS)
  · exact n285 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 4, 9} = {2, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1113 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {2, 4, 9} → False := by
  intro a159 n75
  exact n75 (h.down {0, 2, 4, 9} {2, 4, 9} a159 (by decide) (by decide))

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases020
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases020.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1732 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a291 n116
  exact n116 (h.down {2, 5, 8, 9} {5, 8, 9} a291 (by decide) (by decide))

theorem c1733 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a291 n200 n256 n311 n321 n328 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 8, 9} {5, 8, 9} a291 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n200 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 8, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n321 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1734 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a311 n116
  exact n116 (h.down {3, 5, 8, 9} {5, 8, 9} a311 (by decide) (by decide))

theorem c1735 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a311 n200 n256 n291 n321 n328 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 8, 9} {5, 8, 9} a311 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n200 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 8, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact n291 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 8, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1742 (h : TenSystem T Q) :
    T {6, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {1, 6, 7, 8} → ¬ Q {2, 6, 7, 8} → ¬ Q {3, 6, 7, 8} → ¬ Q {4, 6, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {6, 7, 8, 9} → False := by
  intro a117 n201 n257 n292 n312 n322 n326 n330
  obtain ⟨S, hS, hUS⟩ := h.pure {6, 7, 8} a117
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n201 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 7, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact n257 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 7, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact n292 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 7, 8} = {2, 6, 7, 8} by decide)) hS)
  · exact n312 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 7, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact n322 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 7, 8} = {4, 6, 7, 8} by decide)) hS)
  · exact n326 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (9 : Labels) {6, 7, 8} = {6, 7, 8, 9} by decide)) hS)

theorem c1743 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → ¬ T {6, 7, 8} → False := by
  intro a201 n117
  exact n117 (h.down {0, 6, 7, 8} {6, 7, 8} a201 (by decide) (by decide))

theorem c1747 (h : TenSystem T Q) :
    Q {2, 6, 7, 8} → ¬ T {6, 7, 8} → False := by
  intro a292 n117
  exact n117 (h.down {2, 6, 7, 8} {6, 7, 8} a292 (by decide) (by decide))

theorem c1749 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {6, 7, 8} → False := by
  intro a312 n117
  exact n117 (h.down {3, 6, 7, 8} {6, 7, 8} a312 (by decide) (by decide))

theorem c1750 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {1, 6, 7, 8} → ¬ Q {2, 6, 7, 8} → ¬ Q {4, 6, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {6, 7, 8, 9} → False := by
  intro a312 n201 n257 n292 n322 n326 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 8} {6, 7, 8} a312 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n201 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 7, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact n257 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 7, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact n292 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 7, 8} = {2, 6, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 7, 8} = {4, 6, 7, 8} by decide)) hS)
  · exact n326 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (9 : Labels) {6, 7, 8} = {6, 7, 8, 9} by decide)) hS)

theorem c1757 (h : TenSystem T Q) :
    T {6, 7, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {2, 6, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a118 n202 n258 n293 n313 n323 n327 n330
  obtain ⟨S, hS, hUS⟩ := h.pure {6, 7, 9} a118
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n202 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 7, 9} = {0, 6, 7, 9} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact n293 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 7, 9} = {2, 6, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n327 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 7, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (8 : Labels) {6, 7, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1758 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ T {6, 7, 9} → False := by
  intro a202 n118
  exact n118 (h.down {0, 6, 7, 9} {6, 7, 9} a202 (by decide) (by decide))

theorem c1759 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {2, 6, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a202 n258 n293 n313 n323 n327 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 6, 7, 9} {6, 7, 9} a202 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n258 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact n293 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 7, 9} = {2, 6, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n327 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 7, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (8 : Labels) {6, 7, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1760 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {6, 7, 9} → False := by
  intro a258 n118
  exact n118 (h.down {1, 6, 7, 9} {6, 7, 9} a258 (by decide) (by decide))

theorem c1761 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {2, 6, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a258 n202 n293 n313 n323 n327 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 7, 9} {6, 7, 9} a258 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n202 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 7, 9} = {0, 6, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n293 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 7, 9} = {2, 6, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n327 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 7, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (8 : Labels) {6, 7, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1763 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → ¬ Q {0, 6, 7, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a293 n202 n258 n313 n323 n327 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 6, 7, 9} {6, 7, 9} a293 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n202 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 7, 9} = {0, 6, 7, 9} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n327 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 7, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (8 : Labels) {6, 7, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1764 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {6, 7, 9} → False := by
  intro a313 n118
  exact n118 (h.down {3, 6, 7, 9} {6, 7, 9} a313 (by decide) (by decide))

theorem c1772 (h : TenSystem T Q) :
    T {6, 8, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a119 n203 n259 n294 n314 n324 n328 n330
  obtain ⟨S, hS, hUS⟩ := h.pure {6, 8, 9} a119
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n203 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 8, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact n294 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 8, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (7 : Labels) {6, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1774 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a203 n259 n294 n314 n324 n328 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 6, 8, 9} {6, 8, 9} a203 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n259 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact n294 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 8, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (7 : Labels) {6, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1775 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {6, 8, 9} → False := by
  intro a259 n119
  exact n119 (h.down {1, 6, 8, 9} {6, 8, 9} a259 (by decide) (by decide))

theorem c1776 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a259 n203 n294 n314 n324 n328 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 8, 9} {6, 8, 9} a259 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n203 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 8, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n294 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 8, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (7 : Labels) {6, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1778 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a294 n203 n259 n314 n324 n328 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 6, 8, 9} {6, 8, 9} a294 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n203 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 8, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (3 : Labels) {6, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (7 : Labels) {6, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1779 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {6, 8, 9} → False := by
  intro a314 n119
  exact n119 (h.down {3, 6, 8, 9} {6, 8, 9} a314 (by decide) (by decide))

theorem c1780 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ Q {0, 6, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a314 n203 n259 n294 n324 n328 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 8, 9} {6, 8, 9} a314 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {6, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n203 (Eq.mp (congrArg Q (show insert (0 : Labels) {6, 8, 9} = {0, 6, 8, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (1 : Labels) {6, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact n294 (Eq.mp (congrArg Q (show insert (2 : Labels) {6, 8, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n324 (Eq.mp (congrArg Q (show insert (4 : Labels) {6, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (5 : Labels) {6, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n330 (Eq.mp (congrArg Q (show insert (7 : Labels) {6, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1787 (h : TenSystem T Q) :
    T {7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {1, 7, 8, 9} → ¬ Q {2, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → ¬ Q {4, 7, 8, 9} → ¬ Q {5, 7, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a120 n204 n260 n295 n315 n325 n329 n330
  obtain ⟨S, hS, hUS⟩ := h.pure {7, 8, 9} a120
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {7, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n204 (Eq.mp (congrArg Q (show insert (0 : Labels) {7, 8, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact n260 (Eq.mp (congrArg Q (show insert (1 : Labels) {7, 8, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact n295 (Eq.mp (congrArg Q (show insert (2 : Labels) {7, 8, 9} = {2, 7, 8, 9} by decide)) hS)
  · exact n315 (Eq.mp (congrArg Q (show insert (3 : Labels) {7, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact n325 (Eq.mp (congrArg Q (show insert (4 : Labels) {7, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (5 : Labels) {7, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact n330 (Eq.mp (congrArg Q (show insert (6 : Labels) {7, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1788 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a204 n120
  exact n120 (h.down {0, 7, 8, 9} {7, 8, 9} a204 (by decide) (by decide))

theorem c1790 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a260 n120
  exact n120 (h.down {1, 7, 8, 9} {7, 8, 9} a260 (by decide) (by decide))

theorem c1791 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {2, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → ¬ Q {4, 7, 8, 9} → ¬ Q {5, 7, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a260 n204 n295 n315 n325 n329 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 7, 8, 9} {7, 8, 9} a260 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {7, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n204 (Eq.mp (congrArg Q (show insert (0 : Labels) {7, 8, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n295 (Eq.mp (congrArg Q (show insert (2 : Labels) {7, 8, 9} = {2, 7, 8, 9} by decide)) hS)
  · exact n315 (Eq.mp (congrArg Q (show insert (3 : Labels) {7, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact n325 (Eq.mp (congrArg Q (show insert (4 : Labels) {7, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (5 : Labels) {7, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact n330 (Eq.mp (congrArg Q (show insert (6 : Labels) {7, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1792 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a295 n120
  exact n120 (h.down {2, 7, 8, 9} {7, 8, 9} a295 (by decide) (by decide))

theorem c1793 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {1, 7, 8, 9} → ¬ Q {3, 7, 8, 9} → ¬ Q {4, 7, 8, 9} → ¬ Q {5, 7, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a295 n204 n260 n315 n325 n329 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 7, 8, 9} {7, 8, 9} a295 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {7, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n204 (Eq.mp (congrArg Q (show insert (0 : Labels) {7, 8, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact n260 (Eq.mp (congrArg Q (show insert (1 : Labels) {7, 8, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (3 : Labels) {7, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact n325 (Eq.mp (congrArg Q (show insert (4 : Labels) {7, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (5 : Labels) {7, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact n330 (Eq.mp (congrArg Q (show insert (6 : Labels) {7, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1794 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a315 n120
  exact n120 (h.down {3, 7, 8, 9} {7, 8, 9} a315 (by decide) (by decide))

theorem c1795 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ Q {0, 7, 8, 9} → ¬ Q {1, 7, 8, 9} → ¬ Q {2, 7, 8, 9} → ¬ Q {4, 7, 8, 9} → ¬ Q {5, 7, 8, 9} → ¬ Q {6, 7, 8, 9} → False := by
  intro a315 n204 n260 n295 n325 n329 n330
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 7, 8, 9} {7, 8, 9} a315 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {7, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n204 (Eq.mp (congrArg Q (show insert (0 : Labels) {7, 8, 9} = {0, 7, 8, 9} by decide)) hS)
  · exact n260 (Eq.mp (congrArg Q (show insert (1 : Labels) {7, 8, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact n295 (Eq.mp (congrArg Q (show insert (2 : Labels) {7, 8, 9} = {2, 7, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n325 (Eq.mp (congrArg Q (show insert (4 : Labels) {7, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (5 : Labels) {7, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact n330 (Eq.mp (congrArg Q (show insert (6 : Labels) {7, 8, 9} = {6, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1802 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {7, 8, 9} → False := by
  intro a121 n101 n120
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 6} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n101 (hc.mpr n120)

theorem c1803 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {7, 8, 9} → False := by
  intro a121 a101 a120
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 6} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a101 a120

theorem c1804 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {6, 8, 9} → False := by
  intro a121 n102 n119
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 7} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n102 (hc.mpr n119)

theorem c1805 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 7} → T {6, 8, 9} → False := by
  intro a121 a102 a119
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 7} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a102 a119

theorem c1806 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {6, 7, 9} → False := by
  intro a121 n103 n118
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 8} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n103 (hc.mpr n118)

theorem c1807 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {6, 7, 9} → False := by
  intro a121 a103 a118
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 8} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a103 a118

theorem c1808 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 9} → ¬ T {6, 7, 8} → False := by
  intro a121 n104 n117
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n104 (hc.mpr n117)

theorem c1809 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 9} → T {6, 7, 8} → False := by
  intro a121 a104 a117
  have hc := h.complementary {0, 1, 2, 3} {4, 5, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 5, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a104 a117

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases023
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases023.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1915 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 9} → T {6, 7, 9} → T {6, 8, 9} → False := by
  intro a121 a107 a118 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 9} {4, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c1916 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 6, 9} → ¬ T {6, 7, 9} → ¬ T {6, 8, 9} → False := by
  intro a121 n113 n118 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 9} {5, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n113 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) ht)

theorem c1917 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 6, 9} → T {6, 7, 9} → T {6, 8, 9} → False := by
  intro a121 a113 a118 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 9} {5, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c1919 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 7, 8} → T {5, 7, 8} → T {6, 7, 8} → False := by
  intro a121 a108 a114 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {7, 8} {4, 5, 6} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 8} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) a114)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) a117)

theorem c1920 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 7, 8} → ¬ T {5, 7, 8} → ¬ T {7, 8, 9} → False := by
  intro a121 n108 n114 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {7, 8} {4, 5, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n108 (Eq.mp (congrArg T (show insert (4 : Labels) {7, 8} = {4, 7, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) ht)

theorem c1922 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 7, 8} → ¬ T {6, 7, 8} → ¬ T {7, 8, 9} → False := by
  intro a121 n108 n117 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {7, 8} {4, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n108 (Eq.mp (congrArg T (show insert (4 : Labels) {7, 8} = {4, 7, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) ht)

theorem c1923 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 7, 8} → T {6, 7, 8} → T {7, 8, 9} → False := by
  intro a121 a108 a117 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {7, 8} {4, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 8} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) a120)

theorem c1924 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 7, 8} → ¬ T {6, 7, 8} → ¬ T {7, 8, 9} → False := by
  intro a121 n114 n117 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {7, 8} {5, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n114 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) ht)

theorem c1925 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 7, 8} → T {6, 7, 8} → T {7, 8, 9} → False := by
  intro a121 a114 a117 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {7, 8} {5, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) a114)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) a120)

theorem c1926 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 7, 9} → ¬ T {5, 7, 9} → ¬ T {6, 7, 9} → False := by
  intro a121 n109 n115 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {7, 9} {4, 5, 6} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n109 (Eq.mp (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) ht)

theorem c1927 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 7, 9} → T {5, 7, 9} → T {6, 7, 9} → False := by
  intro a121 a109 a115 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {7, 9} {4, 5, 6} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) a115)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c1930 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 7, 9} → ¬ T {6, 7, 9} → ¬ T {7, 8, 9} → False := by
  intro a121 n109 n118 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {7, 9} {4, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n109 (Eq.mp (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) ht)

theorem c1931 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 7, 9} → T {6, 7, 9} → T {7, 8, 9} → False := by
  intro a121 a109 a118 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {7, 9} {4, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) a120)

theorem c1932 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 7, 9} → ¬ T {6, 7, 9} → ¬ T {7, 8, 9} → False := by
  intro a121 n115 n118 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {7, 9} {5, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n115 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) ht)

theorem c1934 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 8, 9} → ¬ T {5, 8, 9} → ¬ T {6, 8, 9} → False := by
  intro a121 n110 n116 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {8, 9} {4, 5, 6} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n110 (Eq.mp (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)

theorem c1935 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a121 a110 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {8, 9} {4, 5, 6} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c1937 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 8, 9} → T {5, 8, 9} → T {7, 8, 9} → False := by
  intro a121 a110 a116 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {8, 9} {4, 5, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c1938 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 8, 9} → ¬ T {6, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a121 n110 n119 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {8, 9} {4, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n110 (Eq.mp (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) ht)

theorem c1939 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 8, 9} → T {6, 8, 9} → T {7, 8, 9} → False := by
  intro a121 a110 a119 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {8, 9} {4, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c1940 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 8, 9} → ¬ T {6, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a121 n116 n119 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {8, 9} {5, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) ht)

theorem c1941 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 8, 9} → T {6, 8, 9} → T {7, 8, 9} → False := by
  intro a121 a116 a119 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {8, 9} {5, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c1943 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 5, 6} → T {7, 8, 9} → False := by
  intro a122 a91 a120
  have hc := h.complementary {0, 1, 2, 4} {3, 5, 6} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 5, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a91 a120

theorem c1946 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {3, 5, 8} → ¬ T {6, 7, 9} → False := by
  intro a122 n93 n118
  have hc := h.complementary {0, 1, 2, 4} {3, 5, 8} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n93 (hc.mpr n118)

theorem c1947 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 5, 8} → T {6, 7, 9} → False := by
  intro a122 a93 a118
  have hc := h.complementary {0, 1, 2, 4} {3, 5, 8} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a93 a118

theorem c1949 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 5, 9} → T {6, 7, 8} → False := by
  intro a122 a94 a117
  have hc := h.complementary {0, 1, 2, 4} {3, 5, 9} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 5, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a94 a117

theorem c1950 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {3, 6, 7} → ¬ T {5, 8, 9} → False := by
  intro a122 n95 n116
  have hc := h.complementary {0, 1, 2, 4} {3, 6, 7} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n95 (hc.mpr n116)

theorem c1951 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 6, 7} → T {5, 8, 9} → False := by
  intro a122 a95 a116
  have hc := h.complementary {0, 1, 2, 4} {3, 6, 7} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a95 a116

theorem c1953 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 6, 8} → T {5, 7, 9} → False := by
  intro a122 a96 a115
  have hc := h.complementary {0, 1, 2, 4} {3, 6, 8} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 6, 8} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a96 a115

theorem c1955 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 6, 9} → T {5, 7, 8} → False := by
  intro a122 a97 a114
  have hc := h.complementary {0, 1, 2, 4} {3, 6, 9} a122 (by decide) (by decide)
  have he : ( {0, 1, 2, 4} : Finset Labels)ᶜ \ {3, 6, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a97 a114

theorem c1967 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 5, 6} → T {3, 5, 8} → T {3, 5, 9} → False := by
  intro a122 a91 a93 a94
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 4} {3, 5} {6, 8, 9} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 5} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 5} = {3, 5, 9} by decide)) a94)

theorem c1971 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 5, 6} → T {3, 6, 7} → T {3, 6, 8} → False := by
  intro a122 a91 a95 a96
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 4} {3, 6} {5, 7, 8} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 6} = {3, 6, 8} by decide)) a96)

theorem c1981 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 5, 7} → T {3, 6, 7} → T {3, 7, 9} → False := by
  intro a122 a92 a95 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 4} {3, 7} {5, 6, 9} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 7} = {3, 5, 7} by decide)) a92)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) a99)

theorem c2001 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → T {3, 6, 9} → T {3, 7, 9} → T {3, 8, 9} → False := by
  intro a122 a97 a99 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 4} {3, 9} {6, 7, 8} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

theorem c2002 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {3, 5, 6} → ¬ T {5, 6, 7} → ¬ T {5, 6, 8} → False := by
  intro a122 n91 n111 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 4} {5, 6} {3, 7, 8} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n91 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c2020 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a122 n93 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 4} {5, 8} {3, 6, 9} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c2034 (h : TenSystem T Q) :
    Q {0, 1, 2, 4} → ¬ T {3, 6, 7} → ¬ T {5, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a122 n95 n111 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 4} {6, 7} {3, 5, 8} a122 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c2084 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → ¬ T {3, 4, 7} → ¬ T {6, 8, 9} → False := by
  intro a123 n88 n119
  have hc := h.complementary {0, 1, 2, 5} {3, 4, 7} a123 (by decide) (by decide)
  have he : ( {0, 1, 2, 5} : Finset Labels)ᶜ \ {3, 4, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n88 (hc.mpr n119)

theorem c2085 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 7} → T {6, 8, 9} → False := by
  intro a123 a88 a119
  have hc := h.complementary {0, 1, 2, 5} {3, 4, 7} a123 (by decide) (by decide)
  have he : ( {0, 1, 2, 5} : Finset Labels)ᶜ \ {3, 4, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a88 a119

theorem c2087 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 8} → T {6, 7, 9} → False := by
  intro a123 a89 a118
  have hc := h.complementary {0, 1, 2, 5} {3, 4, 8} a123 (by decide) (by decide)
  have he : ( {0, 1, 2, 5} : Finset Labels)ᶜ \ {3, 4, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a89 a118

theorem c2089 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 9} → T {6, 7, 8} → False := by
  intro a123 a90 a117
  have hc := h.complementary {0, 1, 2, 5} {3, 4, 9} a123 (by decide) (by decide)
  have he : ( {0, 1, 2, 5} : Finset Labels)ᶜ \ {3, 4, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a90 a117

theorem c2098 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → ¬ T {3, 7, 9} → ¬ T {4, 6, 8} → False := by
  intro a123 n99 n106
  have hc := h.complementary {0, 1, 2, 5} {3, 7, 9} a123 (by decide) (by decide)
  have he : ( {0, 1, 2, 5} : Finset Labels)ᶜ \ {3, 7, 9} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n99 (hc.mpr n106)

theorem c2107 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 6} → T {3, 4, 8} → T {3, 4, 9} → False := by
  intro a123 a87 a89 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 5} {3, 4} {6, 8, 9} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c2113 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 6} → T {3, 6, 7} → T {3, 6, 9} → False := by
  intro a123 a87 a95 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 5} {3, 6} {4, 7, 9} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 6} = {3, 6, 9} by decide)) a97)

theorem c2122 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → ¬ T {3, 4, 7} → ¬ T {3, 7, 8} → ¬ T {3, 7, 9} → False := by
  intro a123 n88 n98 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 5} {3, 7} {4, 8, 9} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n88 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) ht)
  · exact n98 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 7} = {3, 7, 8} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) ht)

theorem c2137 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 9} → T {3, 6, 9} → T {3, 8, 9} → False := by
  intro a123 a90 a97 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 5} {3, 9} {4, 6, 8} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases025
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases025.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c2657 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 6, 7} → T {4, 5, 8} → False := by
  intro a127 a95 a103
  have hc := h.complementary {0, 1, 2, 9} {3, 6, 7} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a95 a103

theorem c2661 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 7, 8} → T {4, 5, 6} → False := by
  intro a127 a98 a101
  have hc := h.complementary {0, 1, 2, 9} {3, 7, 8} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 7, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a98 a101

theorem c2665 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 5} → T {3, 4, 6} → T {3, 4, 8} → False := by
  intro a127 a86 a87 a89
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {3, 4} {5, 6, 8} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)

theorem c2673 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 5} → T {3, 5, 6} → T {3, 5, 8} → False := by
  intro a127 a86 a91 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {3, 5} {4, 6, 8} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 5} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) a93)

theorem c2678 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {3, 4, 6} → ¬ T {3, 5, 6} → ¬ T {3, 6, 7} → False := by
  intro a127 n87 n91 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 9} {3, 6} {4, 5, 7} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n87 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) ht)
  · exact n91 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 6} = {3, 5, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

theorem c2691 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 7} → T {3, 6, 7} → T {3, 7, 8} → False := by
  intro a127 a88 a95 a98
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {3, 7} {4, 6, 8} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 7} = {3, 7, 8} by decide)) a98)

theorem c2703 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 5} → T {4, 5, 6} → T {4, 5, 7} → False := by
  intro a127 a86 a101 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {4, 5} {3, 6, 7} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c2747 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 5, 7} → T {5, 6, 7} → T {5, 7, 8} → False := by
  intro a127 a92 a111 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {5, 7} {3, 6, 8} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) a92)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 7} = {5, 7, 8} by decide)) a114)

theorem c2753 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 5, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  intro a127 a93 a103 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {5, 8} {3, 4, 7} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c2754 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a127 n93 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 9} {5, 8} {3, 6, 7} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c2763 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 6, 7} → T {5, 6, 7} → T {6, 7, 8} → False := by
  intro a127 a95 a111 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 9} {6, 7} {3, 5, 8} a127 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)

theorem c2789 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → T {2, 5, 9} → T {6, 7, 8} → False := by
  intro a128 a79 a117
  have hc := h.complementary {0, 1, 3, 4} {2, 5, 9} a128 (by decide) (by decide)
  have he : ( {0, 1, 3, 4} : Finset Labels)ᶜ \ {2, 5, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a79 a117

theorem c2790 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → ¬ T {2, 6, 7} → ¬ T {5, 8, 9} → False := by
  intro a128 n80 n116
  have hc := h.complementary {0, 1, 3, 4} {2, 6, 7} a128 (by decide) (by decide)
  have he : ( {0, 1, 3, 4} : Finset Labels)ᶜ \ {2, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n80 (hc.mpr n116)

theorem c2791 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → T {2, 6, 7} → T {5, 8, 9} → False := by
  intro a128 a80 a116
  have hc := h.complementary {0, 1, 3, 4} {2, 6, 7} a128 (by decide) (by decide)
  have he : ( {0, 1, 3, 4} : Finset Labels)ᶜ \ {2, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a80 a116

theorem c2795 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → T {2, 6, 9} → T {5, 7, 8} → False := by
  intro a128 a82 a114
  have hc := h.complementary {0, 1, 3, 4} {2, 6, 9} a128 (by decide) (by decide)
  have he : ( {0, 1, 3, 4} : Finset Labels)ᶜ \ {2, 6, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a82 a114

theorem c2811 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → T {2, 5, 6} → T {2, 6, 7} → T {2, 6, 8} → False := by
  intro a128 a76 a80 a81
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 4} {2, 6} {5, 7, 8} a128 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 6} = {2, 6, 8} by decide)) a81)

theorem c2861 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → T {2, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a128 a78 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 4} {5, 8} {2, 6, 9} a128 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c2927 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → T {2, 4, 8} → T {6, 7, 9} → False := by
  intro a129 a74 a118
  have hc := h.complementary {0, 1, 3, 5} {2, 4, 8} a129 (by decide) (by decide)
  have he : ( {0, 1, 3, 5} : Finset Labels)ᶜ \ {2, 4, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a74 a118

theorem c2936 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → ¬ T {2, 7, 8} → ¬ T {4, 6, 9} → False := by
  intro a129 n83 n107
  have hc := h.complementary {0, 1, 3, 5} {2, 7, 8} a129 (by decide) (by decide)
  have he : ( {0, 1, 3, 5} : Finset Labels)ᶜ \ {2, 7, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n83 (hc.mpr n107)

theorem c2992 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → ¬ T {2, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a129 n73 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 3, 5} {4, 7} {2, 6, 9} a129 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c3011 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → T {2, 4, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a129 a75 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 5} {4, 9} {2, 7, 8} a129 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c3035 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → T {2, 6, 9} → T {6, 7, 9} → T {6, 8, 9} → False := by
  intro a129 a82 a118 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 5} {6, 9} {2, 7, 8} a129 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c3062 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {2, 4, 5} → ¬ T {7, 8, 9} → False := by
  intro a130 n71 n120
  have hc := h.complementary {0, 1, 3, 6} {2, 4, 5} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 4, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n71 (hc.mpr n120)

theorem c3063 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → T {2, 4, 5} → T {7, 8, 9} → False := by
  intro a130 a71 a120
  have hc := h.complementary {0, 1, 3, 6} {2, 4, 5} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 4, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a71 a120

theorem c3064 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {2, 4, 7} → ¬ T {5, 8, 9} → False := by
  intro a130 n73 n116
  have hc := h.complementary {0, 1, 3, 6} {2, 4, 7} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 4, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n73 (hc.mpr n116)

theorem c3066 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {2, 4, 8} → ¬ T {5, 7, 9} → False := by
  intro a130 n74 n115
  have hc := h.complementary {0, 1, 3, 6} {2, 4, 8} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 4, 8} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n74 (hc.mpr n115)

theorem c3068 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {2, 4, 9} → ¬ T {5, 7, 8} → False := by
  intro a130 n75 n114
  have hc := h.complementary {0, 1, 3, 6} {2, 4, 9} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 4, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n75 (hc.mpr n114)

theorem c3072 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {2, 5, 8} → ¬ T {4, 7, 9} → False := by
  intro a130 n78 n109
  have hc := h.complementary {0, 1, 3, 6} {2, 5, 8} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n78 (hc.mpr n109)

theorem c3073 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → T {2, 5, 8} → T {4, 7, 9} → False := by
  intro a130 a78 a109
  have hc := h.complementary {0, 1, 3, 6} {2, 5, 8} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a78 a109

theorem c3075 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → T {2, 5, 9} → T {4, 7, 8} → False := by
  intro a130 a79 a108
  have hc := h.complementary {0, 1, 3, 6} {2, 5, 9} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 5, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a79 a108

theorem c3081 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → T {2, 8, 9} → T {4, 5, 7} → False := by
  intro a130 a85 a102
  have hc := h.complementary {0, 1, 3, 6} {2, 8, 9} a130 (by decide) (by decide)
  have he : ( {0, 1, 3, 6} : Finset Labels)ᶜ \ {2, 8, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a85 a102

theorem c3180 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {2, 7, 8} → ¬ T {4, 7, 8} → ¬ T {7, 8, 9} → False := by
  intro a130 n83 n108 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 3, 6} {7, 8} {2, 4, 9} a130 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n83 (Eq.mp (congrArg T (show insert (2 : Labels) {7, 8} = {2, 7, 8} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (4 : Labels) {7, 8} = {4, 7, 8} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) ht)

theorem c3203 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 4, 5} → T {6, 8, 9} → False := by
  intro a131 a71 a119
  have hc := h.complementary {0, 1, 3, 7} {2, 4, 5} a131 (by decide) (by decide)
  have he : ( {0, 1, 3, 7} : Finset Labels)ᶜ \ {2, 4, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a71 a119

theorem c3205 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 4, 6} → T {5, 8, 9} → False := by
  intro a131 a72 a116
  have hc := h.complementary {0, 1, 3, 7} {2, 4, 6} a131 (by decide) (by decide)
  have he : ( {0, 1, 3, 7} : Finset Labels)ᶜ \ {2, 4, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a72 a116

theorem c3212 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → ¬ T {2, 5, 8} → ¬ T {4, 6, 9} → False := by
  intro a131 n78 n107
  have hc := h.complementary {0, 1, 3, 7} {2, 5, 8} a131 (by decide) (by decide)
  have he : ( {0, 1, 3, 7} : Finset Labels)ᶜ \ {2, 5, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n78 (hc.mpr n107)

theorem c3219 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 6, 9} → T {4, 5, 8} → False := by
  intro a131 a82 a103
  have hc := h.complementary {0, 1, 3, 7} {2, 6, 9} a131 (by decide) (by decide)
  have he : ( {0, 1, 3, 7} : Finset Labels)ᶜ \ {2, 6, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a82 a103

theorem c3221 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 8, 9} → T {4, 5, 6} → False := by
  intro a131 a85 a101
  have hc := h.complementary {0, 1, 3, 7} {2, 8, 9} a131 (by decide) (by decide)
  have he : ( {0, 1, 3, 7} : Finset Labels)ᶜ \ {2, 8, 9} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a85 a101

theorem c3231 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 4, 5} → T {2, 5, 6} → T {2, 5, 8} → False := by
  intro a131 a71 a76 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 7} {2, 5} {4, 6, 8} a131 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 5} = {2, 5, 8} by decide)) a78)

theorem c3295 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 5, 6} → T {4, 5, 6} → T {5, 6, 8} → False := by
  intro a131 a76 a101 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 7} {5, 6} {2, 4, 8} a131 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) a112)

theorem c3297 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 5, 6} → T {4, 5, 6} → T {5, 6, 9} → False := by
  intro a131 a76 a101 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 7} {5, 6} {2, 4, 9} a131 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c3304 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → ¬ T {2, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a131 n78 n103 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 3, 7} {5, 8} {2, 4, 9} a131 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c3305 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a131 a78 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 7} {5, 8} {2, 4, 9} a131 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c3307 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → T {2, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a131 a78 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 7} {5, 8} {2, 6, 9} a131 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c3343 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → T {2, 4, 5} → T {6, 7, 9} → False := by
  intro a132 a71 a118
  have hc := h.complementary {0, 1, 3, 8} {2, 4, 5} a132 (by decide) (by decide)
  have he : ( {0, 1, 3, 8} : Finset Labels)ᶜ \ {2, 4, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a71 a118

theorem c3351 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → T {2, 5, 6} → T {4, 7, 9} → False := by
  intro a132 a76 a109
  have hc := h.complementary {0, 1, 3, 8} {2, 5, 6} a132 (by decide) (by decide)
  have he : ( {0, 1, 3, 8} : Finset Labels)ᶜ \ {2, 5, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a76 a109

theorem c3363 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → T {2, 4, 5} → T {2, 4, 6} → T {2, 4, 7} → False := by
  intro a132 a71 a72 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 8} {2, 4} {5, 6, 7} a132 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) a73)

theorem c3371 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → T {2, 4, 5} → T {2, 5, 6} → T {2, 5, 7} → False := by
  intro a132 a71 a76 a77
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 8} {2, 5} {4, 6, 7} a132 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) a77)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases026
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases026.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c3411 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → T {2, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a132 a72 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 8} {4, 6} {2, 5, 7} a132 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c3422 (h : TenSystem T Q) :
    Q {0, 1, 3, 8} → ¬ T {2, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a132 n73 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 3, 8} {4, 7} {2, 6, 9} a132 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c3483 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 5} → T {6, 7, 8} → False := by
  intro a133 a71 a117
  have hc := h.complementary {0, 1, 3, 9} {2, 4, 5} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 4, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a71 a117

theorem c3484 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {2, 4, 6} → ¬ T {5, 7, 8} → False := by
  intro a133 n72 n114
  have hc := h.complementary {0, 1, 3, 9} {2, 4, 6} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n72 (hc.mpr n114)

theorem c3485 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 6} → T {5, 7, 8} → False := by
  intro a133 a72 a114
  have hc := h.complementary {0, 1, 3, 9} {2, 4, 6} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a72 a114

theorem c3488 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {2, 4, 8} → ¬ T {5, 6, 7} → False := by
  intro a133 n74 n111
  have hc := h.complementary {0, 1, 3, 9} {2, 4, 8} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 4, 8} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n74 (hc.mpr n111)

theorem c3489 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 8} → T {5, 6, 7} → False := by
  intro a133 a74 a111
  have hc := h.complementary {0, 1, 3, 9} {2, 4, 8} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 4, 8} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a74 a111

theorem c3490 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {2, 5, 6} → ¬ T {4, 7, 8} → False := by
  intro a133 n76 n108
  have hc := h.complementary {0, 1, 3, 9} {2, 5, 6} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 5, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n76 (hc.mpr n108)

theorem c3491 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 5, 6} → T {4, 7, 8} → False := by
  intro a133 a76 a108
  have hc := h.complementary {0, 1, 3, 9} {2, 5, 6} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 5, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a76 a108

theorem c3492 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {2, 5, 7} → ¬ T {4, 6, 8} → False := by
  intro a133 n77 n106
  have hc := h.complementary {0, 1, 3, 9} {2, 5, 7} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 5, 7} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n77 (hc.mpr n106)

theorem c3493 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 5, 7} → T {4, 6, 8} → False := by
  intro a133 a77 a106
  have hc := h.complementary {0, 1, 3, 9} {2, 5, 7} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 5, 7} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a77 a106

theorem c3496 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {2, 6, 7} → ¬ T {4, 5, 8} → False := by
  intro a133 n80 n103
  have hc := h.complementary {0, 1, 3, 9} {2, 6, 7} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n80 (hc.mpr n103)

theorem c3497 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 6, 7} → T {4, 5, 8} → False := by
  intro a133 a80 a103
  have hc := h.complementary {0, 1, 3, 9} {2, 6, 7} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a80 a103

theorem c3499 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 6, 8} → T {4, 5, 7} → False := by
  intro a133 a81 a102
  have hc := h.complementary {0, 1, 3, 9} {2, 6, 8} a133 (by decide) (by decide)
  have he : ( {0, 1, 3, 9} : Finset Labels)ᶜ \ {2, 6, 8} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a81 a102

theorem c3503 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 5} → T {2, 4, 6} → T {2, 4, 7} → False := by
  intro a133 a71 a72 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 9} {2, 4} {5, 6, 7} a133 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) a73)

theorem c3511 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 5} → T {2, 5, 6} → T {2, 5, 7} → False := by
  intro a133 a71 a76 a77
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 9} {2, 5} {4, 6, 7} a133 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) a77)

theorem c3513 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 5} → T {2, 5, 6} → T {2, 5, 8} → False := by
  intro a133 a71 a76 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 9} {2, 5} {4, 6, 8} a133 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 5} = {2, 5, 8} by decide)) a78)

theorem c3515 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 5} → T {2, 5, 7} → T {2, 5, 8} → False := by
  intro a133 a71 a77 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 9} {2, 5} {4, 7, 8} a133 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) a77)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 5} = {2, 5, 8} by decide)) a78)

theorem c3567 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 8} → T {4, 5, 8} → T {4, 6, 8} → False := by
  intro a133 a74 a103 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 9} {4, 8} {2, 5, 6} a133 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 8} = {2, 4, 8} by decide)) a74)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) a106)

theorem c3569 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → T {2, 4, 8} → T {4, 5, 8} → T {4, 7, 8} → False := by
  intro a133 a74 a103 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 3, 9} {4, 8} {2, 5, 7} a133 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 8} = {2, 4, 8} by decide)) a74)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)

theorem c3623 (h : TenSystem T Q) :
    Q {0, 1, 4, 5} → T {2, 3, 6} → T {7, 8, 9} → False := by
  intro a134 a67 a120
  have hc := h.complementary {0, 1, 4, 5} {2, 3, 6} a134 (by decide) (by decide)
  have he : ( {0, 1, 4, 5} : Finset Labels)ᶜ \ {2, 3, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a67 a120

theorem c3735 (h : TenSystem T Q) :
    Q {0, 1, 4, 5} → T {2, 6, 9} → T {6, 7, 9} → T {6, 8, 9} → False := by
  intro a134 a82 a118 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 5} {6, 9} {2, 7, 8} a134 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c3764 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ T {2, 3, 7} → ¬ T {5, 8, 9} → False := by
  intro a135 n68 n116
  have hc := h.complementary {0, 1, 4, 6} {2, 3, 7} a135 (by decide) (by decide)
  have he : ( {0, 1, 4, 6} : Finset Labels)ᶜ \ {2, 3, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n68 (hc.mpr n116)

theorem c3779 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → T {2, 7, 9} → T {3, 5, 8} → False := by
  intro a135 a84 a93
  have hc := h.complementary {0, 1, 4, 6} {2, 7, 9} a135 (by decide) (by decide)
  have he : ( {0, 1, 4, 6} : Finset Labels)ᶜ \ {2, 7, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a84 a93

theorem c3817 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → T {2, 3, 9} → T {2, 5, 9} → T {2, 8, 9} → False := by
  intro a135 a70 a79 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 6} {2, 9} {3, 5, 8} a135 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c3846 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ T {2, 3, 9} → ¬ T {3, 5, 9} → ¬ T {3, 7, 9} → False := by
  intro a135 n70 n94 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 6} {3, 9} {2, 5, 7} a135 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n94 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)

theorem c3850 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ T {2, 3, 9} → ¬ T {3, 7, 9} → ¬ T {3, 8, 9} → False := by
  intro a135 n70 n99 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 6} {3, 9} {2, 7, 8} a135 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c3865 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → T {2, 5, 8} → T {3, 5, 8} → T {5, 8, 9} → False := by
  intro a135 a78 a93 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 6} {5, 8} {2, 3, 9} a135 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c3901 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → T {3, 8, 9} → T {5, 8, 9} → T {7, 8, 9} → False := by
  intro a135 a100 a116 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 6} {8, 9} {3, 5, 7} a135 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c3902 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {2, 3, 5} → ¬ T {6, 8, 9} → False := by
  intro a136 n66 n119
  have hc := h.complementary {0, 1, 4, 7} {2, 3, 5} a136 (by decide) (by decide)
  have he : ( {0, 1, 4, 7} : Finset Labels)ᶜ \ {2, 3, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n66 (hc.mpr n119)

theorem c3904 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {2, 3, 6} → ¬ T {5, 8, 9} → False := by
  intro a136 n67 n116
  have hc := h.complementary {0, 1, 4, 7} {2, 3, 6} a136 (by decide) (by decide)
  have he : ( {0, 1, 4, 7} : Finset Labels)ᶜ \ {2, 3, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n67 (hc.mpr n116)

theorem c3909 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {2, 3, 9} → T {5, 6, 8} → False := by
  intro a136 a70 a112
  have hc := h.complementary {0, 1, 4, 7} {2, 3, 9} a136 (by decide) (by decide)
  have he : ( {0, 1, 4, 7} : Finset Labels)ᶜ \ {2, 3, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a70 a112

theorem c3957 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {2, 3, 9} → T {2, 5, 9} → T {2, 8, 9} → False := by
  intro a136 a70 a79 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 7} {2, 9} {3, 5, 8} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c3984 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {3, 5, 8} → ¬ T {3, 6, 8} → ¬ T {3, 8, 9} → False := by
  intro a136 n93 n96 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 7} {3, 8} {5, 6, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 8} = {3, 5, 8} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (6 : Labels) {3, 8} = {3, 6, 8} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 8} = {3, 8, 9} by decide)) ht)

theorem c3989 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {2, 3, 9} → T {3, 5, 9} → T {3, 8, 9} → False := by
  intro a136 a70 a94 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 7} {3, 9} {2, 5, 8} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

theorem c3997 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {2, 5, 6} → T {3, 5, 6} → T {5, 6, 9} → False := by
  intro a136 a76 a91 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 7} {5, 6} {2, 3, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c4004 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {2, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a136 n78 n93 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 7} {5, 8} {2, 3, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c4005 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {2, 5, 8} → T {3, 5, 8} → T {5, 8, 9} → False := by
  intro a136 a78 a93 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 7} {5, 8} {2, 3, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c4008 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a136 n93 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 7} {5, 8} {3, 6, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c4024 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {3, 6, 8} → ¬ T {5, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a136 n96 n112 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 7} {6, 8} {3, 5, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c4025 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {3, 6, 8} → T {5, 6, 8} → T {6, 8, 9} → False := by
  intro a136 a96 a112 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 7} {6, 8} {3, 5, 9} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) a96)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) a119)

theorem c4041 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → T {3, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a136 a100 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 7} {8, 9} {3, 5, 6} a136 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c4045 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → T {2, 3, 6} → T {5, 7, 9} → False := by
  intro a137 a67 a115
  have hc := h.complementary {0, 1, 4, 8} {2, 3, 6} a137 (by decide) (by decide)
  have he : ( {0, 1, 4, 8} : Finset Labels)ᶜ \ {2, 3, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a67 a115

theorem c4048 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → ¬ T {2, 3, 9} → ¬ T {5, 6, 7} → False := by
  intro a137 n70 n111
  have hc := h.complementary {0, 1, 4, 8} {2, 3, 9} a137 (by decide) (by decide)
  have he : ( {0, 1, 4, 8} : Finset Labels)ᶜ \ {2, 3, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n70 (hc.mpr n111)

theorem c4139 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → T {2, 5, 6} → T {5, 6, 7} → T {5, 6, 9} → False := by
  intro a137 a76 a111 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 8} {5, 6} {2, 7, 9} a137 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c4141 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → T {3, 5, 6} → T {5, 6, 7} → T {5, 6, 9} → False := by
  intro a137 a91 a111 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 8} {5, 6} {3, 7, 9} a137 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases043
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases043.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c12895 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 7} → False := by
  intro a200 a37 a46 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 3} {2, 6, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c12906 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 6} → ¬ T {1, 3, 6} → ¬ T {1, 4, 6} → False := by
  intro a200 n40 n46 n51
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {1, 6} {2, 3, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n40 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 6} = {1, 2, 6} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) ht)
  · exact n51 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) ht)

theorem c12911 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 6} → T {1, 4, 6} → T {1, 6, 7} → False := by
  intro a200 a40 a51 a59
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 6} {2, 4, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) a59)

theorem c12914 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 7} → ¬ T {1, 3, 7} → ¬ T {1, 4, 7} → False := by
  intro a200 n41 n47 n52
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {1, 7} {2, 3, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n41 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 7} = {1, 2, 7} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 7} = {1, 3, 7} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 7} = {1, 4, 7} by decide)) ht)

theorem c12921 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 3, 7} → T {1, 4, 7} → T {1, 6, 7} → False := by
  intro a200 a47 a52 a59
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 7} {3, 4, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 7} = {1, 6, 7} by decide)) a59)

theorem c12927 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {2, 3, 6} → T {2, 3, 7} → False := by
  intro a200 a37 a67 a68
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {2, 3} {1, 6, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) a68)

theorem c12932 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 7} → False := by
  intro a200 n38 n65 n73
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {2, 4} {1, 3, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) ht)

theorem c12938 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 6} → ¬ T {2, 3, 6} → ¬ T {2, 4, 6} → False := by
  intro a200 n40 n67 n72
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {2, 6} {1, 3, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n40 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)

theorem c12939 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 6} → T {2, 3, 6} → T {2, 4, 6} → False := by
  intro a200 a40 a67 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {2, 6} {1, 3, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)

theorem c12948 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 7} → ¬ T {2, 3, 7} → ¬ T {2, 6, 7} → False := by
  intro a200 n41 n68 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {2, 7} {1, 3, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n41 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) ht)

theorem c12964 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 6, 7} → False := by
  intro a200 n46 n67 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {3, 6} {1, 2, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

theorem c12971 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 3, 7} → T {2, 3, 7} → T {3, 4, 7} → False := by
  intro a200 a47 a68 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {3, 7} {1, 2, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)

theorem c12972 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 3, 7} → ¬ T {2, 3, 7} → ¬ T {3, 6, 7} → False := by
  intro a200 n47 n68 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {3, 7} {1, 2, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n47 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 7} = {1, 3, 7} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 7} = {2, 3, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) ht)

theorem c12975 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 3, 7} → T {3, 4, 7} → T {3, 6, 7} → False := by
  intro a200 a47 a88 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {3, 7} {1, 4, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) a95)

theorem c12977 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {2, 3, 7} → T {3, 4, 7} → T {3, 6, 7} → False := by
  intro a200 a68 a88 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {3, 7} {2, 4, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) a95)

theorem c12982 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a200 n51 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {4, 6} {1, 3, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c12984 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {2, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a200 n72 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {4, 6} {2, 3, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n72 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c12990 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a200 n52 n88 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {4, 7} {1, 3, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c12992 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {2, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a200 n73 n88 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {4, 7} {2, 3, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c12998 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a200 n59 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {6, 7} {1, 3, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c13000 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {2, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a200 n80 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {6, 7} {2, 3, 4} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n80 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c13015 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 3, 9} → T {2, 4, 5} → False := by
  intro a201 a49 a71
  have hc := h.complementary {0, 6, 7, 8} {1, 3, 9} a201 (by decide) (by decide)
  have he : ( {0, 6, 7, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a49 a71

theorem c13025 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 2, 3} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a201 a37 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 8} {1, 2} {3, 4, 9} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c13027 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 2, 3} → T {1, 2, 5} → T {1, 2, 9} → False := by
  intro a201 a37 a39 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 8} {1, 2} {3, 5, 9} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c13033 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a201 a37 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 8} {1, 3} {2, 4, 9} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c13057 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 2, 9} → T {1, 3, 9} → T {1, 5, 9} → False := by
  intro a201 a43 a49 a58
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 8} {1, 9} {2, 3, 5} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)

theorem c13071 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 2, 4} → T {2, 3, 4} → T {2, 4, 5} → False := by
  intro a201 a38 a65 a71
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 8} {2, 4} {1, 3, 5} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)

theorem c13089 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → T {1, 2, 9} → T {2, 3, 9} → T {2, 5, 9} → False := by
  intro a201 a43 a70 a79
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 8} {2, 9} {1, 3, 5} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)

theorem c13096 (h : TenSystem T Q) :
    Q {0, 6, 7, 8} → ¬ T {1, 3, 4} → ¬ T {2, 3, 4} → ¬ T {3, 4, 9} → False := by
  intro a201 n44 n65 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 6, 7, 8} {3, 4} {1, 2, 9} a201 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 4} = {1, 3, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) ht)

theorem c13144 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ T {1, 2, 4} → ¬ T {3, 5, 8} → False := by
  intro a202 n38 n93
  have hc := h.complementary {0, 6, 7, 9} {1, 2, 4} a202 (by decide) (by decide)
  have he : ( {0, 6, 7, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n93)

theorem c13145 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → T {1, 2, 4} → T {3, 5, 8} → False := by
  intro a202 a38 a93
  have hc := h.complementary {0, 6, 7, 9} {1, 2, 4} a202 (by decide) (by decide)
  have he : ( {0, 6, 7, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a38 a93

theorem c13155 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → T {1, 3, 8} → T {2, 4, 5} → False := by
  intro a202 a48 a71
  have hc := h.complementary {0, 6, 7, 9} {1, 3, 8} a202 (by decide) (by decide)
  have he : ( {0, 6, 7, 9} : Finset Labels)ᶜ \ {1, 3, 8} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a48 a71

theorem c13160 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ T {1, 5, 8} → ¬ T {2, 3, 4} → False := by
  intro a202 n57 n65
  have hc := h.complementary {0, 6, 7, 9} {1, 5, 8} a202 (by decide) (by decide)
  have he : ( {0, 6, 7, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 4} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n65)

theorem c13275 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → T {1, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a202 a57 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 7, 9} {5, 8} {1, 2, 3} a202 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c13280 (h : TenSystem T Q) :
    Q {0, 6, 7, 9} → ¬ T {2, 5, 8} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a202 n78 n93 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 6, 7, 9} {5, 8} {2, 3, 4} a202 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c13283 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 2, 3} → T {4, 5, 7} → False := by
  intro a203 a37 a102
  have hc := h.complementary {0, 6, 8, 9} {1, 2, 3} a203 (by decide) (by decide)
  have he : ( {0, 6, 8, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a37 a102

theorem c13284 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ T {1, 2, 4} → ¬ T {3, 5, 7} → False := by
  intro a203 n38 n92
  have hc := h.complementary {0, 6, 8, 9} {1, 2, 4} a203 (by decide) (by decide)
  have he : ( {0, 6, 8, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {3, 5, 7} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n92)

theorem c13286 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ T {1, 2, 5} → ¬ T {3, 4, 7} → False := by
  intro a203 n39 n88
  have hc := h.complementary {0, 6, 8, 9} {1, 2, 5} a203 (by decide) (by decide)
  have he : ( {0, 6, 8, 9} : Finset Labels)ᶜ \ {1, 2, 5} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n88)

theorem c13298 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ T {1, 4, 7} → ¬ T {2, 3, 5} → False := by
  intro a203 n52 n66
  have hc := h.complementary {0, 6, 8, 9} {1, 4, 7} a203 (by decide) (by decide)
  have he : ( {0, 6, 8, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 3, 5} := by decide
  rw [he] at hc
  exact n52 (hc.mpr n66)

theorem c13307 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 2, 3} → T {1, 2, 5} → T {1, 2, 7} → False := by
  intro a203 a37 a39 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 8, 9} {1, 2} {3, 5, 7} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c13315 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 7} → False := by
  intro a203 a37 a45 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 8, 9} {1, 3} {2, 5, 7} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c13316 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → ¬ T {1, 3, 4} → ¬ T {1, 3, 5} → ¬ T {1, 3, 7} → False := by
  intro a203 n44 n45 n47
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 6, 8, 9} {1, 3} {4, 5, 7} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) ht)
  · exact n45 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) ht)

theorem c13351 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 2, 4} → T {2, 3, 4} → T {2, 4, 5} → False := by
  intro a203 a38 a65 a71
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 8, 9} {2, 4} {1, 3, 5} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)

theorem c13379 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 3, 4} → T {3, 4, 5} → T {3, 4, 7} → False := by
  intro a203 a44 a86 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 8, 9} {3, 4} {1, 5, 7} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases058
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases058.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c20828 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {2, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a256 n24 n73 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {4, 7} {0, 2, 6} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c20830 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a256 n24 n88 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {4, 7} {0, 3, 6} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c20838 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {0, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a256 n31 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {6, 7} {0, 3, 4} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c20840 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {2, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a256 n80 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 5, 8, 9} {6, 7} {2, 3, 4} a256 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n80 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c20850 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {0, 3, 4} → ¬ T {2, 5, 9} → False := by
  intro a257 n16 n79
  have hc := h.complementary {1, 6, 7, 8} {0, 3, 4} a257 (by decide) (by decide)
  have he : ( {1, 6, 7, 8} : Finset Labels)ᶜ \ {0, 3, 4} = {2, 5, 9} := by decide
  rw [he] at hc
  exact n16 (hc.mpr n79)

theorem c20856 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {0, 4, 5} → ¬ T {2, 3, 9} → False := by
  intro a257 n22 n70
  have hc := h.complementary {1, 6, 7, 8} {0, 4, 5} a257 (by decide) (by decide)
  have he : ( {1, 6, 7, 8} : Finset Labels)ᶜ \ {0, 4, 5} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n70)

theorem c20858 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {0, 4, 9} → ¬ T {2, 3, 5} → False := by
  intro a257 n26 n66
  have hc := h.complementary {1, 6, 7, 8} {0, 4, 9} a257 (by decide) (by decide)
  have he : ( {1, 6, 7, 8} : Finset Labels)ᶜ \ {0, 4, 9} = {2, 3, 5} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n66)

theorem c20868 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {0, 2, 4} → ¬ T {0, 2, 5} → ¬ T {0, 2, 9} → False := by
  intro a257 n10 n11 n15
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 8} {0, 2} {4, 5, 9} a257 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) ht)
  · exact n11 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) ht)

theorem c20878 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → ¬ T {0, 4, 5} → False := by
  intro a257 n10 n16 n22
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 8} {0, 4} {2, 3, 5} a257 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)

theorem c20895 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → T {0, 2, 9} → T {0, 3, 9} → T {0, 4, 9} → False := by
  intro a257 a15 a21 a26
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 7, 8} {0, 9} {2, 3, 4} a257 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)

theorem c20957 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → T {2, 3, 9} → T {3, 4, 9} → T {3, 5, 9} → False := by
  intro a257 a70 a90 a94
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 7, 8} {3, 9} {2, 4, 5} a257 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) a94)

theorem c20967 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → T {0, 4, 9} → T {2, 4, 9} → T {3, 4, 9} → False := by
  intro a257 a26 a75 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 7, 8} {4, 9} {0, 2, 3} a257 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)

theorem c20983 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → T {0, 2, 3} → T {4, 5, 8} → False := by
  intro a258 a9 a103
  have hc := h.complementary {1, 6, 7, 9} {0, 2, 3} a258 (by decide) (by decide)
  have he : ( {1, 6, 7, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a9 a103

theorem c20990 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {0, 3, 4} → ¬ T {2, 5, 8} → False := by
  intro a258 n16 n78
  have hc := h.complementary {1, 6, 7, 9} {0, 3, 4} a258 (by decide) (by decide)
  have he : ( {1, 6, 7, 9} : Finset Labels)ᶜ \ {0, 3, 4} = {2, 5, 8} := by decide
  rw [he] at hc
  exact n16 (hc.mpr n78)

theorem c20995 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → T {0, 3, 8} → T {2, 4, 5} → False := by
  intro a258 a20 a71
  have hc := h.complementary {1, 6, 7, 9} {0, 3, 8} a258 (by decide) (by decide)
  have he : ( {1, 6, 7, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a20 a71

theorem c21000 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {2, 3, 4} → False := by
  intro a258 n29 n65
  have hc := h.complementary {1, 6, 7, 9} {0, 5, 8} a258 (by decide) (by decide)
  have he : ( {1, 6, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 4} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n65)

theorem c21001 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → T {0, 5, 8} → T {2, 3, 4} → False := by
  intro a258 a29 a65
  have hc := h.complementary {1, 6, 7, 9} {0, 5, 8} a258 (by decide) (by decide)
  have he : ( {1, 6, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 4} := by decide
  rw [he] at hc
  exact hc.mp a29 a65

theorem c21018 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → ¬ T {0, 4, 5} → False := by
  intro a258 n10 n16 n22
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 9} {0, 4} {2, 3, 5} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)

theorem c21022 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {0, 2, 4} → ¬ T {0, 4, 5} → ¬ T {0, 4, 8} → False := by
  intro a258 n10 n22 n25
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 9} {0, 4} {2, 5, 8} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)
  · exact n25 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 4} = {0, 4, 8} by decide)) ht)

theorem c21039 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → T {0, 2, 8} → T {0, 4, 8} → T {0, 5, 8} → False := by
  intro a258 a14 a25 a29
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 7, 9} {0, 8} {2, 4, 5} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 8} = {0, 2, 8} by decide)) a14)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)

theorem c21100 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {0, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 8} → False := by
  intro a258 n22 n71 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 9} {4, 5} {0, 2, 8} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)

theorem c21104 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {2, 4, 5} → ¬ T {3, 4, 5} → ¬ T {4, 5, 8} → False := by
  intro a258 n71 n86 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 9} {4, 5} {2, 3, 8} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n86 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)

theorem c21115 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → T {0, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a258 a29 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 7, 9} {5, 8} {0, 2, 3} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c21118 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a258 n29 n93 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 9} {5, 8} {0, 3, 4} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c21120 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {2, 5, 8} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a258 n78 n93 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 7, 9} {5, 8} {2, 3, 4} a258 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c21123 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 2, 3} → T {4, 5, 7} → False := by
  intro a259 a9 a102
  have hc := h.complementary {1, 6, 8, 9} {0, 2, 3} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a9 a102

theorem c21124 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 2, 4} → ¬ T {3, 5, 7} → False := by
  intro a259 n10 n92
  have hc := h.complementary {1, 6, 8, 9} {0, 2, 4} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {3, 5, 7} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n92)

theorem c21126 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 2, 5} → ¬ T {3, 4, 7} → False := by
  intro a259 n11 n88
  have hc := h.complementary {1, 6, 8, 9} {0, 2, 5} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n88)

theorem c21128 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 2, 7} → ¬ T {3, 4, 5} → False := by
  intro a259 n13 n86
  have hc := h.complementary {1, 6, 8, 9} {0, 2, 7} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {3, 4, 5} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n86)

theorem c21132 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 3, 5} → ¬ T {2, 4, 7} → False := by
  intro a259 n17 n73
  have hc := h.complementary {1, 6, 8, 9} {0, 3, 5} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n17 (hc.mpr n73)

theorem c21133 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 3, 5} → T {2, 4, 7} → False := by
  intro a259 a17 a73
  have hc := h.complementary {1, 6, 8, 9} {0, 3, 5} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a17 a73

theorem c21139 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 4, 7} → T {2, 3, 5} → False := by
  intro a259 a24 a66
  have hc := h.complementary {1, 6, 8, 9} {0, 4, 7} a259 (by decide) (by decide)
  have he : ( {1, 6, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 3, 5} := by decide
  rw [he] at hc
  exact hc.mp a24 a66

theorem c21143 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 2, 3} → T {0, 2, 4} → T {0, 2, 5} → False := by
  intro a259 a9 a10 a11
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 8, 9} {0, 2} {3, 4, 5} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)

theorem c21145 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 2, 3} → T {0, 2, 4} → T {0, 2, 7} → False := by
  intro a259 a9 a10 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 8, 9} {0, 2} {3, 4, 7} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c21158 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 2, 4} → ¬ T {0, 3, 4} → ¬ T {0, 4, 5} → False := by
  intro a259 n10 n16 n22
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 8, 9} {0, 4} {2, 3, 5} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n16 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 4} = {0, 3, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)

theorem c21192 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 7} → False := by
  intro a259 n10 n65 n73
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 8, 9} {2, 4} {0, 3, 7} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) ht)

theorem c21195 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 2, 4} → T {2, 4, 5} → T {2, 4, 7} → False := by
  intro a259 a10 a71 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 8, 9} {2, 4} {0, 5, 7} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) a73)

theorem c21214 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 3, 4} → ¬ T {2, 3, 4} → ¬ T {3, 4, 5} → False := by
  intro a259 n16 n65 n86
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 8, 9} {3, 4} {0, 2, 5} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n16 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 4} = {0, 3, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) ht)
  · exact n86 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) ht)

theorem c21216 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 3, 4} → ¬ T {2, 3, 4} → ¬ T {3, 4, 7} → False := by
  intro a259 n16 n65 n88
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 8, 9} {3, 4} {0, 2, 7} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n16 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 4} = {0, 3, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) ht)

theorem c21222 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 3, 5} → ¬ T {2, 3, 5} → ¬ T {3, 4, 5} → False := by
  intro a259 n17 n66 n86
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 8, 9} {3, 5} {0, 2, 4} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 5} = {0, 3, 5} by decide)) ht)
  · exact n66 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 5} = {2, 3, 5} by decide)) ht)
  · exact n86 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 5} = {3, 4, 5} by decide)) ht)

theorem c21224 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {0, 3, 5} → ¬ T {2, 3, 5} → ¬ T {3, 5, 7} → False := by
  intro a259 n17 n66 n92
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 6, 8, 9} {3, 5} {0, 2, 7} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 5} = {0, 3, 5} by decide)) ht)
  · exact n66 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 5} = {2, 3, 5} by decide)) ht)
  · exact n92 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 5} = {3, 5, 7} by decide)) ht)

theorem c21247 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → T {0, 4, 7} → T {2, 4, 7} → T {3, 4, 7} → False := by
  intro a259 a24 a73 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 6, 8, 9} {4, 7} {0, 2, 3} a259 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c21263 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → T {0, 2, 3} → T {4, 5, 6} → False := by
  intro a260 a9 a101
  have hc := h.complementary {1, 7, 8, 9} {0, 2, 3} a260 (by decide) (by decide)
  have he : ( {1, 7, 8, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a9 a101

theorem c21269 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → T {0, 2, 6} → T {3, 4, 5} → False := by
  intro a260 a12 a86
  have hc := h.complementary {1, 7, 8, 9} {0, 2, 6} a260 (by decide) (by decide)
  have he : ( {1, 7, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {3, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a12 a86

theorem c21306 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ T {0, 2, 5} → ¬ T {0, 3, 5} → ¬ T {0, 4, 5} → False := by
  intro a260 n11 n17 n22
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 7, 8, 9} {0, 5} {2, 3, 4} a260 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 5} = {0, 4, 5} by decide)) ht)

theorem c21308 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ T {0, 2, 5} → ¬ T {0, 3, 5} → ¬ T {0, 5, 6} → False := by
  intro a260 n11 n17 n27
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 7, 8, 9} {0, 5} {2, 3, 6} a260 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) ht)
  · exact n27 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 5} = {0, 5, 6} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases059
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases059.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c21327 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → T {0, 2, 3} → T {2, 3, 5} → T {2, 3, 6} → False := by
  intro a260 a9 a66 a67
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 7, 8, 9} {2, 3} {0, 5, 6} a260 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 3} = {2, 3, 5} by decide)) a66)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)

theorem c21332 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ T {0, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 6} → False := by
  intro a260 n10 n65 n72
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 7, 8, 9} {2, 4} {0, 3, 6} a260 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) ht)

theorem c21337 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → T {2, 3, 4} → T {2, 4, 5} → T {2, 4, 6} → False := by
  intro a260 a65 a71 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 7, 8, 9} {2, 4} {3, 5, 6} a260 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)

theorem c21387 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → T {0, 4, 6} → T {2, 4, 6} → T {3, 4, 6} → False := by
  intro a260 a23 a72 a87
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 7, 8, 9} {4, 6} {0, 2, 3} a260 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)

theorem c21404 (h : TenSystem T Q) :
    Q {2, 3, 4, 5} → ¬ T {0, 1, 7} → ¬ T {6, 8, 9} → False := by
  intro a261 n6 n119
  have hc := h.complementary {2, 3, 4, 5} {0, 1, 7} a261 (by decide) (by decide)
  have he : ( {2, 3, 4, 5} : Finset Labels)ᶜ \ {0, 1, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n6 (hc.mpr n119)

theorem c21405 (h : TenSystem T Q) :
    Q {2, 3, 4, 5} → T {0, 1, 7} → T {6, 8, 9} → False := by
  intro a261 a6 a119
  have hc := h.complementary {2, 3, 4, 5} {0, 1, 7} a261 (by decide) (by decide)
  have he : ( {2, 3, 4, 5} : Finset Labels)ᶜ \ {0, 1, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a6 a119

theorem c21408 (h : TenSystem T Q) :
    Q {2, 3, 4, 5} → ¬ T {0, 1, 9} → ¬ T {6, 7, 8} → False := by
  intro a261 n8 n117
  have hc := h.complementary {2, 3, 4, 5} {0, 1, 9} a261 (by decide) (by decide)
  have he : ( {2, 3, 4, 5} : Finset Labels)ᶜ \ {0, 1, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n117)

theorem c21523 (h : TenSystem T Q) :
    Q {2, 3, 4, 5} → T {0, 7, 8} → T {6, 7, 8} → T {7, 8, 9} → False := by
  intro a261 a34 a117 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 5} {7, 8} {0, 6, 9} a261 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 8} = {0, 7, 8} by decide)) a34)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) a120)

theorem c21543 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {0, 1, 5} → T {7, 8, 9} → False := by
  intro a262 a4 a120
  have hc := h.complementary {2, 3, 4, 6} {0, 1, 5} a262 (by decide) (by decide)
  have he : ( {2, 3, 4, 6} : Finset Labels)ᶜ \ {0, 1, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a4 a120

theorem c21544 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ T {0, 1, 7} → ¬ T {5, 8, 9} → False := by
  intro a262 n6 n116
  have hc := h.complementary {2, 3, 4, 6} {0, 1, 7} a262 (by decide) (by decide)
  have he : ( {2, 3, 4, 6} : Finset Labels)ᶜ \ {0, 1, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n6 (hc.mpr n116)

theorem c21545 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {0, 1, 7} → T {5, 8, 9} → False := by
  intro a262 a6 a116
  have hc := h.complementary {2, 3, 4, 6} {0, 1, 7} a262 (by decide) (by decide)
  have he : ( {2, 3, 4, 6} : Finset Labels)ᶜ \ {0, 1, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a6 a116

theorem c21551 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {0, 5, 7} → T {1, 8, 9} → False := by
  intro a262 a28 a64
  have hc := h.complementary {2, 3, 4, 6} {0, 5, 7} a262 (by decide) (by decide)
  have he : ( {2, 3, 4, 6} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a28 a64

theorem c21553 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {0, 5, 8} → T {1, 7, 9} → False := by
  intro a262 a29 a63
  have hc := h.complementary {2, 3, 4, 6} {0, 5, 8} a262 (by decide) (by decide)
  have he : ( {2, 3, 4, 6} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a63

theorem c21644 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a262 n29 n57 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 6} {5, 8} {0, 1, 9} a262 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c21645 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {0, 5, 8} → T {1, 5, 8} → T {5, 8, 9} → False := by
  intro a262 a29 a57 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 6} {5, 8} {0, 1, 9} a262 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c21646 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ T {0, 5, 8} → ¬ T {5, 7, 8} → ¬ T {5, 8, 9} → False := by
  intro a262 n29 n114 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 6} {5, 8} {0, 7, 9} a262 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c21657 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {1, 5, 9} → T {5, 7, 9} → T {5, 8, 9} → False := by
  intro a262 a58 a115 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 6} {5, 9} {1, 7, 8} a262 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c21681 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → T {1, 8, 9} → T {5, 8, 9} → T {7, 8, 9} → False := by
  intro a262 a64 a116 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 6} {8, 9} {1, 5, 7} a262 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c21682 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → ¬ T {0, 1, 5} → ¬ T {6, 8, 9} → False := by
  intro a263 n4 n119
  have hc := h.complementary {2, 3, 4, 7} {0, 1, 5} a263 (by decide) (by decide)
  have he : ( {2, 3, 4, 7} : Finset Labels)ᶜ \ {0, 1, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n119)

theorem c21684 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → ¬ T {0, 1, 6} → ¬ T {5, 8, 9} → False := by
  intro a263 n5 n116
  have hc := h.complementary {2, 3, 4, 7} {0, 1, 6} a263 (by decide) (by decide)
  have he : ( {2, 3, 4, 7} : Finset Labels)ᶜ \ {0, 1, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n116)

theorem c21699 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → T {0, 6, 9} → T {1, 5, 8} → False := by
  intro a263 a33 a57
  have hc := h.complementary {2, 3, 4, 7} {0, 6, 9} a263 (by decide) (by decide)
  have he : ( {2, 3, 4, 7} : Finset Labels)ᶜ \ {0, 6, 9} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a33 a57

theorem c21737 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → T {0, 1, 9} → T {0, 5, 9} → T {0, 8, 9} → False := by
  intro a263 a8 a30 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 7} {0, 9} {1, 5, 8} a263 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c21785 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → T {0, 5, 8} → T {1, 5, 8} → T {5, 8, 9} → False := by
  intro a263 a29 a57 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 7} {5, 8} {0, 1, 9} a263 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c21786 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a263 n29 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 7} {5, 8} {0, 6, 9} a263 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c21787 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → T {0, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a263 a29 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 7} {5, 8} {0, 6, 9} a263 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c21821 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → T {1, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a263 a64 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 7} {8, 9} {1, 5, 6} a263 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c21822 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → ¬ T {0, 1, 5} → ¬ T {6, 7, 9} → False := by
  intro a264 n4 n118
  have hc := h.complementary {2, 3, 4, 8} {0, 1, 5} a264 (by decide) (by decide)
  have he : ( {2, 3, 4, 8} : Finset Labels)ᶜ \ {0, 1, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n118)

theorem c21824 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → ¬ T {0, 1, 6} → ¬ T {5, 7, 9} → False := by
  intro a264 n5 n115
  have hc := h.complementary {2, 3, 4, 8} {0, 1, 6} a264 (by decide) (by decide)
  have he : ( {2, 3, 4, 8} : Finset Labels)ᶜ \ {0, 1, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n115)

theorem c21827 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → T {0, 1, 7} → T {5, 6, 9} → False := by
  intro a264 a6 a113
  have hc := h.complementary {2, 3, 4, 8} {0, 1, 7} a264 (by decide) (by decide)
  have he : ( {2, 3, 4, 8} : Finset Labels)ᶜ \ {0, 1, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a6 a113

theorem c21828 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → ¬ T {0, 1, 9} → ¬ T {5, 6, 7} → False := by
  intro a264 n8 n111
  have hc := h.complementary {2, 3, 4, 8} {0, 1, 9} a264 (by decide) (by decide)
  have he : ( {2, 3, 4, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n111)

theorem c21842 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → ¬ T {0, 1, 5} → ¬ T {0, 1, 6} → ¬ T {0, 1, 7} → False := by
  intro a264 n4 n5 n6
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 8} {0, 1} {5, 6, 7} a264 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)
  · exact n6 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) ht)

theorem c21937 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → T {1, 5, 9} → T {5, 6, 9} → T {5, 7, 9} → False := by
  intro a264 a58 a113 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 8} {5, 9} {1, 6, 7} a264 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)

theorem c21945 (h : TenSystem T Q) :
    Q {2, 3, 4, 8} → T {1, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a264 a59 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 8} {6, 7} {1, 5, 9} a264 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c21962 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {0, 1, 5} → ¬ T {6, 7, 8} → False := by
  intro a265 n4 n117
  have hc := h.complementary {2, 3, 4, 9} {0, 1, 5} a265 (by decide) (by decide)
  have he : ( {2, 3, 4, 9} : Finset Labels)ᶜ \ {0, 1, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n117)

theorem c21964 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {0, 1, 6} → ¬ T {5, 7, 8} → False := by
  intro a265 n5 n114
  have hc := h.complementary {2, 3, 4, 9} {0, 1, 6} a265 (by decide) (by decide)
  have he : ( {2, 3, 4, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n114)

theorem c21965 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 1, 6} → T {5, 7, 8} → False := by
  intro a265 a5 a114
  have hc := h.complementary {2, 3, 4, 9} {0, 1, 6} a265 (by decide) (by decide)
  have he : ( {2, 3, 4, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a5 a114

theorem c21967 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 1, 7} → T {5, 6, 8} → False := by
  intro a265 a6 a112
  have hc := h.complementary {2, 3, 4, 9} {0, 1, 7} a265 (by decide) (by decide)
  have he : ( {2, 3, 4, 9} : Finset Labels)ᶜ \ {0, 1, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a6 a112

theorem c21975 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 5, 8} → T {1, 6, 7} → False := by
  intro a265 a29 a59
  have hc := h.complementary {2, 3, 4, 9} {0, 5, 8} a265 (by decide) (by decide)
  have he : ( {2, 3, 4, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a59

theorem c21981 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 7, 8} → T {1, 5, 6} → False := by
  intro a265 a34 a55
  have hc := h.complementary {2, 3, 4, 9} {0, 7, 8} a265 (by decide) (by decide)
  have he : ( {2, 3, 4, 9} : Finset Labels)ᶜ \ {0, 7, 8} = {1, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a34 a55

theorem c21982 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {0, 1, 5} → ¬ T {0, 1, 6} → ¬ T {0, 1, 7} → False := by
  intro a265 n4 n5 n6
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 9} {0, 1} {5, 6, 7} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)
  · exact n6 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) ht)

theorem c22005 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 5, 6} → T {0, 6, 7} → T {0, 6, 8} → False := by
  intro a265 a27 a31 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 9} {0, 6} {5, 7, 8} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) a32)

theorem c22034 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {0, 1, 6} → ¬ T {1, 6, 7} → ¬ T {1, 6, 8} → False := by
  intro a265 n5 n59 n60
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 9} {1, 6} {0, 7, 8} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 6} = {0, 1, 6} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) ht)
  · exact n60 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 6} = {1, 6, 8} by decide)) ht)

theorem c22045 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {1, 5, 7} → T {1, 6, 7} → T {1, 7, 8} → False := by
  intro a265 a56 a59 a62
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 9} {1, 7} {5, 6, 8} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 7} = {1, 7, 8} by decide)) a62)

theorem c22074 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a265 n29 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 9} {5, 8} {0, 6, 7} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c22075 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 5, 8} → T {5, 6, 8} → T {5, 7, 8} → False := by
  intro a265 a29 a112 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 9} {5, 8} {0, 6, 7} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c22076 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {1, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a265 n57 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 4, 9} {5, 8} {1, 6, 7} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c22083 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → T {0, 6, 7} → T {5, 6, 7} → T {6, 7, 8} → False := by
  intro a265 a31 a111 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 4, 9} {6, 7} {0, 5, 8} a265 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases062
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases062.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c22904 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → ¬ T {0, 4, 7} → ¬ T {1, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a271 n24 n52 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 8} {4, 7} {0, 1, 9} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c22905 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 4, 7} → T {1, 4, 7} → T {4, 7, 9} → False := by
  intro a271 a24 a52 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {4, 7} {0, 1, 9} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c22907 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 4, 7} → T {4, 5, 7} → T {4, 7, 9} → False := by
  intro a271 a24 a102 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {4, 7} {0, 5, 9} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c22939 (h : TenSystem T Q) :
    Q {2, 3, 6, 8} → T {0, 7, 9} → T {4, 7, 9} → T {5, 7, 9} → False := by
  intro a271 a35 a109 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 8} {7, 9} {0, 4, 5} a271 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) a115)

theorem c22953 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 4, 7} → T {1, 5, 8} → False := by
  intro a272 a24 a57
  have hc := h.complementary {2, 3, 6, 9} {0, 4, 7} a272 (by decide) (by decide)
  have he : ( {2, 3, 6, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a24 a57

theorem c22959 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 5, 8} → T {1, 4, 7} → False := by
  intro a272 a29 a52
  have hc := h.complementary {2, 3, 6, 9} {0, 5, 8} a272 (by decide) (by decide)
  have he : ( {2, 3, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a52

theorem c22977 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 4, 5} → T {0, 4, 7} → T {0, 4, 8} → False := by
  intro a272 a22 a24 a25
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {0, 4} {5, 7, 8} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 4} = {0, 4, 8} by decide)) a25)

theorem c22978 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → ¬ T {0, 1, 5} → ¬ T {0, 4, 5} → ¬ T {0, 5, 7} → False := by
  intro a272 n4 n22 n28
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 6, 9} {0, 5} {1, 4, 7} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 5} = {0, 4, 5} by decide)) ht)
  · exact n28 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 5} = {0, 5, 7} by decide)) ht)

theorem c22987 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 1, 7} → T {0, 4, 7} → T {0, 5, 7} → False := by
  intro a272 a6 a24 a28
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {0, 7} {1, 4, 5} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 7} = {0, 1, 7} by decide)) a6)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 7} = {0, 5, 7} by decide)) a28)

theorem c23003 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 1, 4} → T {1, 4, 5} → T {1, 4, 7} → False := by
  intro a272 a3 a50 a52
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {1, 4} {0, 5, 7} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 4} = {1, 4, 7} by decide)) a52)

theorem c23011 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 1, 5} → T {1, 4, 5} → T {1, 5, 7} → False := by
  intro a272 a4 a50 a56
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {1, 5} {0, 4, 7} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)

theorem c23039 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 4, 5} → T {4, 5, 7} → T {4, 5, 8} → False := by
  intro a272 a22 a102 a103
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {4, 5} {0, 7, 8} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) a103)

theorem c23047 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 4, 7} → T {4, 5, 7} → T {4, 7, 8} → False := by
  intro a272 a24 a102 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {4, 7} {0, 5, 8} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)

theorem c23055 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 4, 8} → T {4, 5, 8} → T {4, 7, 8} → False := by
  intro a272 a25 a103 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {4, 8} {0, 5, 7} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)

theorem c23071 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → T {0, 5, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  intro a272 a29 a103 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 6, 9} {5, 8} {0, 4, 7} a272 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c23151 (h : TenSystem T Q) :
    Q {2, 3, 7, 8} → T {0, 1, 5} → T {1, 4, 5} → T {1, 5, 6} → False := by
  intro a273 a4 a50 a55
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 7, 8} {1, 5} {0, 4, 6} a273 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)

theorem c23175 (h : TenSystem T Q) :
    Q {2, 3, 7, 8} → T {0, 4, 5} → T {1, 4, 5} → T {4, 5, 6} → False := by
  intro a273 a22 a50 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 7, 8} {4, 5} {0, 1, 6} a273 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c23197 (h : TenSystem T Q) :
    Q {2, 3, 7, 8} → T {1, 4, 9} → T {4, 5, 9} → T {4, 6, 9} → False := by
  intro a273 a54 a104 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 7, 8} {4, 9} {1, 5, 6} a273 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)

theorem c23210 (h : TenSystem T Q) :
    Q {2, 3, 7, 8} → ¬ T {0, 5, 9} → ¬ T {4, 5, 9} → ¬ T {5, 6, 9} → False := by
  intro a273 n30 n104 n113
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 7, 8} {5, 9} {0, 4, 6} a273 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n30 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 9} = {0, 5, 9} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) ht)

theorem c23222 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ T {0, 1, 4} → ¬ T {5, 6, 8} → False := by
  intro a274 n3 n112
  have hc := h.complementary {2, 3, 7, 9} {0, 1, 4} a274 (by decide) (by decide)
  have he : ( {2, 3, 7, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n112)

theorem c23226 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ T {0, 1, 6} → ¬ T {4, 5, 8} → False := by
  intro a274 n5 n103
  have hc := h.complementary {2, 3, 7, 9} {0, 1, 6} a274 (by decide) (by decide)
  have he : ( {2, 3, 7, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n103)

theorem c23233 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → T {0, 4, 6} → T {1, 5, 8} → False := by
  intro a274 a23 a57
  have hc := h.complementary {2, 3, 7, 9} {0, 4, 6} a274 (by decide) (by decide)
  have he : ( {2, 3, 7, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a23 a57

theorem c23239 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → T {0, 5, 8} → T {1, 4, 6} → False := by
  intro a274 a29 a51
  have hc := h.complementary {2, 3, 7, 9} {0, 5, 8} a274 (by decide) (by decide)
  have he : ( {2, 3, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a29 a51

theorem c23273 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → T {0, 4, 6} → T {0, 5, 6} → T {0, 6, 8} → False := by
  intro a274 a23 a27 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 7, 9} {0, 6} {4, 5, 8} a274 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) a32)

theorem c23291 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → T {0, 1, 5} → T {1, 4, 5} → T {1, 5, 6} → False := by
  intro a274 a4 a50 a55
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 7, 9} {1, 5} {0, 4, 6} a274 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)

theorem c23351 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → T {0, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a274 a29 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 7, 9} {5, 8} {0, 4, 6} a274 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c23352 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a274 n57 n103 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 7, 9} {5, 8} {1, 4, 6} a274 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c23366 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {0, 1, 6} → ¬ T {4, 5, 7} → False := by
  intro a275 n5 n102
  have hc := h.complementary {2, 3, 8, 9} {0, 1, 6} a275 (by decide) (by decide)
  have he : ( {2, 3, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n102)

theorem c23368 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {0, 1, 7} → ¬ T {4, 5, 6} → False := by
  intro a275 n6 n101
  have hc := h.complementary {2, 3, 8, 9} {0, 1, 7} a275 (by decide) (by decide)
  have he : ( {2, 3, 8, 9} : Finset Labels)ᶜ \ {0, 1, 7} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n6 (hc.mpr n101)

theorem c23370 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {0, 4, 5} → ¬ T {1, 6, 7} → False := by
  intro a275 n22 n59
  have hc := h.complementary {2, 3, 8, 9} {0, 4, 5} a275 (by decide) (by decide)
  have he : ( {2, 3, 8, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 6, 7} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n59)

theorem c23374 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 5, 6} → False := by
  intro a275 n24 n55
  have hc := h.complementary {2, 3, 8, 9} {0, 4, 7} a275 (by decide) (by decide)
  have he : ( {2, 3, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 5, 6} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n55)

theorem c23377 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {0, 5, 6} → T {1, 4, 7} → False := by
  intro a275 a27 a52
  have hc := h.complementary {2, 3, 8, 9} {0, 5, 6} a275 (by decide) (by decide)
  have he : ( {2, 3, 8, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {1, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a27 a52

theorem c23413 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {0, 4, 6} → T {0, 5, 6} → T {0, 6, 7} → False := by
  intro a275 a23 a27 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {0, 6} {4, 5, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) a31)

theorem c23445 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {1, 4, 6} → T {1, 5, 6} → T {1, 6, 7} → False := by
  intro a275 a51 a55 a59
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {1, 6} {4, 5, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) a59)

theorem c23461 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {1, 4, 5} → T {4, 5, 6} → T {4, 5, 7} → False := by
  intro a275 a50 a101 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {4, 5} {1, 6, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c23465 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {0, 4, 6} → T {1, 4, 6} → T {4, 6, 7} → False := by
  intro a275 a23 a51 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {4, 6} {0, 1, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c23466 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {0, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → False := by
  intro a275 n23 n101 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 8, 9} {4, 6} {0, 5, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c23469 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {1, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a275 a51 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {4, 6} {1, 5, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c23475 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {0, 4, 7} → T {4, 5, 7} → T {4, 6, 7} → False := by
  intro a275 a24 a102 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {4, 7} {0, 5, 6} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c23483 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {0, 5, 6} → T {4, 5, 6} → T {5, 6, 7} → False := by
  intro a275 a27 a101 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {5, 6} {0, 4, 7} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)

theorem c23493 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → T {1, 5, 7} → T {4, 5, 7} → T {5, 6, 7} → False := by
  intro a275 a56 a102 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 3, 8, 9} {5, 7} {1, 4, 6} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)

theorem c23496 (h : TenSystem T Q) :
    Q {2, 3, 8, 9} → ¬ T {0, 6, 7} → ¬ T {1, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a275 n31 n59 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 3, 8, 9} {6, 7} {0, 1, 5} a275 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)

theorem c23503 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 1, 3} → T {7, 8, 9} → False := by
  intro a276 a2 a120
  have hc := h.complementary {2, 4, 5, 6} {0, 1, 3} a276 (by decide) (by decide)
  have he : ( {2, 4, 5, 6} : Finset Labels)ᶜ \ {0, 1, 3} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a2 a120

theorem c23512 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {0, 3, 8} → ¬ T {1, 7, 9} → False := by
  intro a276 n20 n63
  have hc := h.complementary {2, 4, 5, 6} {0, 3, 8} a276 (by decide) (by decide)
  have he : ( {2, 4, 5, 6} : Finset Labels)ᶜ \ {0, 3, 8} = {1, 7, 9} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n63)

theorem c23515 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 3, 9} → T {1, 7, 8} → False := by
  intro a276 a21 a62
  have hc := h.complementary {2, 4, 5, 6} {0, 3, 9} a276 (by decide) (by decide)
  have he : ( {2, 4, 5, 6} : Finset Labels)ᶜ \ {0, 3, 9} = {1, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a21 a62

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases064
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases064.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c24148 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 1, 9} → ¬ T {1, 3, 9} → ¬ T {1, 8, 9} → False := by
  intro a280 n8 n49 n64
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {1, 9} {0, 3, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n64 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) ht)

theorem c24151 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a280 a8 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {1, 9} {0, 5, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c24152 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {1, 3, 9} → ¬ T {1, 5, 9} → ¬ T {1, 8, 9} → False := by
  intro a280 n49 n58 n64
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {1, 9} {3, 5, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n58 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) ht)
  · exact n64 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) ht)

theorem c24153 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {1, 3, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a280 a49 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {1, 9} {3, 5, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c24154 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 5} → ¬ T {1, 3, 5} → ¬ T {3, 5, 8} → False := by
  intro a280 n17 n45 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {3, 5} {0, 1, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 5} = {0, 3, 5} by decide)) ht)
  · exact n45 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 5} = {1, 3, 5} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) ht)

theorem c24156 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 5} → ¬ T {1, 3, 5} → ¬ T {3, 5, 9} → False := by
  intro a280 n17 n45 n94
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {3, 5} {0, 1, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 5} = {0, 3, 5} by decide)) ht)
  · exact n45 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 5} = {1, 3, 5} by decide)) ht)
  · exact n94 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 5} = {3, 5, 9} by decide)) ht)

theorem c24170 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 9} → ¬ T {1, 3, 9} → ¬ T {3, 5, 9} → False := by
  intro a280 n21 n49 n94
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {3, 9} {0, 1, 5} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n21 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n94 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) ht)

theorem c24172 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 9} → ¬ T {1, 3, 9} → ¬ T {3, 8, 9} → False := by
  intro a280 n21 n49 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {3, 9} {0, 1, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n21 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c24179 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 5, 8} → T {1, 5, 8} → T {3, 5, 8} → False := by
  intro a280 a29 a57 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {5, 8} {0, 1, 3} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c24180 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a280 n29 n57 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {5, 8} {0, 1, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c24182 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a280 n29 n93 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {5, 8} {0, 3, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c24184 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a280 n57 n93 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {5, 8} {1, 3, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c24204 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {0, 1, 5} → ¬ T {3, 7, 9} → False := by
  intro a281 n4 n99
  have hc := h.complementary {2, 4, 6, 8} {0, 1, 5} a281 (by decide) (by decide)
  have he : ( {2, 4, 6, 8} : Finset Labels)ᶜ \ {0, 1, 5} = {3, 7, 9} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n99)

theorem c24210 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {0, 3, 5} → ¬ T {1, 7, 9} → False := by
  intro a281 n17 n63
  have hc := h.complementary {2, 4, 6, 8} {0, 3, 5} a281 (by decide) (by decide)
  have he : ( {2, 4, 6, 8} : Finset Labels)ᶜ \ {0, 3, 5} = {1, 7, 9} := by decide
  rw [he] at hc
  exact n17 (hc.mpr n63)

theorem c24216 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {0, 5, 7} → ¬ T {1, 3, 9} → False := by
  intro a281 n28 n49
  have hc := h.complementary {2, 4, 6, 8} {0, 5, 7} a281 (by decide) (by decide)
  have he : ( {2, 4, 6, 8} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n49)

theorem c24217 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 5, 7} → T {1, 3, 9} → False := by
  intro a281 a28 a49
  have hc := h.complementary {2, 4, 6, 8} {0, 5, 7} a281 (by decide) (by decide)
  have he : ( {2, 4, 6, 8} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a28 a49

theorem c24219 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 5, 9} → T {1, 3, 7} → False := by
  intro a281 a30 a47
  have hc := h.complementary {2, 4, 6, 8} {0, 5, 9} a281 (by decide) (by decide)
  have he : ( {2, 4, 6, 8} : Finset Labels)ᶜ \ {0, 5, 9} = {1, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a30 a47

theorem c24223 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 1, 3} → T {0, 1, 5} → T {0, 1, 7} → False := by
  intro a281 a2 a4 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {0, 1} {3, 5, 7} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c24241 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 1, 5} → T {0, 3, 5} → T {0, 5, 9} → False := by
  intro a281 a4 a17 a30
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {0, 5} {1, 3, 9} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 5} = {0, 5, 9} by decide)) a30)

theorem c24265 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a281 a2 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {1, 3} {0, 5, 9} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24267 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 1, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a281 a2 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {1, 3} {0, 7, 9} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24277 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {1, 3, 5} → T {1, 5, 7} → T {1, 5, 9} → False := by
  intro a281 a45 a56 a58
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {1, 5} {3, 7, 9} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 5} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 5} = {1, 5, 9} by decide)) a58)

theorem c24285 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {1, 3, 7} → T {1, 5, 7} → T {1, 7, 9} → False := by
  intro a281 a47 a56 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {1, 7} {3, 5, 9} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 7} = {1, 7, 9} by decide)) a63)

theorem c24304 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {0, 3, 7} → ¬ T {1, 3, 7} → ¬ T {3, 7, 9} → False := by
  intro a281 n19 n47 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 8} {3, 7} {0, 1, 9} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n19 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 7} = {0, 3, 7} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 7} = {1, 3, 7} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) ht)

theorem c24319 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → T {0, 5, 7} → T {1, 5, 7} → T {3, 5, 7} → False := by
  intro a281 a28 a56 a92
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 8} {5, 7} {0, 1, 3} a281 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 7} = {0, 5, 7} by decide)) a28)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) a92)

theorem c24343 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 1, 3} → T {5, 7, 8} → False := by
  intro a282 a2 a114
  have hc := h.complementary {2, 4, 6, 9} {0, 1, 3} a282 (by decide) (by decide)
  have he : ( {2, 4, 6, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a2 a114

theorem c24353 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 3, 7} → T {1, 5, 8} → False := by
  intro a282 a19 a57
  have hc := h.complementary {2, 4, 6, 9} {0, 3, 7} a282 (by decide) (by decide)
  have he : ( {2, 4, 6, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a19 a57

theorem c24358 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ T {0, 5, 8} → ¬ T {1, 3, 7} → False := by
  intro a282 n29 n47
  have hc := h.complementary {2, 4, 6, 9} {0, 5, 8} a282 (by decide) (by decide)
  have he : ( {2, 4, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 3, 7} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n47)

theorem c24359 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 5, 8} → T {1, 3, 7} → False := by
  intro a282 a29 a47
  have hc := h.complementary {2, 4, 6, 9} {0, 5, 8} a282 (by decide) (by decide)
  have he : ( {2, 4, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a47

theorem c24365 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 1, 3} → T {0, 1, 5} → T {0, 1, 8} → False := by
  intro a282 a2 a4 a7
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 9} {0, 1} {3, 5, 8} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)

theorem c24375 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 1, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a282 a2 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 9} {0, 3} {1, 7, 8} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c24405 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 8} → False := by
  intro a282 a2 a45 a48
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 9} {1, 3} {0, 5, 8} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)

theorem c24436 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ T {0, 3, 5} → ¬ T {1, 3, 5} → ¬ T {3, 5, 8} → False := by
  intro a282 n17 n45 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 9} {3, 5} {0, 1, 8} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 5} = {0, 3, 5} by decide)) ht)
  · exact n45 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 5} = {1, 3, 5} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) ht)

theorem c24459 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → T {0, 5, 7} → T {1, 5, 7} → T {3, 5, 7} → False := by
  intro a282 a28 a56 a92
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 9} {5, 7} {0, 1, 3} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 7} = {0, 5, 7} by decide)) a28)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) a92)

theorem c24464 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ T {1, 5, 7} → ¬ T {3, 5, 7} → ¬ T {5, 7, 8} → False := by
  intro a282 n56 n92 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 9} {5, 7} {1, 3, 8} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n56 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) ht)
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 7} = {5, 7, 8} by decide)) ht)

theorem c24468 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a282 n29 n57 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 9} {5, 8} {0, 1, 7} a282 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c24515 (h : TenSystem T Q) :
    Q {2, 4, 7, 8} → T {0, 1, 3} → T {0, 3, 6} → T {0, 3, 9} → False := by
  intro a283 a2 a18 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 8} {0, 3} {1, 6, 9} a283 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c24536 (h : TenSystem T Q) :
    Q {2, 4, 7, 8} → ¬ T {0, 1, 9} → ¬ T {0, 3, 9} → ¬ T {0, 6, 9} → False := by
  intro a283 n8 n21 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 7, 8} {0, 9} {1, 3, 6} a283 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) ht)
  · exact n21 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) ht)

theorem c24545 (h : TenSystem T Q) :
    Q {2, 4, 7, 8} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a283 a2 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 8} {1, 3} {0, 5, 9} a283 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24547 (h : TenSystem T Q) :
    Q {2, 4, 7, 8} → T {0, 1, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a283 a2 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 8} {1, 3} {0, 6, 9} a283 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24623 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 1, 3} → T {5, 6, 8} → False := by
  intro a284 a2 a112
  have hc := h.complementary {2, 4, 7, 9} {0, 1, 3} a284 (by decide) (by decide)
  have he : ( {2, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a2 a112

theorem c24626 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 1, 6} → ¬ T {3, 5, 8} → False := by
  intro a284 n5 n93
  have hc := h.complementary {2, 4, 7, 9} {0, 1, 6} a284 (by decide) (by decide)
  have he : ( {2, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n93)

theorem c24632 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 3, 6} → ¬ T {1, 5, 8} → False := by
  intro a284 n18 n57
  have hc := h.complementary {2, 4, 7, 9} {0, 3, 6} a284 (by decide) (by decide)
  have he : ( {2, 4, 7, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {1, 5, 8} := by decide
  rw [he] at hc
  exact n18 (hc.mpr n57)

theorem c24633 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 3, 6} → T {1, 5, 8} → False := by
  intro a284 a18 a57
  have hc := h.complementary {2, 4, 7, 9} {0, 3, 6} a284 (by decide) (by decide)
  have he : ( {2, 4, 7, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a18 a57

theorem c24638 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 3, 6} → False := by
  intro a284 n29 n46
  have hc := h.complementary {2, 4, 7, 9} {0, 5, 8} a284 (by decide) (by decide)
  have he : ( {2, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 3, 6} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n46)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases066
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases066.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c25388 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ T {1, 3, 4} → ¬ T {1, 3, 6} → ¬ T {1, 3, 9} → False := by
  intro a289 n44 n46 n49
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 7, 8} {1, 3} {4, 6, 9} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) ht)

theorem c25408 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ T {0, 1, 9} → ¬ T {1, 3, 9} → ¬ T {1, 6, 9} → False := by
  intro a289 n8 n49 n61
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 7, 8} {1, 9} {0, 3, 6} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n61 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) ht)

theorem c25430 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ T {0, 3, 9} → ¬ T {1, 3, 9} → ¬ T {3, 4, 9} → False := by
  intro a289 n21 n49 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 7, 8} {3, 9} {0, 1, 4} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n21 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) ht)

theorem c25474 (h : TenSystem T Q) :
    Q {2, 5, 7, 9} → ¬ T {0, 3, 8} → ¬ T {1, 4, 6} → False := by
  intro a290 n20 n51
  have hc := h.complementary {2, 5, 7, 9} {0, 3, 8} a290 (by decide) (by decide)
  have he : ( {2, 5, 7, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n51)

theorem c25523 (h : TenSystem T Q) :
    Q {2, 5, 7, 9} → T {0, 1, 3} → T {1, 3, 4} → T {1, 3, 6} → False := by
  intro a290 a2 a44 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 7, 9} {1, 3} {0, 4, 6} a290 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c25579 (h : TenSystem T Q) :
    Q {2, 5, 7, 9} → T {0, 4, 6} → T {1, 4, 6} → T {3, 4, 6} → False := by
  intro a290 a23 a51 a87
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 7, 9} {4, 6} {0, 1, 3} a290 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)

theorem c25590 (h : TenSystem T Q) :
    Q {2, 5, 7, 9} → ¬ T {0, 4, 8} → ¬ T {3, 4, 8} → ¬ T {4, 6, 8} → False := by
  intro a290 n25 n89 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 7, 9} {4, 8} {0, 3, 6} a290 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n89 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 8} = {3, 4, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) ht)

theorem c25603 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 3} → T {4, 6, 7} → False := by
  intro a291 a2 a105
  have hc := h.complementary {2, 5, 8, 9} {0, 1, 3} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a2 a105

theorem c25604 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 1, 4} → ¬ T {3, 6, 7} → False := by
  intro a291 n3 n95
  have hc := h.complementary {2, 5, 8, 9} {0, 1, 4} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {3, 6, 7} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n95)

theorem c25607 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 6} → T {3, 4, 7} → False := by
  intro a291 a5 a88
  have hc := h.complementary {2, 5, 8, 9} {0, 1, 6} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a5 a88

theorem c25613 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 3, 6} → T {1, 4, 7} → False := by
  intro a291 a18 a52
  have hc := h.complementary {2, 5, 8, 9} {0, 3, 6} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {1, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a18 a52

theorem c25616 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 4, 6} → ¬ T {1, 3, 7} → False := by
  intro a291 n23 n47
  have hc := h.complementary {2, 5, 8, 9} {0, 4, 6} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 3, 7} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n47)

theorem c25617 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 4, 6} → T {1, 3, 7} → False := by
  intro a291 a23 a47
  have hc := h.complementary {2, 5, 8, 9} {0, 4, 6} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a23 a47

theorem c25618 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 3, 6} → False := by
  intro a291 n24 n46
  have hc := h.complementary {2, 5, 8, 9} {0, 4, 7} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 6} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n46)

theorem c25619 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 4, 7} → T {1, 3, 6} → False := by
  intro a291 a24 a46
  have hc := h.complementary {2, 5, 8, 9} {0, 4, 7} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 6} := by decide
  rw [he] at hc
  exact hc.mp a24 a46

theorem c25621 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 6, 7} → T {1, 3, 4} → False := by
  intro a291 a31 a44
  have hc := h.complementary {2, 5, 8, 9} {0, 6, 7} a291 (by decide) (by decide)
  have he : ( {2, 5, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 3, 4} := by decide
  rw [he] at hc
  exact hc.mp a31 a44

theorem c25625 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 3} → T {0, 1, 4} → T {0, 1, 7} → False := by
  intro a291 a2 a3 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 8, 9} {0, 1} {3, 4, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c25635 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 3} → T {0, 3, 6} → T {0, 3, 7} → False := by
  intro a291 a2 a18 a19
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 8, 9} {0, 3} {1, 6, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)

theorem c25643 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 4} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a291 a3 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 8, 9} {0, 4} {1, 6, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c25652 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 3, 6} → ¬ T {0, 4, 6} → ¬ T {0, 6, 7} → False := by
  intro a291 n18 n23 n31
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {0, 6} {3, 4, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)
  · exact n23 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) ht)
  · exact n31 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) ht)

theorem c25663 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 3} → T {1, 3, 4} → T {1, 3, 6} → False := by
  intro a291 a2 a44 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 8, 9} {1, 3} {0, 4, 6} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c25667 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 1, 3} → T {1, 3, 6} → T {1, 3, 7} → False := by
  intro a291 a2 a46 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 8, 9} {1, 3} {0, 6, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c25668 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {1, 3, 4} → ¬ T {1, 3, 6} → ¬ T {1, 3, 7} → False := by
  intro a291 n44 n46 n47
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {1, 3} {4, 6, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) ht)

theorem c25702 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 3, 6} → ¬ T {1, 3, 6} → ¬ T {3, 4, 6} → False := by
  intro a291 n18 n46 n87
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {3, 6} {0, 1, 4} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n18 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 6} = {0, 3, 6} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) ht)

theorem c25704 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 3, 6} → ¬ T {1, 3, 6} → ¬ T {3, 6, 7} → False := by
  intro a291 n18 n46 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {3, 6} {0, 1, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n18 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 6} = {0, 3, 6} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

theorem c25708 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {1, 3, 6} → ¬ T {3, 4, 6} → ¬ T {3, 6, 7} → False := by
  intro a291 n46 n87 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {3, 6} {1, 4, 7} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

theorem c25728 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a291 n24 n52 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {4, 7} {0, 1, 6} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c25730 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a291 n24 n88 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {4, 7} {0, 3, 6} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c25735 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → T {0, 6, 7} → T {1, 6, 7} → T {3, 6, 7} → False := by
  intro a291 a31 a59 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 8, 9} {6, 7} {0, 1, 3} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)

theorem c25738 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {0, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a291 n31 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {6, 7} {0, 3, 4} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c25740 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {1, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a291 n59 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 8, 9} {6, 7} {1, 3, 4} a291 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c25756 (h : TenSystem T Q) :
    Q {2, 6, 7, 8} → ¬ T {0, 4, 5} → ¬ T {1, 3, 9} → False := by
  intro a292 n22 n49
  have hc := h.complementary {2, 6, 7, 8} {0, 4, 5} a292 (by decide) (by decide)
  have he : ( {2, 6, 7, 8} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n49)

theorem c25805 (h : TenSystem T Q) :
    Q {2, 6, 7, 8} → T {0, 1, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a292 a2 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 7, 8} {1, 3} {0, 4, 9} a292 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c25807 (h : TenSystem T Q) :
    Q {2, 6, 7, 8} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a292 a2 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 7, 8} {1, 3} {0, 5, 9} a292 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c25859 (h : TenSystem T Q) :
    Q {2, 6, 7, 8} → T {0, 4, 5} → T {1, 4, 5} → T {3, 4, 5} → False := by
  intro a292 a22 a50 a86
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 7, 8} {4, 5} {0, 1, 3} a292 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)

theorem c25883 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → T {0, 1, 3} → T {4, 5, 8} → False := by
  intro a293 a2 a103
  have hc := h.complementary {2, 6, 7, 9} {0, 1, 3} a293 (by decide) (by decide)
  have he : ( {2, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a2 a103

theorem c25885 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → T {0, 1, 4} → T {3, 5, 8} → False := by
  intro a293 a3 a93
  have hc := h.complementary {2, 6, 7, 9} {0, 1, 4} a293 (by decide) (by decide)
  have he : ( {2, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a3 a93

theorem c25900 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 3, 4} → False := by
  intro a293 n29 n44
  have hc := h.complementary {2, 6, 7, 9} {0, 5, 8} a293 (by decide) (by decide)
  have he : ( {2, 6, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 3, 4} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n44)

theorem c26016 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a293 n29 n57 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 6, 7, 9} {5, 8} {0, 1, 4} a293 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c26018 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a293 n29 n93 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 6, 7, 9} {5, 8} {0, 3, 4} a293 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c26023 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 1, 3} → T {4, 5, 7} → False := by
  intro a294 a2 a102
  have hc := h.complementary {2, 6, 8, 9} {0, 1, 3} a294 (by decide) (by decide)
  have he : ( {2, 6, 8, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a2 a102

theorem c26031 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 3, 4} → T {1, 5, 7} → False := by
  intro a294 a16 a56
  have hc := h.complementary {2, 6, 8, 9} {0, 3, 4} a294 (by decide) (by decide)
  have he : ( {2, 6, 8, 9} : Finset Labels)ᶜ \ {0, 3, 4} = {1, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a16 a56

theorem c26038 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 3, 5} → False := by
  intro a294 n24 n45
  have hc := h.complementary {2, 6, 8, 9} {0, 4, 7} a294 (by decide) (by decide)
  have he : ( {2, 6, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 5} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n45)

theorem c26039 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 4, 7} → T {1, 3, 5} → False := by
  intro a294 a24 a45
  have hc := h.complementary {2, 6, 8, 9} {0, 4, 7} a294 (by decide) (by decide)
  have he : ( {2, 6, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 5} := by decide
  rw [he] at hc
  exact hc.mp a24 a45

theorem c26045 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 1, 3} → T {0, 1, 4} → T {0, 1, 7} → False := by
  intro a294 a2 a3 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {0, 1} {3, 4, 7} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c26047 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 1, 3} → T {0, 1, 5} → T {0, 1, 7} → False := by
  intro a294 a2 a4 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {0, 1} {3, 5, 7} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases074
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases074.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c28768 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 1, 8} → ¬ T {1, 2, 8} → ¬ T {1, 5, 8} → False := by
  intro a313 n7 n42 n57
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {1, 8} {0, 2, 5} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n7 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 8} = {0, 1, 8} by decide)) ht)
  · exact n42 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 8} = {1, 2, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 8} = {1, 5, 8} by decide)) ht)

theorem c28776 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 2, 4} → ¬ T {1, 2, 4} → ¬ T {2, 4, 8} → False := by
  intro a313 n10 n38 n74
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {2, 4} {0, 1, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 4} = {0, 2, 4} by decide)) ht)
  · exact n38 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) ht)
  · exact n74 (Eq.mp (congrArg T (show insert (8 : Labels) {2, 4} = {2, 4, 8} by decide)) ht)

theorem c28781 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {1, 2, 4} → T {2, 4, 5} → T {2, 4, 8} → False := by
  intro a313 a38 a71 a74
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {2, 4} {1, 5, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 4} = {2, 4, 8} by decide)) a74)

theorem c28799 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 4, 5} → T {1, 4, 5} → T {2, 4, 5} → False := by
  intro a313 a22 a50 a71
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {4, 5} {0, 1, 2} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)

theorem c28800 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 4, 5} → ¬ T {1, 4, 5} → ¬ T {4, 5, 8} → False := by
  intro a313 n22 n50 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {4, 5} {0, 1, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n50 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)

theorem c28802 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 8} → False := by
  intro a313 n22 n71 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {4, 5} {0, 2, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)

theorem c28804 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {1, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 8} → False := by
  intro a313 n50 n71 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {4, 5} {1, 2, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n50 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)

theorem c28815 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 5, 8} → T {1, 5, 8} → T {2, 5, 8} → False := by
  intro a313 a29 a57 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {5, 8} {0, 1, 2} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)

theorem c28816 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a313 n29 n57 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {5, 8} {0, 1, 4} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c28818 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {2, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a313 n29 n78 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {5, 8} {0, 2, 4} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)

theorem c28823 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 2} → T {4, 5, 7} → False := by
  intro a314 a1 a102
  have hc := h.complementary {3, 6, 8, 9} {0, 1, 2} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a1 a102

theorem c28826 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {0, 1, 5} → ¬ T {2, 4, 7} → False := by
  intro a314 n4 n73
  have hc := h.complementary {3, 6, 8, 9} {0, 1, 5} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 1, 5} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n73)

theorem c28829 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 7} → T {2, 4, 5} → False := by
  intro a314 a6 a71
  have hc := h.complementary {3, 6, 8, 9} {0, 1, 7} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 1, 7} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a6 a71

theorem c28830 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {0, 2, 4} → ¬ T {1, 5, 7} → False := by
  intro a314 n10 n56
  have hc := h.complementary {3, 6, 8, 9} {0, 2, 4} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 5, 7} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n56)

theorem c28836 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {0, 4, 5} → ¬ T {1, 2, 7} → False := by
  intro a314 n22 n41
  have hc := h.complementary {3, 6, 8, 9} {0, 4, 5} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 2, 7} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n41)

theorem c28837 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 4, 5} → T {1, 2, 7} → False := by
  intro a314 a22 a41
  have hc := h.complementary {3, 6, 8, 9} {0, 4, 5} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 2, 7} := by decide
  rw [he] at hc
  exact hc.mp a22 a41

theorem c28838 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 2, 5} → False := by
  intro a314 n24 n39
  have hc := h.complementary {3, 6, 8, 9} {0, 4, 7} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n39)

theorem c28840 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {0, 5, 7} → ¬ T {1, 2, 4} → False := by
  intro a314 n28 n38
  have hc := h.complementary {3, 6, 8, 9} {0, 5, 7} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n38)

theorem c28841 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 5, 7} → T {1, 2, 4} → False := by
  intro a314 a28 a38
  have hc := h.complementary {3, 6, 8, 9} {0, 5, 7} a314 (by decide) (by decide)
  have he : ( {3, 6, 8, 9} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 2, 4} := by decide
  rw [he] at hc
  exact hc.mp a28 a38

theorem c28845 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 7} → False := by
  intro a314 a1 a3 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {0, 1} {2, 4, 7} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c28853 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 2} → T {0, 2, 4} → T {0, 2, 7} → False := by
  intro a314 a1 a10 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {0, 2} {1, 4, 7} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c28855 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 7} → False := by
  intro a314 a1 a11 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {0, 2} {1, 5, 7} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c28887 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 7} → False := by
  intro a314 a1 a39 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {1, 2} {0, 5, 7} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c28891 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 1, 4} → T {1, 2, 4} → T {1, 4, 5} → False := by
  intro a314 a3 a38 a50
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {1, 4} {0, 2, 5} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)

theorem c28924 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {0, 2, 5} → ¬ T {1, 2, 5} → ¬ T {2, 5, 7} → False := by
  intro a314 n11 n39 n77
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 8, 9} {2, 5} {0, 1, 7} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 5} = {0, 2, 5} by decide)) ht)
  · exact n39 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 5} = {1, 2, 5} by decide)) ht)
  · exact n77 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) ht)

theorem c28931 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 2, 7} → T {1, 2, 7} → T {2, 4, 7} → False := by
  intro a314 a13 a41 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {2, 7} {0, 1, 4} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 7} = {2, 4, 7} by decide)) a73)

theorem c28947 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → T {0, 4, 7} → T {1, 4, 7} → T {2, 4, 7} → False := by
  intro a314 a24 a52 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 8, 9} {4, 7} {0, 1, 2} a314 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)

theorem c28963 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 2} → T {4, 5, 6} → False := by
  intro a315 a1 a101
  have hc := h.complementary {3, 7, 8, 9} {0, 1, 2} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a1 a101

theorem c28964 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {2, 5, 6} → False := by
  intro a315 n3 n76
  have hc := h.complementary {3, 7, 8, 9} {0, 1, 4} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 5, 6} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n76)

theorem c28965 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 4} → T {2, 5, 6} → False := by
  intro a315 a3 a76
  have hc := h.complementary {3, 7, 8, 9} {0, 1, 4} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a3 a76

theorem c28966 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 5} → ¬ T {2, 4, 6} → False := by
  intro a315 n4 n72
  have hc := h.complementary {3, 7, 8, 9} {0, 1, 5} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 5} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n72)

theorem c28968 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 6} → ¬ T {2, 4, 5} → False := by
  intro a315 n5 n71
  have hc := h.complementary {3, 7, 8, 9} {0, 1, 6} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 4, 5} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n71)

theorem c28969 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 6} → T {2, 4, 5} → False := by
  intro a315 a5 a71
  have hc := h.complementary {3, 7, 8, 9} {0, 1, 6} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a5 a71

theorem c28971 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 2, 4} → T {1, 5, 6} → False := by
  intro a315 a10 a55
  have hc := h.complementary {3, 7, 8, 9} {0, 2, 4} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a10 a55

theorem c28972 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 2, 5} → ¬ T {1, 4, 6} → False := by
  intro a315 n11 n51
  have hc := h.complementary {3, 7, 8, 9} {0, 2, 5} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n51)

theorem c28975 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 2, 6} → T {1, 4, 5} → False := by
  intro a315 a12 a50
  have hc := h.complementary {3, 7, 8, 9} {0, 2, 6} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a12 a50

theorem c28976 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 4, 5} → ¬ T {1, 2, 6} → False := by
  intro a315 n22 n40
  have hc := h.complementary {3, 7, 8, 9} {0, 4, 5} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 2, 6} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n40)

theorem c28978 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 4, 6} → ¬ T {1, 2, 5} → False := by
  intro a315 n23 n39
  have hc := h.complementary {3, 7, 8, 9} {0, 4, 6} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n39)

theorem c28980 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 5, 6} → ¬ T {1, 2, 4} → False := by
  intro a315 n27 n38
  have hc := h.complementary {3, 7, 8, 9} {0, 5, 6} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n27 (hc.mpr n38)

theorem c28981 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 5, 6} → T {1, 2, 4} → False := by
  intro a315 a27 a38
  have hc := h.complementary {3, 7, 8, 9} {0, 5, 6} a315 (by decide) (by decide)
  have he : ( {3, 7, 8, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {1, 2, 4} := by decide
  rw [he] at hc
  exact hc.mp a27 a38

theorem c28983 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 5} → False := by
  intro a315 a1 a3 a4
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {0, 1} {2, 4, 5} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)

theorem c28985 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 6} → False := by
  intro a315 a1 a3 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {0, 1} {2, 4, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c28988 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 1, 5} → ¬ T {0, 1, 6} → False := by
  intro a315 n3 n4 n5
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {0, 1} {4, 5, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) ht)
  · exact n4 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) ht)
  · exact n5 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) ht)

theorem c28995 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 6} → False := by
  intro a315 a1 a11 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {0, 2} {1, 5, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c28998 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 4, 5} → False := by
  intro a315 n3 n10 n22
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {0, 4} {1, 2, 5} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)

theorem c29001 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → T {0, 1, 4} → T {0, 2, 4} → T {0, 4, 6} → False := by
  intro a315 a3 a10 a23
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 7, 8, 9} {0, 4} {1, 2, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)

theorem c29002 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {0, 1, 4} → ¬ T {0, 4, 5} → ¬ T {0, 4, 6} → False := by
  intro a315 n3 n22 n23
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 7, 8, 9} {0, 4} {1, 5, 6} a315 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n22 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) ht)
  · exact n23 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

