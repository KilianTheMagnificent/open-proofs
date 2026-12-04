import Mathlib
import OpenProofs.Lib.BorsukImported.Part01

/-!
Proof sources adapted from openai/math, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, under Apache 2.0.
Individual source links and notices are retained below.

The original files are grouped in dependency order, with a section around each
file to preserve command scope. Local aliases are expanded, conditional lemma
names are updated, and the signed-vertex equivalence has a distinct name.
The sphere rotation homeomorphism is constructed directly.
-/

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases069
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases069.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c27117 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {1, 2, 9} → T {2, 5, 9} → T {2, 7, 9} → False := by
  intro a301 a43 a79 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {2, 9} {1, 5, 7} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c27122 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ T {0, 5, 7} → ¬ T {2, 5, 7} → ¬ T {5, 7, 9} → False := by
  intro a301 n28 n77 n115
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 8} {5, 7} {0, 2, 9} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n28 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 7} = {0, 5, 7} by decide)) ht)
  · exact n77 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 7} = {2, 5, 7} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) ht)

theorem c27135 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 7, 9} → T {1, 7, 9} → T {2, 7, 9} → False := by
  intro a301 a35 a63 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {7, 9} {0, 1, 2} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)

theorem c27143 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 1, 2} → T {5, 7, 8} → False := by
  intro a302 a1 a114
  have hc := h.complementary {3, 4, 6, 9} {0, 1, 2} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a1 a114

theorem c27151 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 2, 5} → T {1, 7, 8} → False := by
  intro a302 a11 a62
  have hc := h.complementary {3, 4, 6, 9} {0, 2, 5} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {1, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a11 a62

theorem c27152 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {0, 2, 7} → ¬ T {1, 5, 8} → False := by
  intro a302 n13 n57
  have hc := h.complementary {3, 4, 6, 9} {0, 2, 7} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 5, 8} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n57)

theorem c27155 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 2, 8} → T {1, 5, 7} → False := by
  intro a302 a14 a56
  have hc := h.complementary {3, 4, 6, 9} {0, 2, 8} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a14 a56

theorem c27158 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {0, 5, 8} → ¬ T {1, 2, 7} → False := by
  intro a302 n29 n41
  have hc := h.complementary {3, 4, 6, 9} {0, 5, 8} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 7} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n41)

theorem c27159 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 5, 8} → T {1, 2, 7} → False := by
  intro a302 a29 a41
  have hc := h.complementary {3, 4, 6, 9} {0, 5, 8} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a41

theorem c27160 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {0, 7, 8} → ¬ T {1, 2, 5} → False := by
  intro a302 n34 n39
  have hc := h.complementary {3, 4, 6, 9} {0, 7, 8} a302 (by decide) (by decide)
  have he : ( {3, 4, 6, 9} : Finset Labels)ᶜ \ {0, 7, 8} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n34 (hc.mpr n39)

theorem c27171 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 7} → False := by
  intro a302 a1 a11 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 9} {0, 2} {1, 5, 7} a302 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c27175 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 1, 2} → T {0, 2, 7} → T {0, 2, 8} → False := by
  intro a302 a1 a13 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 9} {0, 2} {1, 7, 8} a302 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c27176 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {0, 2, 5} → ¬ T {0, 2, 7} → ¬ T {0, 2, 8} → False := by
  intro a302 n11 n13 n14
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 9} {0, 2} {5, 7, 8} a302 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) ht)
  · exact n13 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) ht)
  · exact n14 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) ht)

theorem c27205 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 8} → False := by
  intro a302 a1 a39 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 9} {1, 2} {0, 5, 8} a302 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c27267 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → T {0, 5, 8} → T {1, 5, 8} → T {2, 5, 8} → False := by
  intro a302 a29 a57 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 9} {5, 8} {0, 1, 2} a302 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)

theorem c27268 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a302 n29 n57 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 9} {5, 8} {0, 1, 7} a302 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c27292 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → ¬ T {0, 2, 6} → ¬ T {1, 5, 9} → False := by
  intro a303 n12 n58
  have hc := h.complementary {3, 4, 7, 8} {0, 2, 6} a303 (by decide) (by decide)
  have he : ( {3, 4, 7, 8} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 5, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n58)

theorem c27300 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → ¬ T {0, 6, 9} → ¬ T {1, 2, 5} → False := by
  intro a303 n33 n39
  have hc := h.complementary {3, 4, 7, 8} {0, 6, 9} a303 (by decide) (by decide)
  have he : ( {3, 4, 7, 8} : Finset Labels)ᶜ \ {0, 6, 9} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n33 (hc.mpr n39)

theorem c27311 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 6} → False := by
  intro a303 a1 a11 a12
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 8} {0, 2} {1, 5, 6} a303 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)

theorem c27315 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 9} → False := by
  intro a303 a1 a12 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 8} {0, 2} {1, 6, 9} a303 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c27328 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 6, 9} → False := by
  intro a303 n5 n12 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 8} {0, 6} {1, 2, 9} a303 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 6} = {0, 6, 9} by decide)) ht)

theorem c27335 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → T {0, 1, 9} → T {0, 2, 9} → T {0, 5, 9} → False := by
  intro a303 a8 a15 a30
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 8} {0, 9} {1, 2, 5} a303 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) a30)

theorem c27347 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a303 a1 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 8} {1, 2} {0, 6, 9} a303 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c27351 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → T {0, 1, 5} → T {1, 2, 5} → T {1, 5, 6} → False := by
  intro a303 a4 a39 a55
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 8} {1, 5} {0, 2, 6} a303 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)

theorem c27423 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 2} → T {5, 6, 8} → False := by
  intro a304 a1 a112
  have hc := h.complementary {3, 4, 7, 9} {0, 1, 2} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a1 a112

theorem c27424 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 5} → ¬ T {2, 6, 8} → False := by
  intro a304 n4 n81
  have hc := h.complementary {3, 4, 7, 9} {0, 1, 5} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 5} = {2, 6, 8} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n81)

theorem c27426 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 6} → ¬ T {2, 5, 8} → False := by
  intro a304 n5 n78
  have hc := h.complementary {3, 4, 7, 9} {0, 1, 6} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 5, 8} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n78)

theorem c27427 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 6} → T {2, 5, 8} → False := by
  intro a304 a5 a78
  have hc := h.complementary {3, 4, 7, 9} {0, 1, 6} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a5 a78

theorem c27428 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 8} → ¬ T {2, 5, 6} → False := by
  intro a304 n7 n76
  have hc := h.complementary {3, 4, 7, 9} {0, 1, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 1, 8} = {2, 5, 6} := by decide
  rw [he] at hc
  exact n7 (hc.mpr n76)

theorem c27433 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 2, 6} → T {1, 5, 8} → False := by
  intro a304 a12 a57
  have hc := h.complementary {3, 4, 7, 9} {0, 2, 6} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a57

theorem c27434 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 2, 8} → ¬ T {1, 5, 6} → False := by
  intro a304 n14 n55
  have hc := h.complementary {3, 4, 7, 9} {0, 2, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 5, 6} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n55)

theorem c27435 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 2, 8} → T {1, 5, 6} → False := by
  intro a304 a14 a55
  have hc := h.complementary {3, 4, 7, 9} {0, 2, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a14 a55

theorem c27437 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 5, 6} → T {1, 2, 8} → False := by
  intro a304 a27 a42
  have hc := h.complementary {3, 4, 7, 9} {0, 5, 6} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {1, 2, 8} := by decide
  rw [he] at hc
  exact hc.mp a27 a42

theorem c27438 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 2, 6} → False := by
  intro a304 n29 n40
  have hc := h.complementary {3, 4, 7, 9} {0, 5, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 6} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n40)

theorem c27439 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 5, 8} → T {1, 2, 6} → False := by
  intro a304 a29 a40
  have hc := h.complementary {3, 4, 7, 9} {0, 5, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 6} := by decide
  rw [he] at hc
  exact hc.mp a29 a40

theorem c27440 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 6, 8} → ¬ T {1, 2, 5} → False := by
  intro a304 n32 n39
  have hc := h.complementary {3, 4, 7, 9} {0, 6, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 6, 8} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n32 (hc.mpr n39)

theorem c27441 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 6, 8} → T {1, 2, 5} → False := by
  intro a304 a32 a39
  have hc := h.complementary {3, 4, 7, 9} {0, 6, 8} a304 (by decide) (by decide)
  have he : ( {3, 4, 7, 9} : Finset Labels)ᶜ \ {0, 6, 8} = {1, 2, 5} := by decide
  rw [he] at hc
  exact hc.mp a32 a39

theorem c27447 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 2} → T {0, 1, 6} → T {0, 1, 8} → False := by
  intro a304 a1 a5 a7
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 9} {0, 1} {2, 6, 8} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)

theorem c27466 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 5, 6} → False := by
  intro a304 n5 n12 n27
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {0, 6} {1, 2, 5} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n27 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) ht)

theorem c27468 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 6, 8} → False := by
  intro a304 n5 n12 n32
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {0, 6} {1, 2, 8} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n32 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) ht)

theorem c27478 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {0, 1, 8} → ¬ T {0, 5, 8} → ¬ T {0, 6, 8} → False := by
  intro a304 n7 n29 n32
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {0, 8} {1, 5, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n7 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 8} = {0, 1, 8} by decide)) ht)
  · exact n29 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) ht)
  · exact n32 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) ht)

theorem c27479 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 8} → T {0, 5, 8} → T {0, 6, 8} → False := by
  intro a304 a7 a29 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 9} {0, 8} {1, 5, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 8} = {0, 1, 8} by decide)) a7)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c27481 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 2, 8} → T {0, 5, 8} → T {0, 6, 8} → False := by
  intro a304 a14 a29 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 9} {0, 8} {2, 5, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 8} = {0, 2, 8} by decide)) a14)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c27483 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 6} → False := by
  intro a304 a1 a39 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 9} {1, 2} {0, 5, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c27487 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 8} → False := by
  intro a304 a1 a40 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 9} {1, 2} {0, 6, 8} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c27488 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {1, 2, 5} → ¬ T {1, 2, 6} → ¬ T {1, 2, 8} → False := by
  intro a304 n39 n40 n42
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 7, 9} {1, 2} {5, 6, 8} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n39 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n42 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) ht)

theorem c27491 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → T {0, 1, 5} → T {1, 2, 5} → T {1, 5, 6} → False := by
  intro a304 a4 a39 a55
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 7, 9} {1, 5} {0, 2, 6} a304 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases071
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases071.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c27873 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {0, 2, 4} → T {0, 2, 9} → False := by
  intro a307 a1 a10 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {0, 2} {1, 4, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c27875 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {0, 2, 7} → T {0, 2, 9} → False := by
  intro a307 a1 a13 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {0, 2} {1, 7, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c27878 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 1, 4} → ¬ T {0, 2, 4} → ¬ T {0, 4, 7} → False := by
  intro a307 n3 n10 n24
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {0, 4} {1, 2, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n3 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 4} = {0, 1, 4} by decide)) ht)
  · exact n10 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) ht)
  · exact n24 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) ht)

theorem c27901 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a307 a15 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {0, 9} {2, 4, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c27905 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a307 a1 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {1, 2} {0, 4, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c27907 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a307 a1 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {1, 2} {0, 7, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c27928 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 1, 9} → ¬ T {1, 2, 9} → ¬ T {1, 7, 9} → False := by
  intro a307 n8 n43 n63
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {1, 9} {0, 2, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n63 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) ht)

theorem c27931 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 1, 9} → T {1, 4, 9} → T {1, 7, 9} → False := by
  intro a307 a8 a54 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {1, 9} {0, 4, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)

theorem c27947 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 2, 7} → T {2, 4, 7} → T {2, 7, 9} → False := by
  intro a307 a13 a73 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {2, 7} {0, 4, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 7} = {2, 7, 9} by decide)) a84)

theorem c27950 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 2, 9} → ¬ T {1, 2, 9} → ¬ T {2, 4, 9} → False := by
  intro a307 n15 n43 n75
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {2, 9} {0, 1, 4} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) ht)

theorem c27952 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 2, 9} → ¬ T {1, 2, 9} → ¬ T {2, 7, 9} → False := by
  intro a307 n15 n43 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {2, 9} {0, 1, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) ht)

theorem c27955 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 2, 9} → T {2, 4, 9} → T {2, 7, 9} → False := by
  intro a307 a15 a75 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {2, 9} {0, 4, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c27959 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 4, 7} → T {1, 4, 7} → T {2, 4, 7} → False := by
  intro a307 a24 a52 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {4, 7} {0, 1, 2} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)

theorem c27960 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {1, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a307 n24 n52 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {4, 7} {0, 1, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c27964 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {1, 4, 7} → ¬ T {2, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a307 n52 n73 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {4, 7} {1, 2, 9} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c27967 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → T {0, 4, 9} → T {1, 4, 9} → T {2, 4, 9} → False := by
  intro a307 a26 a54 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 8} {4, 9} {0, 1, 2} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)

theorem c27970 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {0, 4, 9} → ¬ T {2, 4, 9} → ¬ T {4, 7, 9} → False := by
  intro a307 n26 n75 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 6, 8} {4, 9} {0, 2, 7} a307 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n26 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)

theorem c27983 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → T {0, 1, 2} → T {4, 7, 8} → False := by
  intro a308 a1 a108
  have hc := h.complementary {3, 5, 6, 9} {0, 1, 2} a308 (by decide) (by decide)
  have he : ( {3, 5, 6, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a1 a108

theorem c28015 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → T {0, 1, 2} → T {0, 2, 7} → T {0, 2, 8} → False := by
  intro a308 a1 a13 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 9} {0, 2} {1, 7, 8} a308 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c28047 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 8} → False := by
  intro a308 a1 a41 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 9} {1, 2} {0, 7, 8} a308 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c28083 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → T {0, 2, 7} → T {1, 2, 7} → T {2, 4, 7} → False := by
  intro a308 a13 a41 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 9} {2, 7} {0, 1, 4} a308 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 7} = {2, 4, 7} by decide)) a73)

theorem c28099 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → T {0, 4, 7} → T {1, 4, 7} → T {2, 4, 7} → False := by
  intro a308 a24 a52 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 6, 9} {4, 7} {0, 1, 2} a308 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)

theorem c28123 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 2} → T {4, 6, 9} → False := by
  intro a309 a1 a107
  have hc := h.complementary {3, 5, 7, 8} {0, 1, 2} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a107

theorem c28124 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 1, 4} → ¬ T {2, 6, 9} → False := by
  intro a309 n3 n82
  have hc := h.complementary {3, 5, 7, 8} {0, 1, 4} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 6, 9} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n82)

theorem c28128 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 1, 9} → ¬ T {2, 4, 6} → False := by
  intro a309 n8 n72
  have hc := h.complementary {3, 5, 7, 8} {0, 1, 9} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n72)

theorem c28129 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 9} → T {2, 4, 6} → False := by
  intro a309 a8 a72
  have hc := h.complementary {3, 5, 7, 8} {0, 1, 9} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a8 a72

theorem c28130 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 2, 4} → ¬ T {1, 6, 9} → False := by
  intro a309 n10 n61
  have hc := h.complementary {3, 5, 7, 8} {0, 2, 4} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 6, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n61)

theorem c28131 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 2, 4} → T {1, 6, 9} → False := by
  intro a309 a10 a61
  have hc := h.complementary {3, 5, 7, 8} {0, 2, 4} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a10 a61

theorem c28134 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 2, 9} → ¬ T {1, 4, 6} → False := by
  intro a309 n15 n51
  have hc := h.complementary {3, 5, 7, 8} {0, 2, 9} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n15 (hc.mpr n51)

theorem c28135 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 2, 9} → T {1, 4, 6} → False := by
  intro a309 a15 a51
  have hc := h.complementary {3, 5, 7, 8} {0, 2, 9} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {1, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a15 a51

theorem c28136 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 4, 6} → ¬ T {1, 2, 9} → False := by
  intro a309 n23 n43
  have hc := h.complementary {3, 5, 7, 8} {0, 4, 6} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 2, 9} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n43)

theorem c28137 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 4, 6} → T {1, 2, 9} → False := by
  intro a309 a23 a43
  have hc := h.complementary {3, 5, 7, 8} {0, 4, 6} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 2, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a43

theorem c28140 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 6, 9} → ¬ T {1, 2, 4} → False := by
  intro a309 n33 n38
  have hc := h.complementary {3, 5, 7, 8} {0, 6, 9} a309 (by decide) (by decide)
  have he : ( {3, 5, 7, 8} : Finset Labels)ᶜ \ {0, 6, 9} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n33 (hc.mpr n38)

theorem c28143 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 6} → False := by
  intro a309 a1 a3 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {0, 1} {2, 4, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c28153 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 2} → T {0, 2, 4} → T {0, 2, 9} → False := by
  intro a309 a1 a10 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {0, 2} {1, 4, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c28156 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 2, 4} → ¬ T {0, 2, 6} → ¬ T {0, 2, 9} → False := by
  intro a309 n10 n12 n15
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 7, 8} {0, 2} {4, 6, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n10 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) ht)

theorem c28179 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 9} → T {0, 4, 9} → T {0, 6, 9} → False := by
  intro a309 a8 a26 a33
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {0, 9} {1, 4, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)

theorem c28181 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 6, 9} → False := by
  intro a309 a15 a26 a33
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {0, 9} {2, 4, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)

theorem c28183 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 6} → False := by
  intro a309 a1 a38 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 2} {0, 4, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c28185 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a309 a1 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 2} {0, 4, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c28187 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a309 a1 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 2} {0, 6, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c28191 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 4} → T {1, 2, 4} → T {1, 4, 6} → False := by
  intro a309 a3 a38 a51
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 4} {0, 2, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)

theorem c28195 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {0, 1, 4} → T {1, 4, 6} → T {1, 4, 9} → False := by
  intro a309 a3 a51 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 4} {0, 6, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) a54)

theorem c28197 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → T {1, 2, 4} → T {1, 4, 6} → T {1, 4, 9} → False := by
  intro a309 a38 a51 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 7, 8} {1, 4} {2, 6, 9} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) a54)

theorem c28208 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {0, 1, 9} → ¬ T {1, 2, 9} → ¬ T {1, 6, 9} → False := by
  intro a309 n8 n43 n61
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 7, 8} {1, 9} {0, 2, 6} a309 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n61 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases004
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases004.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c312 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {0, 3, 8, 9} → False := by
  intro a181 n133 n154 n174 n178 n183 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 6, 9} {0, 3, 9} a181 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n133 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact n154 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n174 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n178 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n183 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 3, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n184 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c313 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {0, 3, 9} → False := by
  intro a183 n21
  exact n21 (h.down {0, 3, 7, 9} {0, 3, 9} a183 (by decide) (by decide))

theorem c314 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {0, 3, 8, 9} → False := by
  intro a183 n133 n154 n174 n178 n181 n184
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 7, 9} {0, 3, 9} a183 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n133 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact n154 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 3, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n174 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 3, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n178 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 3, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n181 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 3, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n184 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 3, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c317 (h : TenSystem T Q) :
    T {0, 4, 5} → ¬ Q {0, 1, 4, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 5, 9} → False := by
  intro a22 n134 n155 n170 n185 n186 n187 n188
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 4, 5} a22
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n134 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 5} = {0, 1, 4, 5} by decide)) hS)
  · exact n155 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 5} = {0, 2, 4, 5} by decide)) hS)
  · exact n170 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 5} = {0, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 5} = {0, 4, 5, 6} by decide)) hS)
  · exact n186 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 5} = {0, 4, 5, 7} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 5} = {0, 4, 5, 8} by decide)) hS)
  · exact n188 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 5} = {0, 4, 5, 9} by decide)) hS)

theorem c318 (h : TenSystem T Q) :
    Q {0, 1, 4, 5} → ¬ T {0, 4, 5} → False := by
  intro a134 n22
  exact n22 (h.down {0, 1, 4, 5} {0, 4, 5} a134 (by decide) (by decide))

theorem c322 (h : TenSystem T Q) :
    Q {0, 3, 4, 5} → ¬ T {0, 4, 5} → False := by
  intro a170 n22
  exact n22 (h.down {0, 3, 4, 5} {0, 4, 5} a170 (by decide) (by decide))

theorem c324 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ T {0, 4, 5} → False := by
  intro a185 n22
  exact n22 (h.down {0, 4, 5, 6} {0, 4, 5} a185 (by decide) (by decide))

theorem c326 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → ¬ T {0, 4, 5} → False := by
  intro a186 n22
  exact n22 (h.down {0, 4, 5, 7} {0, 4, 5} a186 (by decide) (by decide))

theorem c327 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → ¬ Q {0, 1, 4, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 5, 9} → False := by
  intro a186 n134 n155 n170 n185 n187 n188
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 7} {0, 4, 5} a186 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n134 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 5} = {0, 1, 4, 5} by decide)) hS)
  · exact n155 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 5} = {0, 2, 4, 5} by decide)) hS)
  · exact n170 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 5} = {0, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 5} = {0, 4, 5, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n187 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 5} = {0, 4, 5, 8} by decide)) hS)
  · exact n188 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 5} = {0, 4, 5, 9} by decide)) hS)

theorem c328 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {0, 4, 5} → False := by
  intro a187 n22
  exact n22 (h.down {0, 4, 5, 8} {0, 4, 5} a187 (by decide) (by decide))

theorem c329 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ Q {0, 1, 4, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 3, 4, 5} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 5, 9} → False := by
  intro a187 n134 n155 n170 n185 n186 n188
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 8} {0, 4, 5} a187 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n134 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 5} = {0, 1, 4, 5} by decide)) hS)
  · exact n155 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 5} = {0, 2, 4, 5} by decide)) hS)
  · exact n170 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 5} = {0, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 5} = {0, 4, 5, 6} by decide)) hS)
  · exact n186 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 5} = {0, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n188 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 5} = {0, 4, 5, 9} by decide)) hS)

theorem c332 (h : TenSystem T Q) :
    T {0, 4, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 6, 9} → False := by
  intro a23 n135 n156 n171 n185 n189 n190 n191
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 4, 6} a23
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n135 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n156 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n189 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 6} = {0, 4, 6, 7} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 6} = {0, 4, 6, 8} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 6} = {0, 4, 6, 9} by decide)) hS)

theorem c334 (h : TenSystem T Q) :
    Q {0, 1, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 6, 9} → False := by
  intro a135 n156 n171 n185 n189 n190 n191
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 4, 6} {0, 4, 6} a135 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n156 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n189 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 6} = {0, 4, 6, 7} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 6} = {0, 4, 6, 8} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 6} = {0, 4, 6, 9} by decide)) hS)

theorem c336 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 6, 9} → False := by
  intro a156 n135 n171 n185 n189 n190 n191
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 4, 6} {0, 4, 6} a156 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n135 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n171 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n189 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 6} = {0, 4, 6, 7} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 6} = {0, 4, 6, 8} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 6} = {0, 4, 6, 9} by decide)) hS)

theorem c338 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 6, 9} → False := by
  intro a171 n135 n156 n185 n189 n190 n191
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 4, 6} {0, 4, 6} a171 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n135 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n156 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n189 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 6} = {0, 4, 6, 7} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 6} = {0, 4, 6, 8} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 6} = {0, 4, 6, 9} by decide)) hS)

theorem c339 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ T {0, 4, 6} → False := by
  intro a185 n23
  exact n23 (h.down {0, 4, 5, 6} {0, 4, 6} a185 (by decide) (by decide))

theorem c340 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 6, 9} → False := by
  intro a185 n135 n156 n171 n189 n190 n191
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 6} {0, 4, 6} a185 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n135 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n156 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n189 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 6} = {0, 4, 6, 7} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 6} = {0, 4, 6, 8} by decide)) hS)
  · exact n191 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 6} = {0, 4, 6, 9} by decide)) hS)

theorem c341 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {0, 4, 6} → False := by
  intro a189 n23
  exact n23 (h.down {0, 4, 6, 7} {0, 4, 6} a189 (by decide) (by decide))

theorem c344 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ Q {0, 1, 4, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 6, 9} → False := by
  intro a190 n135 n156 n171 n185 n189 n191
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 8} {0, 4, 6} a190 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n135 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact n156 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n171 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n185 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n189 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 6} = {0, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n191 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 6} = {0, 4, 6, 9} by decide)) hS)

theorem c347 (h : TenSystem T Q) :
    T {0, 4, 7} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 7, 9} → False := by
  intro a24 n136 n157 n172 n186 n189 n192 n193
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 4, 7} a24
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n136 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 7} = {0, 1, 4, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n186 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact n189 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n192 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 7} = {0, 4, 7, 8} by decide)) hS)
  · exact n193 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 7} = {0, 4, 7, 9} by decide)) hS)

theorem c348 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {0, 4, 7} → False := by
  intro a136 n24
  exact n24 (h.down {0, 1, 4, 7} {0, 4, 7} a136 (by decide) (by decide))

theorem c350 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {0, 4, 7} → False := by
  intro a157 n24
  exact n24 (h.down {0, 2, 4, 7} {0, 4, 7} a157 (by decide) (by decide))

theorem c352 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ T {0, 4, 7} → False := by
  intro a172 n24
  exact n24 (h.down {0, 3, 4, 7} {0, 4, 7} a172 (by decide) (by decide))

theorem c356 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {0, 4, 7} → False := by
  intro a189 n24
  exact n24 (h.down {0, 4, 6, 7} {0, 4, 7} a189 (by decide) (by decide))

theorem c357 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 7, 9} → False := by
  intro a189 n136 n157 n172 n186 n192 n193
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 7} {0, 4, 7} a189 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n136 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 7} = {0, 1, 4, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n186 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n192 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 7} = {0, 4, 7, 8} by decide)) hS)
  · exact n193 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 7} = {0, 4, 7, 9} by decide)) hS)

theorem c359 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 7, 9} → False := by
  intro a192 n136 n157 n172 n186 n189 n193
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 7, 8} {0, 4, 7} a192 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n136 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 7} = {0, 1, 4, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n186 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact n189 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n193 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 7} = {0, 4, 7, 9} by decide)) hS)

theorem c360 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {0, 4, 7} → False := by
  intro a193 n24
  exact n24 (h.down {0, 4, 7, 9} {0, 4, 7} a193 (by decide) (by decide))

theorem c361 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ Q {0, 1, 4, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 4, 7, 8} → False := by
  intro a193 n136 n157 n172 n186 n189 n192
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 7, 9} {0, 4, 7} a193 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n136 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 7} = {0, 1, 4, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n172 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n186 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact n189 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n192 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 4, 7} = {0, 4, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c362 (h : TenSystem T Q) :
    T {0, 4, 8} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 8, 9} → False := by
  intro a25 n137 n158 n173 n187 n190 n192 n194
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 4, 8} a25
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n137 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 8} = {0, 1, 4, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n187 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n192 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n194 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 8} = {0, 4, 8, 9} by decide)) hS)

theorem c369 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {0, 4, 8} → False := by
  intro a187 n25
  exact n25 (h.down {0, 4, 5, 8} {0, 4, 8} a187 (by decide) (by decide))

theorem c370 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 8, 9} → False := by
  intro a187 n137 n158 n173 n190 n192 n194
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 8} {0, 4, 8} a187 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n137 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 8} = {0, 1, 4, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n190 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n192 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n194 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 8} = {0, 4, 8, 9} by decide)) hS)

theorem c372 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 7, 8} → ¬ Q {0, 4, 8, 9} → False := by
  intro a190 n137 n158 n173 n187 n192 n194
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 8} {0, 4, 8} a190 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n137 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 8} = {0, 1, 4, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n187 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n192 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n194 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 8} = {0, 4, 8, 9} by decide)) hS)

theorem c374 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 8, 9} → False := by
  intro a192 n137 n158 n173 n187 n190 n194
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 7, 8} {0, 4, 8} a192 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n137 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 8} = {0, 1, 4, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n187 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n194 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 4, 8} = {0, 4, 8, 9} by decide)) hS)

theorem c376 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ Q {0, 1, 4, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 4, 7, 8} → False := by
  intro a194 n137 n158 n173 n187 n190 n192
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 8, 9} {0, 4, 8} a194 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n137 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 4, 8} = {0, 1, 4, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 4, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n173 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n187 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 4, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 4, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n192 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 4, 8} = {0, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c380 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {0, 4, 9} → False := by
  intro a159 n26
  exact n26 (h.down {0, 2, 4, 9} {0, 4, 9} a159 (by decide) (by decide))

theorem c382 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {0, 4, 9} → False := by
  intro a174 n26
  exact n26 (h.down {0, 3, 4, 9} {0, 4, 9} a174 (by decide) (by decide))

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases005
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases005.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c388 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {0, 4, 9} → False := by
  intro a193 n26
  exact n26 (h.down {0, 4, 7, 9} {0, 4, 9} a193 (by decide) (by decide))

theorem c392 (h : TenSystem T Q) :
    T {0, 5, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 2, 5, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 6, 9} → False := by
  intro a27 n139 n160 n175 n185 n195 n196 n197
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 5, 6} a27
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n139 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact n160 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 6} = {0, 2, 5, 6} by decide)) hS)
  · exact n175 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact n185 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n195 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 6} = {0, 5, 6, 7} by decide)) hS)
  · exact n196 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 6} = {0, 5, 6, 8} by decide)) hS)
  · exact n197 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 6} = {0, 5, 6, 9} by decide)) hS)

theorem c402 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → ¬ Q {0, 1, 5, 6} → ¬ Q {0, 2, 5, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 6, 9} → False := by
  intro a195 n139 n160 n175 n185 n196 n197
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 6, 7} {0, 5, 6} a195 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n139 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact n160 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 6} = {0, 2, 5, 6} by decide)) hS)
  · exact n175 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact n185 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 6} = {0, 5, 6, 8} by decide)) hS)
  · exact n197 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 6} = {0, 5, 6, 9} by decide)) hS)

theorem c403 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {0, 5, 6} → False := by
  intro a196 n27
  exact n27 (h.down {0, 5, 6, 8} {0, 5, 6} a196 (by decide) (by decide))

theorem c407 (h : TenSystem T Q) :
    T {0, 5, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 7, 9} → False := by
  intro a28 n140 n161 n176 n186 n195 n198 n199
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 5, 7} a28
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n140 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n186 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n195 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n198 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 7} = {0, 5, 7, 8} by decide)) hS)
  · exact n199 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 7} = {0, 5, 7, 9} by decide)) hS)

theorem c415 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 7, 9} → False := by
  intro a186 n140 n161 n176 n195 n198 n199
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 7} {0, 5, 7} a186 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n140 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n195 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n198 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 7} = {0, 5, 7, 8} by decide)) hS)
  · exact n199 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 7} = {0, 5, 7, 9} by decide)) hS)

theorem c417 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 7, 9} → False := by
  intro a195 n140 n161 n176 n186 n198 n199
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 6, 7} {0, 5, 7} a195 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n140 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n186 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n198 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 7} = {0, 5, 7, 8} by decide)) hS)
  · exact n199 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 7} = {0, 5, 7, 9} by decide)) hS)

theorem c421 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → ¬ Q {0, 1, 5, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 5, 7, 8} → False := by
  intro a199 n140 n161 n176 n186 n195 n198
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 7, 9} {0, 5, 7} a199 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n140 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n176 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n186 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n195 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n198 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 7} = {0, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c422 (h : TenSystem T Q) :
    T {0, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a29 n141 n162 n177 n187 n196 n198 n200
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 5, 8} a29
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c424 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a141 n162 n177 n187 n196 n198 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 5, 8} {0, 5, 8} a141 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c426 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a162 n141 n177 n187 n196 n198 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 5, 8} {0, 5, 8} a162 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c427 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {0, 5, 8} → False := by
  intro a177 n29
  exact n29 (h.down {0, 3, 5, 8} {0, 5, 8} a177 (by decide) (by decide))

theorem c428 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a177 n141 n162 n187 n196 n198 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 5, 8} {0, 5, 8} a177 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c429 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {0, 5, 8} → False := by
  intro a187 n29
  exact n29 (h.down {0, 4, 5, 8} {0, 5, 8} a187 (by decide) (by decide))

theorem c430 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a187 n141 n162 n177 n196 n198 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 8} {0, 5, 8} a187 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c431 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {0, 5, 8} → False := by
  intro a196 n29
  exact n29 (h.down {0, 5, 6, 8} {0, 5, 8} a196 (by decide) (by decide))

theorem c432 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a196 n141 n162 n177 n187 n198 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 6, 8} {0, 5, 8} a196 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c434 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 8, 9} → False := by
  intro a198 n141 n162 n177 n187 n196 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 7, 8} {0, 5, 8} a198 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n200 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 5, 8} = {0, 5, 8, 9} by decide)) hS)

theorem c435 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {0, 5, 8} → False := by
  intro a200 n29
  exact n29 (h.down {0, 5, 8, 9} {0, 5, 8} a200 (by decide) (by decide))

theorem c436 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ Q {0, 1, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 5, 7, 8} → False := by
  intro a200 n141 n162 n177 n187 n196 n198
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 8, 9} {0, 5, 8} a200 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n141 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n177 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n187 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n196 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n198 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c445 (h : TenSystem T Q) :
    Q {0, 4, 5, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {0, 5, 7, 9} → ¬ Q {0, 5, 8, 9} → False := by
  intro a188 n142 n163 n178 n197 n199 n200
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 9} {0, 5, 9} a188 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n142 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n178 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n197 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 9} = {0, 5, 6, 9} by decide)) hS)
  · exact n199 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 9} = {0, 5, 7, 9} by decide)) hS)
  · exact n200 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 5, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c448 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → ¬ T {0, 5, 9} → False := by
  intro a199 n30
  exact n30 (h.down {0, 5, 7, 9} {0, 5, 9} a199 (by decide) (by decide))

theorem c450 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {0, 5, 9} → False := by
  intro a200 n30
  exact n30 (h.down {0, 5, 8, 9} {0, 5, 9} a200 (by decide) (by decide))

theorem c451 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {0, 4, 5, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {0, 5, 7, 9} → False := by
  intro a200 n142 n163 n178 n188 n197 n199
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 8, 9} {0, 5, 9} a200 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n142 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 5, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 5, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n178 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 5, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n188 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 5, 9} = {0, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n197 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 5, 9} = {0, 5, 6, 9} by decide)) hS)
  · exact n199 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 5, 9} = {0, 5, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c452 (h : TenSystem T Q) :
    T {0, 6, 7} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 7, 9} → False := by
  intro a31 n143 n164 n179 n189 n195 n201 n202
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 6, 7} a31
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact n164 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n189 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact n195 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 6, 7} = {0, 6, 7, 8} by decide)) hS)
  · exact n202 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 7} = {0, 6, 7, 9} by decide)) hS)

theorem c454 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 7, 9} → False := by
  intro a143 n164 n179 n189 n195 n201 n202
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 6, 7} {0, 6, 7} a143 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n164 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n189 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact n195 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 6, 7} = {0, 6, 7, 8} by decide)) hS)
  · exact n202 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 7} = {0, 6, 7, 9} by decide)) hS)

theorem c456 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 7, 9} → False := by
  intro a164 n143 n179 n189 n195 n201 n202
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 6, 7} {0, 6, 7} a164 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n179 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n189 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact n195 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 6, 7} = {0, 6, 7, 8} by decide)) hS)
  · exact n202 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 7} = {0, 6, 7, 9} by decide)) hS)

theorem c457 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {0, 6, 7} → False := by
  intro a179 n31
  exact n31 (h.down {0, 3, 6, 7} {0, 6, 7} a179 (by decide) (by decide))

theorem c459 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {0, 6, 7} → False := by
  intro a189 n31
  exact n31 (h.down {0, 4, 6, 7} {0, 6, 7} a189 (by decide) (by decide))

theorem c460 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ Q {0, 1, 6, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 7, 9} → False := by
  intro a189 n143 n164 n179 n195 n201 n202
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 7} {0, 6, 7} a189 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n143 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 6, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact n164 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact n179 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n195 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 6, 7} = {0, 6, 7, 8} by decide)) hS)
  · exact n202 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 7} = {0, 6, 7, 9} by decide)) hS)

theorem c467 (h : TenSystem T Q) :
    T {0, 6, 8} → ¬ Q {0, 1, 6, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 8, 9} → False := by
  intro a32 n144 n165 n180 n190 n196 n201 n203
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 6, 8} a32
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
  · exact n203 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 8} = {0, 6, 8, 9} by decide)) hS)

theorem c469 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {0, 6, 7, 8} → ¬ Q {0, 6, 8, 9} → False := by
  intro a144 n165 n180 n190 n196 n201 n203
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 6, 8} {0, 6, 8} a144 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n165 (Eq.mp (congrArg Q (show insert (2 : Labels) {0, 6, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n180 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n190 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 6, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n196 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n201 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 6, 8} = {0, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n203 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 6, 8} = {0, 6, 8, 9} by decide)) hS)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases008
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases008.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c654 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → ¬ T {1, 3, 4} → False := by
  intro a227 n44
  exact n44 (h.down {1, 3, 4, 6} {1, 3, 4} a227 (by decide) (by decide))

theorem c655 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → ¬ Q {0, 1, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 4, 8} → ¬ Q {1, 3, 4, 9} → False := by
  intro a227 n128 n205 n226 n228 n229 n230
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 4, 6} {1, 3, 4} a227 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n128 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n205 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n226 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 4} = {1, 3, 4, 5} by decide)) hS)
  · exact hne (by decide)
  · exact n228 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 4} = {1, 3, 4, 7} by decide)) hS)
  · exact n229 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 4} = {1, 3, 4, 8} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 4} = {1, 3, 4, 9} by decide)) hS)

theorem c656 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → ¬ T {1, 3, 4} → False := by
  intro a228 n44
  exact n44 (h.down {1, 3, 4, 7} {1, 3, 4} a228 (by decide) (by decide))

theorem c660 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {1, 3, 4} → False := by
  intro a230 n44
  exact n44 (h.down {1, 3, 4, 9} {1, 3, 4} a230 (by decide) (by decide))

theorem c661 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ Q {0, 1, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 4, 8} → False := by
  intro a230 n128 n205 n226 n227 n228 n229
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 4, 9} {1, 3, 4} a230 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n128 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact n205 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n226 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 4} = {1, 3, 4, 5} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 4} = {1, 3, 4, 6} by decide)) hS)
  · exact n228 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 4} = {1, 3, 4, 7} by decide)) hS)
  · exact n229 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 4} = {1, 3, 4, 8} by decide)) hS)
  · exact hne (by decide)

theorem c662 (h : TenSystem T Q) :
    T {1, 3, 5} → ¬ Q {0, 1, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 3, 5, 9} → False := by
  intro a45 n129 n206 n226 n231 n232 n233 n234
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 3, 5} a45
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n129 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 5} = {0, 1, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n206 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n226 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 5} = {1, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n231 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 5} = {1, 3, 5, 6} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 5} = {1, 3, 5, 7} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 5} = {1, 3, 5, 8} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 5} = {1, 3, 5, 9} by decide)) hS)

theorem c664 (h : TenSystem T Q) :
    Q {0, 1, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 3, 5, 9} → False := by
  intro a129 n206 n226 n231 n232 n233 n234
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 3, 5} {1, 3, 5} a129 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n206 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n226 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 5} = {1, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n231 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 5} = {1, 3, 5, 6} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 5} = {1, 3, 5, 7} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 5} = {1, 3, 5, 8} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 5} = {1, 3, 5, 9} by decide)) hS)

theorem c665 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → ¬ T {1, 3, 5} → False := by
  intro a206 n45
  exact n45 (h.down {1, 2, 3, 5} {1, 3, 5} a206 (by decide) (by decide))

theorem c669 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → ¬ T {1, 3, 5} → False := by
  intro a231 n45
  exact n45 (h.down {1, 3, 5, 6} {1, 3, 5} a231 (by decide) (by decide))

theorem c671 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {1, 3, 5} → False := by
  intro a232 n45
  exact n45 (h.down {1, 3, 5, 7} {1, 3, 5} a232 (by decide) (by decide))

theorem c673 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {1, 3, 5} → False := by
  intro a233 n45
  exact n45 (h.down {1, 3, 5, 8} {1, 3, 5} a233 (by decide) (by decide))

theorem c674 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ Q {0, 1, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 5, 9} → False := by
  intro a233 n129 n206 n226 n231 n232 n234
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 5, 8} {1, 3, 5} a233 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n129 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 5} = {0, 1, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n206 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n226 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 5} = {1, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n231 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 5} = {1, 3, 5, 6} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 5} = {1, 3, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n234 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 5} = {1, 3, 5, 9} by decide)) hS)

theorem c675 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {1, 3, 5} → False := by
  intro a234 n45
  exact n45 (h.down {1, 3, 5, 9} {1, 3, 5} a234 (by decide) (by decide))

theorem c677 (h : TenSystem T Q) :
    T {1, 3, 6} → ¬ Q {0, 1, 3, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 3, 6, 9} → False := by
  intro a46 n130 n207 n227 n231 n235 n236 n237
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 3, 6} a46
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n130 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n227 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n235 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 6} = {1, 3, 6, 7} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 6} = {1, 3, 6, 8} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 6} = {1, 3, 6, 9} by decide)) hS)

theorem c678 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ T {1, 3, 6} → False := by
  intro a130 n46
  exact n46 (h.down {0, 1, 3, 6} {1, 3, 6} a130 (by decide) (by decide))

theorem c679 (h : TenSystem T Q) :
    Q {0, 1, 3, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 3, 6, 9} → False := by
  intro a130 n207 n227 n231 n235 n236 n237
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 3, 6} {1, 3, 6} a130 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n227 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n235 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 6} = {1, 3, 6, 7} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 6} = {1, 3, 6, 8} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 6} = {1, 3, 6, 9} by decide)) hS)

theorem c680 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {1, 3, 6} → False := by
  intro a207 n46
  exact n46 (h.down {1, 2, 3, 6} {1, 3, 6} a207 (by decide) (by decide))

theorem c682 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → ¬ T {1, 3, 6} → False := by
  intro a227 n46
  exact n46 (h.down {1, 3, 4, 6} {1, 3, 6} a227 (by decide) (by decide))

theorem c684 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → ¬ T {1, 3, 6} → False := by
  intro a231 n46
  exact n46 (h.down {1, 3, 5, 6} {1, 3, 6} a231 (by decide) (by decide))

theorem c686 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {1, 3, 6} → False := by
  intro a235 n46
  exact n46 (h.down {1, 3, 6, 7} {1, 3, 6} a235 (by decide) (by decide))

theorem c687 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ Q {0, 1, 3, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 3, 6, 9} → False := by
  intro a235 n130 n207 n227 n231 n236 n237
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 6, 7} {1, 3, 6} a235 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n130 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 6} = {0, 1, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n227 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n236 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 6} = {1, 3, 6, 8} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 6} = {1, 3, 6, 9} by decide)) hS)

theorem c688 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → ¬ T {1, 3, 6} → False := by
  intro a236 n46
  exact n46 (h.down {1, 3, 6, 8} {1, 3, 6} a236 (by decide) (by decide))

theorem c690 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {1, 3, 6} → False := by
  intro a237 n46
  exact n46 (h.down {1, 3, 6, 9} {1, 3, 6} a237 (by decide) (by decide))

theorem c692 (h : TenSystem T Q) :
    T {1, 3, 7} → ¬ Q {0, 1, 3, 7} → ¬ Q {1, 2, 3, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 3, 7, 9} → False := by
  intro a47 n131 n208 n228 n232 n235 n238 n239
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 3, 7} a47
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n131 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n208 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 7} = {1, 2, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n228 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n238 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 7} = {1, 3, 7, 8} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 7} = {1, 3, 7, 9} by decide)) hS)

theorem c694 (h : TenSystem T Q) :
    Q {0, 1, 3, 7} → ¬ Q {1, 2, 3, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 3, 7, 9} → False := by
  intro a131 n208 n228 n232 n235 n238 n239
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 3, 7} {1, 3, 7} a131 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n208 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 7} = {1, 2, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n228 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n238 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 7} = {1, 3, 7, 8} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 7} = {1, 3, 7, 9} by decide)) hS)

theorem c695 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {1, 3, 7} → False := by
  intro a208 n47
  exact n47 (h.down {1, 2, 3, 7} {1, 3, 7} a208 (by decide) (by decide))

theorem c696 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ Q {0, 1, 3, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 3, 7, 9} → False := by
  intro a208 n131 n228 n232 n235 n238 n239
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 3, 7} {1, 3, 7} a208 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n131 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 7} = {0, 1, 3, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n228 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n238 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 7} = {1, 3, 7, 8} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 7} = {1, 3, 7, 9} by decide)) hS)

theorem c701 (h : TenSystem T Q) :
    Q {1, 3, 6, 7} → ¬ T {1, 3, 7} → False := by
  intro a235 n47
  exact n47 (h.down {1, 3, 6, 7} {1, 3, 7} a235 (by decide) (by decide))

theorem c705 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {1, 3, 7} → False := by
  intro a239 n47
  exact n47 (h.down {1, 3, 7, 9} {1, 3, 7} a239 (by decide) (by decide))

theorem c714 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {1, 3, 8} → False := by
  intro a233 n48
  exact n48 (h.down {1, 3, 5, 8} {1, 3, 8} a233 (by decide) (by decide))

theorem c715 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ Q {0, 1, 3, 8} → ¬ Q {1, 2, 3, 8} → ¬ Q {1, 3, 4, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 3, 8, 9} → False := by
  intro a233 n132 n209 n229 n236 n238 n240
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 5, 8} {1, 3, 8} a233 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n132 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 8} = {0, 1, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n209 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 8} = {1, 2, 3, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n229 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 8} = {1, 3, 4, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n236 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n240 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 8} = {1, 3, 8, 9} by decide)) hS)

theorem c716 (h : TenSystem T Q) :
    Q {1, 3, 6, 8} → ¬ T {1, 3, 8} → False := by
  intro a236 n48
  exact n48 (h.down {1, 3, 6, 8} {1, 3, 8} a236 (by decide) (by decide))

theorem c720 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {1, 3, 8} → False := by
  intro a240 n48
  exact n48 (h.down {1, 3, 8, 9} {1, 3, 8} a240 (by decide) (by decide))

theorem c722 (h : TenSystem T Q) :
    T {1, 3, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 3, 8, 9} → False := by
  intro a49 n133 n210 n230 n234 n237 n239 n240
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 3, 9} a49
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n133 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n230 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c723 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ T {1, 3, 9} → False := by
  intro a133 n49
  exact n49 (h.down {0, 1, 3, 9} {1, 3, 9} a133 (by decide) (by decide))

theorem c724 (h : TenSystem T Q) :
    Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 3, 8, 9} → False := by
  intro a133 n210 n230 n234 n237 n239 n240
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 3, 9} {1, 3, 9} a133 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n230 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c725 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {1, 3, 9} → False := by
  intro a210 n49
  exact n49 (h.down {1, 2, 3, 9} {1, 3, 9} a210 (by decide) (by decide))

theorem c727 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {1, 3, 9} → False := by
  intro a230 n49
  exact n49 (h.down {1, 3, 4, 9} {1, 3, 9} a230 (by decide) (by decide))

theorem c728 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 3, 8, 9} → False := by
  intro a230 n133 n210 n234 n237 n239 n240
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 4, 9} {1, 3, 9} a230 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n133 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n234 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c729 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {1, 3, 9} → False := by
  intro a234 n49
  exact n49 (h.down {1, 3, 5, 9} {1, 3, 9} a234 (by decide) (by decide))

theorem c730 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 3, 8, 9} → False := by
  intro a234 n133 n210 n230 n237 n239 n240
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 5, 9} {1, 3, 9} a234 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n133 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n230 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n237 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c731 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {1, 3, 9} → False := by
  intro a237 n49
  exact n49 (h.down {1, 3, 6, 9} {1, 3, 9} a237 (by decide) (by decide))

theorem c732 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 3, 8, 9} → False := by
  intro a237 n133 n210 n230 n234 n239 n240
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 6, 9} {1, 3, 9} a237 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n133 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n230 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n239 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases009
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases009.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c733 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {1, 3, 9} → False := by
  intro a239 n49
  exact n49 (h.down {1, 3, 7, 9} {1, 3, 9} a239 (by decide) (by decide))

theorem c734 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 8, 9} → False := by
  intro a239 n133 n210 n230 n234 n237 n240
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 7, 9} {1, 3, 9} a239 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n133 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n230 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n240 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c735 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {1, 3, 9} → False := by
  intro a240 n49
  exact n49 (h.down {1, 3, 8, 9} {1, 3, 9} a240 (by decide) (by decide))

theorem c736 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ Q {0, 1, 3, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 3, 7, 9} → False := by
  intro a240 n133 n210 n230 n234 n237 n239
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 8, 9} {1, 3, 9} a240 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n133 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 9} = {0, 1, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 3, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n230 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 3, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c737 (h : TenSystem T Q) :
    T {1, 4, 5} → ¬ Q {0, 1, 4, 5} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 4, 5, 9} → False := by
  intro a50 n134 n211 n226 n241 n242 n243 n244
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 4, 5} a50
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n134 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 5} = {0, 1, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n211 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 5} = {1, 2, 4, 5} by decide)) hS)
  · exact n226 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 5} = {1, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n241 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 4, 5} = {1, 4, 5, 6} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 4, 5} = {1, 4, 5, 7} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 4, 5} = {1, 4, 5, 8} by decide)) hS)
  · exact n244 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 4, 5} = {1, 4, 5, 9} by decide)) hS)

theorem c742 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → ¬ T {1, 4, 5} → False := by
  intro a226 n50
  exact n50 (h.down {1, 3, 4, 5} {1, 4, 5} a226 (by decide) (by decide))

theorem c744 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {1, 4, 5} → False := by
  intro a241 n50
  exact n50 (h.down {1, 4, 5, 6} {1, 4, 5} a241 (by decide) (by decide))

theorem c746 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ T {1, 4, 5} → False := by
  intro a242 n50
  exact n50 (h.down {1, 4, 5, 7} {1, 4, 5} a242 (by decide) (by decide))

theorem c747 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ Q {0, 1, 4, 5} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 4, 5, 9} → False := by
  intro a242 n134 n211 n226 n241 n243 n244
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 7} {1, 4, 5} a242 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n134 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 5} = {0, 1, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n211 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 5} = {1, 2, 4, 5} by decide)) hS)
  · exact n226 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 5} = {1, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n241 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 4, 5} = {1, 4, 5, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n243 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 4, 5} = {1, 4, 5, 8} by decide)) hS)
  · exact n244 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 4, 5} = {1, 4, 5, 9} by decide)) hS)

theorem c748 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {1, 4, 5} → False := by
  intro a243 n50
  exact n50 (h.down {1, 4, 5, 8} {1, 4, 5} a243 (by decide) (by decide))

theorem c749 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ Q {0, 1, 4, 5} → ¬ Q {1, 2, 4, 5} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 4, 5, 9} → False := by
  intro a243 n134 n211 n226 n241 n242 n244
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 8} {1, 4, 5} a243 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n134 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 5} = {0, 1, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n211 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 5} = {1, 2, 4, 5} by decide)) hS)
  · exact n226 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 5} = {1, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n241 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 4, 5} = {1, 4, 5, 6} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 4, 5} = {1, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n244 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 4, 5} = {1, 4, 5, 9} by decide)) hS)

theorem c752 (h : TenSystem T Q) :
    T {1, 4, 6} → ¬ Q {0, 1, 4, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 4, 6, 7} → ¬ Q {1, 4, 6, 8} → ¬ Q {1, 4, 6, 9} → False := by
  intro a51 n135 n212 n227 n241 n245 n246 n247
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 4, 6} a51
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n135 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n212 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n241 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 4, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n245 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 4, 6} = {1, 4, 6, 7} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 4, 6} = {1, 4, 6, 8} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 4, 6} = {1, 4, 6, 9} by decide)) hS)

theorem c757 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → ¬ T {1, 4, 6} → False := by
  intro a227 n51
  exact n51 (h.down {1, 3, 4, 6} {1, 4, 6} a227 (by decide) (by decide))

theorem c759 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {1, 4, 6} → False := by
  intro a241 n51
  exact n51 (h.down {1, 4, 5, 6} {1, 4, 6} a241 (by decide) (by decide))

theorem c761 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {1, 4, 6} → False := by
  intro a245 n51
  exact n51 (h.down {1, 4, 6, 7} {1, 4, 6} a245 (by decide) (by decide))

theorem c763 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ T {1, 4, 6} → False := by
  intro a246 n51
  exact n51 (h.down {1, 4, 6, 8} {1, 4, 6} a246 (by decide) (by decide))

theorem c765 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ T {1, 4, 6} → False := by
  intro a247 n51
  exact n51 (h.down {1, 4, 6, 9} {1, 4, 6} a247 (by decide) (by decide))

theorem c766 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ Q {0, 1, 4, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 4, 6, 7} → ¬ Q {1, 4, 6, 8} → False := by
  intro a247 n135 n212 n227 n241 n245 n246
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 6, 9} {1, 4, 6} a247 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n135 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 6} = {0, 1, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n212 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n241 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 4, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n245 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 4, 6} = {1, 4, 6, 7} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 4, 6} = {1, 4, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c768 (h : TenSystem T Q) :
    Q {0, 1, 4, 7} → ¬ T {1, 4, 7} → False := by
  intro a136 n52
  exact n52 (h.down {0, 1, 4, 7} {1, 4, 7} a136 (by decide) (by decide))

theorem c772 (h : TenSystem T Q) :
    Q {1, 3, 4, 7} → ¬ T {1, 4, 7} → False := by
  intro a228 n52
  exact n52 (h.down {1, 3, 4, 7} {1, 4, 7} a228 (by decide) (by decide))

theorem c774 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ T {1, 4, 7} → False := by
  intro a242 n52
  exact n52 (h.down {1, 4, 5, 7} {1, 4, 7} a242 (by decide) (by decide))

theorem c775 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ Q {0, 1, 4, 7} → ¬ Q {1, 2, 4, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {1, 4, 7, 8} → ¬ Q {1, 4, 7, 9} → False := by
  intro a242 n136 n213 n228 n245 n248 n249
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 7} {1, 4, 7} a242 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n136 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 7} = {0, 1, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n213 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 7} = {1, 2, 4, 7} by decide)) hS)
  · exact n228 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n245 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 4, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n248 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 4, 7} = {1, 4, 7, 8} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 4, 7} = {1, 4, 7, 9} by decide)) hS)

theorem c776 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {1, 4, 7} → False := by
  intro a245 n52
  exact n52 (h.down {1, 4, 6, 7} {1, 4, 7} a245 (by decide) (by decide))

theorem c780 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {1, 4, 7} → False := by
  intro a249 n52
  exact n52 (h.down {1, 4, 7, 9} {1, 4, 7} a249 (by decide) (by decide))

theorem c789 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {1, 4, 8} → False := by
  intro a243 n53
  exact n53 (h.down {1, 4, 5, 8} {1, 4, 8} a243 (by decide) (by decide))

theorem c797 (h : TenSystem T Q) :
    T {1, 4, 9} → ¬ Q {0, 1, 4, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {1, 4, 5, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {1, 4, 8, 9} → False := by
  intro a54 n138 n215 n230 n244 n247 n249 n250
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 4, 9} a54
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n138 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 4, 9} = {0, 1, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n215 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 4, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 4, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n244 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 4, 9} = {1, 4, 5, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 4, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 4, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n250 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 4, 9} = {1, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c802 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {1, 4, 9} → False := by
  intro a230 n54
  exact n54 (h.down {1, 3, 4, 9} {1, 4, 9} a230 (by decide) (by decide))

theorem c806 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ T {1, 4, 9} → False := by
  intro a247 n54
  exact n54 (h.down {1, 4, 6, 9} {1, 4, 9} a247 (by decide) (by decide))

theorem c808 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {1, 4, 9} → False := by
  intro a249 n54
  exact n54 (h.down {1, 4, 7, 9} {1, 4, 9} a249 (by decide) (by decide))

theorem c810 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → ¬ T {1, 4, 9} → False := by
  intro a250 n54
  exact n54 (h.down {1, 4, 8, 9} {1, 4, 9} a250 (by decide) (by decide))

theorem c812 (h : TenSystem T Q) :
    T {1, 5, 6} → ¬ Q {0, 1, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 6, 9} → False := by
  intro a55 n139 n216 n231 n241 n251 n252 n253
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 5, 6} a55
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n139 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 6} = {1, 5, 6, 7} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 6} = {1, 5, 6, 8} by decide)) hS)
  · exact n253 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 6} = {1, 5, 6, 9} by decide)) hS)

theorem c814 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 6, 9} → False := by
  intro a139 n216 n231 n241 n251 n252 n253
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 5, 6} {1, 5, 6} a139 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 6} = {1, 5, 6, 7} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 6} = {1, 5, 6, 8} by decide)) hS)
  · exact n253 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 6} = {1, 5, 6, 9} by decide)) hS)

theorem c817 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → ¬ T {1, 5, 6} → False := by
  intro a231 n55
  exact n55 (h.down {1, 3, 5, 6} {1, 5, 6} a231 (by decide) (by decide))

theorem c819 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ T {1, 5, 6} → False := by
  intro a241 n55
  exact n55 (h.down {1, 4, 5, 6} {1, 5, 6} a241 (by decide) (by decide))

theorem c823 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {1, 5, 6} → False := by
  intro a252 n55
  exact n55 (h.down {1, 5, 6, 8} {1, 5, 6} a252 (by decide) (by decide))

theorem c824 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ Q {0, 1, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 6, 9} → False := by
  intro a252 n139 n216 n231 n241 n251 n253
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 6, 8} {1, 5, 6} a252 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n139 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 6} = {1, 5, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n253 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 6} = {1, 5, 6, 9} by decide)) hS)

theorem c826 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → ¬ Q {0, 1, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 6, 8} → False := by
  intro a253 n139 n216 n231 n241 n251 n252
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 6, 9} {1, 5, 6} a253 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n139 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 6} = {0, 1, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 6} = {1, 5, 6, 7} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 6} = {1, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c827 (h : TenSystem T Q) :
    T {1, 5, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 7, 9} → False := by
  intro a56 n140 n217 n232 n242 n251 n254 n255
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 5, 7} a56
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n140 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n217 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n254 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 7} = {1, 5, 7, 8} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 7} = {1, 5, 7, 9} by decide)) hS)

theorem c829 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 7, 9} → False := by
  intro a140 n217 n232 n242 n251 n254 n255
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 5, 7} {1, 5, 7} a140 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n217 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n254 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 7} = {1, 5, 7, 8} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 7} = {1, 5, 7, 9} by decide)) hS)

theorem c831 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 7, 9} → False := by
  intro a217 n140 n232 n242 n251 n254 n255
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 5, 7} {1, 5, 7} a217 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n140 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n232 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n254 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 7} = {1, 5, 7, 8} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 7} = {1, 5, 7, 9} by decide)) hS)

theorem c832 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {1, 5, 7} → False := by
  intro a232 n56
  exact n56 (h.down {1, 3, 5, 7} {1, 5, 7} a232 (by decide) (by decide))

theorem c835 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 7, 9} → False := by
  intro a242 n140 n217 n232 n251 n254 n255
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 7} {1, 5, 7} a242 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n140 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n217 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n254 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 7} = {1, 5, 7, 8} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 7} = {1, 5, 7, 9} by decide)) hS)

theorem c836 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {1, 5, 7} → False := by
  intro a251 n56
  exact n56 (h.down {1, 5, 6, 7} {1, 5, 7} a251 (by decide) (by decide))

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases010
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases010.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c838 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {1, 5, 7} → False := by
  intro a254 n56
  exact n56 (h.down {1, 5, 7, 8} {1, 5, 7} a254 (by decide) (by decide))

theorem c839 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 7, 9} → False := by
  intro a254 n140 n217 n232 n242 n251 n255
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 7, 8} {1, 5, 7} a254 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n140 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n217 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n255 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 7} = {1, 5, 7, 9} by decide)) hS)

theorem c841 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ Q {0, 1, 5, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 5, 7, 8} → False := by
  intro a255 n140 n217 n232 n242 n251 n254
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 7, 9} {1, 5, 7} a255 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n140 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 7} = {0, 1, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n217 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n254 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 7} = {1, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c842 (h : TenSystem T Q) :
    T {1, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 8, 9} → False := by
  intro a57 n141 n218 n233 n243 n252 n254 n256
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 5, 8} a57
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n141 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n218 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n252 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 8} = {1, 5, 8, 9} by decide)) hS)

theorem c843 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {1, 5, 8} → False := by
  intro a141 n57
  exact n57 (h.down {0, 1, 5, 8} {1, 5, 8} a141 (by decide) (by decide))

theorem c844 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 8, 9} → False := by
  intro a141 n218 n233 n243 n252 n254 n256
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 5, 8} {1, 5, 8} a141 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n218 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n252 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 8} = {1, 5, 8, 9} by decide)) hS)

theorem c846 (h : TenSystem T Q) :
    Q {1, 2, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 8, 9} → False := by
  intro a218 n141 n233 n243 n252 n254 n256
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 5, 8} {1, 5, 8} a218 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n141 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n233 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n252 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 8} = {1, 5, 8, 9} by decide)) hS)

theorem c847 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {1, 5, 8} → False := by
  intro a233 n57
  exact n57 (h.down {1, 3, 5, 8} {1, 5, 8} a233 (by decide) (by decide))

theorem c850 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 5, 8, 9} → False := by
  intro a243 n141 n218 n233 n252 n254 n256
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 8} {1, 5, 8} a243 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n141 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n218 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n252 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 8} = {1, 5, 8, 9} by decide)) hS)

theorem c851 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {1, 5, 8} → False := by
  intro a252 n57
  exact n57 (h.down {1, 5, 6, 8} {1, 5, 8} a252 (by decide) (by decide))

theorem c853 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {1, 5, 8} → False := by
  intro a254 n57
  exact n57 (h.down {1, 5, 7, 8} {1, 5, 8} a254 (by decide) (by decide))

theorem c854 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ Q {0, 1, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 5, 8, 9} → False := by
  intro a254 n141 n218 n233 n243 n252 n256
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 7, 8} {1, 5, 8} a254 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n141 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 8} = {0, 1, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n218 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n252 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 5, 8} = {1, 5, 8, 9} by decide)) hS)

theorem c855 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {1, 5, 8} → False := by
  intro a256 n57
  exact n57 (h.down {1, 5, 8, 9} {1, 5, 8} a256 (by decide) (by decide))

theorem c857 (h : TenSystem T Q) :
    T {1, 5, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 4, 5, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 5, 8, 9} → False := by
  intro a58 n142 n219 n234 n244 n253 n255 n256
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 5, 9} a58
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n142 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n219 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n244 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 9} = {1, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n253 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c859 (h : TenSystem T Q) :
    Q {0, 1, 5, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 4, 5, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 5, 8, 9} → False := by
  intro a142 n219 n234 n244 n253 n255 n256
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 5, 9} {1, 5, 9} a142 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n219 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n244 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 5, 9} = {1, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n253 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c860 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {1, 5, 9} → False := by
  intro a219 n58
  exact n58 (h.down {1, 2, 5, 9} {1, 5, 9} a219 (by decide) (by decide))

theorem c862 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {1, 5, 9} → False := by
  intro a234 n58
  exact n58 (h.down {1, 3, 5, 9} {1, 5, 9} a234 (by decide) (by decide))

theorem c865 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → ¬ Q {0, 1, 5, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 5, 8, 9} → False := by
  intro a244 n142 n219 n234 n253 n255 n256
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 9} {1, 5, 9} a244 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n142 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 5, 9} = {0, 1, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n219 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 5, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n253 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 5, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 5, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 5, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c866 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → ¬ T {1, 5, 9} → False := by
  intro a253 n58
  exact n58 (h.down {1, 5, 6, 9} {1, 5, 9} a253 (by decide) (by decide))

theorem c868 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ T {1, 5, 9} → False := by
  intro a255 n58
  exact n58 (h.down {1, 5, 7, 9} {1, 5, 9} a255 (by decide) (by decide))

theorem c870 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {1, 5, 9} → False := by
  intro a256 n58
  exact n58 (h.down {1, 5, 8, 9} {1, 5, 9} a256 (by decide) (by decide))

theorem c879 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {1, 6, 7} → False := by
  intro a245 n59
  exact n59 (h.down {1, 4, 6, 7} {1, 6, 7} a245 (by decide) (by decide))

theorem c880 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ Q {0, 1, 6, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 6, 7, 8} → ¬ Q {1, 6, 7, 9} → False := by
  intro a245 n143 n220 n235 n251 n257 n258
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 6, 7} {1, 6, 7} a245 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n143 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n251 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n257 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 6, 7} = {1, 6, 7, 8} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 6, 7} = {1, 6, 7, 9} by decide)) hS)

theorem c881 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {1, 6, 7} → False := by
  intro a251 n59
  exact n59 (h.down {1, 5, 6, 7} {1, 6, 7} a251 (by decide) (by decide))

theorem c882 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ Q {0, 1, 6, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {1, 6, 7, 8} → ¬ Q {1, 6, 7, 9} → False := by
  intro a251 n143 n220 n235 n245 n257 n258
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 6, 7} {1, 6, 7} a251 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n143 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n245 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n257 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 6, 7} = {1, 6, 7, 8} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 6, 7} = {1, 6, 7, 9} by decide)) hS)

theorem c883 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {1, 6, 7} → False := by
  intro a257 n59
  exact n59 (h.down {1, 6, 7, 8} {1, 6, 7} a257 (by decide) (by decide))

theorem c885 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {1, 6, 7} → False := by
  intro a258 n59
  exact n59 (h.down {1, 6, 7, 9} {1, 6, 7} a258 (by decide) (by decide))

theorem c886 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ Q {0, 1, 6, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {1, 6, 7, 8} → False := by
  intro a258 n143 n220 n235 n245 n251 n257
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 7, 9} {1, 6, 7} a258 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n143 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 7} = {0, 1, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n245 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact n251 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n257 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 6, 7} = {1, 6, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c887 (h : TenSystem T Q) :
    T {1, 6, 8} → ¬ Q {0, 1, 6, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 4, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 6, 7, 8} → ¬ Q {1, 6, 8, 9} → False := by
  intro a60 n144 n221 n236 n246 n252 n257 n259
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 6, 8} a60
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n144 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 8} = {0, 1, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n221 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 8} = {1, 4, 6, 8} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n257 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n259 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 6, 8} = {1, 6, 8, 9} by decide)) hS)

theorem c889 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 4, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 6, 7, 8} → ¬ Q {1, 6, 8, 9} → False := by
  intro a144 n221 n236 n246 n252 n257 n259
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 6, 8} {1, 6, 8} a144 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n221 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 8} = {1, 4, 6, 8} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n257 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n259 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 6, 8} = {1, 6, 8, 9} by decide)) hS)

theorem c894 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ T {1, 6, 8} → False := by
  intro a246 n60
  exact n60 (h.down {1, 4, 6, 8} {1, 6, 8} a246 (by decide) (by decide))

theorem c896 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {1, 6, 8} → False := by
  intro a252 n60
  exact n60 (h.down {1, 5, 6, 8} {1, 6, 8} a252 (by decide) (by decide))

theorem c901 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ Q {0, 1, 6, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {1, 4, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {1, 6, 7, 8} → False := by
  intro a259 n144 n221 n236 n246 n252 n257
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 8, 9} {1, 6, 8} a259 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n144 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 8} = {0, 1, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n221 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 8} = {1, 4, 6, 8} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n257 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c902 (h : TenSystem T Q) :
    T {1, 6, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {1, 6, 8, 9} → False := by
  intro a61 n145 n222 n237 n247 n253 n258 n259
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 6, 9} a61
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n145 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n222 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact n253 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n258 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 6, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c903 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → ¬ T {1, 6, 9} → False := by
  intro a145 n61
  exact n61 (h.down {0, 1, 6, 9} {1, 6, 9} a145 (by decide) (by decide))

theorem c907 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {1, 6, 9} → False := by
  intro a237 n61
  exact n61 (h.down {1, 3, 6, 9} {1, 6, 9} a237 (by decide) (by decide))

theorem c909 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ T {1, 6, 9} → False := by
  intro a247 n61
  exact n61 (h.down {1, 4, 6, 9} {1, 6, 9} a247 (by decide) (by decide))

theorem c910 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {1, 6, 8, 9} → False := by
  intro a247 n145 n222 n237 n253 n258 n259
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 6, 9} {1, 6, 9} a247 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n145 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n222 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n253 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n258 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 6, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c912 (h : TenSystem T Q) :
    Q {1, 5, 6, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {1, 6, 8, 9} → False := by
  intro a253 n145 n222 n237 n247 n258 n259
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 6, 9} {1, 6, 9} a253 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n145 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n222 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n258 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 6, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases011
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases011.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c913 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {1, 6, 9} → False := by
  intro a258 n61
  exact n61 (h.down {1, 6, 7, 9} {1, 6, 9} a258 (by decide) (by decide))

theorem c916 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ Q {0, 1, 6, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {1, 6, 7, 9} → False := by
  intro a259 n145 n222 n237 n247 n253 n258
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 8, 9} {1, 6, 9} a259 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n145 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 6, 9} = {0, 1, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n222 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 6, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact n253 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 6, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n258 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 6, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c917 (h : TenSystem T Q) :
    T {1, 7, 8} → ¬ Q {0, 1, 7, 8} → ¬ Q {1, 2, 7, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 4, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 6, 7, 8} → ¬ Q {1, 7, 8, 9} → False := by
  intro a62 n146 n223 n238 n248 n254 n257 n260
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 7, 8} a62
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n146 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n223 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 8} = {1, 2, 7, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact n248 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 8} = {1, 4, 7, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact n257 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 7, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n260 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 7, 8} = {1, 7, 8, 9} by decide)) hS)

theorem c922 (h : TenSystem T Q) :
    Q {1, 3, 7, 8} → ¬ T {1, 7, 8} → False := by
  intro a238 n62
  exact n62 (h.down {1, 3, 7, 8} {1, 7, 8} a238 (by decide) (by decide))

theorem c926 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {1, 7, 8} → False := by
  intro a254 n62
  exact n62 (h.down {1, 5, 7, 8} {1, 7, 8} a254 (by decide) (by decide))

theorem c928 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ T {1, 7, 8} → False := by
  intro a257 n62
  exact n62 (h.down {1, 6, 7, 8} {1, 7, 8} a257 (by decide) (by decide))

theorem c929 (h : TenSystem T Q) :
    Q {1, 6, 7, 8} → ¬ Q {0, 1, 7, 8} → ¬ Q {1, 2, 7, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 4, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 7, 8, 9} → False := by
  intro a257 n146 n223 n238 n248 n254 n260
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 7, 8} {1, 7, 8} a257 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n146 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n223 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 8} = {1, 2, 7, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact n248 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 8} = {1, 4, 7, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n260 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 7, 8} = {1, 7, 8, 9} by decide)) hS)

theorem c931 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ Q {0, 1, 7, 8} → ¬ Q {1, 2, 7, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {1, 4, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {1, 6, 7, 8} → False := by
  intro a260 n146 n223 n238 n248 n254 n257
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 7, 8, 9} {1, 7, 8} a260 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n146 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 8} = {0, 1, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n223 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 8} = {1, 2, 7, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact n248 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 8} = {1, 4, 7, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact n257 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 7, 8} = {1, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c932 (h : TenSystem T Q) :
    T {1, 7, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a63 n147 n224 n239 n249 n255 n258 n260
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 7, 9} a63
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n147 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n224 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n260 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 7, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c934 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a147 n224 n239 n249 n255 n258 n260
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 7, 9} {1, 7, 9} a147 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n224 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n260 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 7, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c937 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {1, 7, 9} → False := by
  intro a239 n63
  exact n63 (h.down {1, 3, 7, 9} {1, 7, 9} a239 (by decide) (by decide))

theorem c939 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {1, 7, 9} → False := by
  intro a249 n63
  exact n63 (h.down {1, 4, 7, 9} {1, 7, 9} a249 (by decide) (by decide))

theorem c940 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 6, 7, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a249 n147 n224 n239 n255 n258 n260
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 7, 9} {1, 7, 9} a249 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n147 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n224 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n255 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n260 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 7, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c941 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ T {1, 7, 9} → False := by
  intro a255 n63
  exact n63 (h.down {1, 5, 7, 9} {1, 7, 9} a255 (by decide) (by decide))

theorem c943 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ T {1, 7, 9} → False := by
  intro a258 n63
  exact n63 (h.down {1, 6, 7, 9} {1, 7, 9} a258 (by decide) (by decide))

theorem c944 (h : TenSystem T Q) :
    Q {1, 6, 7, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a258 n147 n224 n239 n249 n255 n260
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 6, 7, 9} {1, 7, 9} a258 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n147 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n224 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n260 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 7, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c946 (h : TenSystem T Q) :
    Q {1, 7, 8, 9} → ¬ Q {0, 1, 7, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {1, 6, 7, 9} → False := by
  intro a260 n147 n224 n239 n249 n255 n258
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 7, 8, 9} {1, 7, 9} a260 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n147 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 7, 9} = {0, 1, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n224 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 7, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 7, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n258 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 7, 9} = {1, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c947 (h : TenSystem T Q) :
    T {1, 8, 9} → ¬ Q {0, 1, 8, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 4, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a64 n148 n225 n240 n250 n256 n259 n260
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 8, 9} a64
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n148 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 8, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n225 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 8, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n250 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 8, 9} = {1, 4, 8, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact n260 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 8, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c949 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 4, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a148 n225 n240 n250 n256 n259 n260
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 8, 9} {1, 8, 9} a148 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n225 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 8, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n250 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 8, 9} = {1, 4, 8, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact n260 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 8, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c950 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {1, 8, 9} → False := by
  intro a225 n64
  exact n64 (h.down {1, 2, 8, 9} {1, 8, 9} a225 (by decide) (by decide))

theorem c952 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {1, 8, 9} → False := by
  intro a240 n64
  exact n64 (h.down {1, 3, 8, 9} {1, 8, 9} a240 (by decide) (by decide))

theorem c954 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → ¬ T {1, 8, 9} → False := by
  intro a250 n64
  exact n64 (h.down {1, 4, 8, 9} {1, 8, 9} a250 (by decide) (by decide))

theorem c955 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → ¬ Q {0, 1, 8, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {1, 6, 8, 9} → ¬ Q {1, 7, 8, 9} → False := by
  intro a250 n148 n225 n240 n256 n259 n260
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 8, 9} {1, 8, 9} a250 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n148 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 8, 9} = {0, 1, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n225 (Eq.mp (congrArg Q (show insert (2 : Labels) {1, 8, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact n259 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 8, 9} = {1, 6, 8, 9} by decide)) hS)
  · exact n260 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 8, 9} = {1, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c956 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {1, 8, 9} → False := by
  intro a256 n64
  exact n64 (h.down {1, 5, 8, 9} {1, 8, 9} a256 (by decide) (by decide))

theorem c958 (h : TenSystem T Q) :
    Q {1, 6, 8, 9} → ¬ T {1, 8, 9} → False := by
  intro a259 n64
  exact n64 (h.down {1, 6, 8, 9} {1, 8, 9} a259 (by decide) (by decide))

theorem c962 (h : TenSystem T Q) :
    T {2, 3, 4} → ¬ Q {0, 2, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {2, 3, 4, 5} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 3, 4, 9} → False := by
  intro a65 n149 n205 n261 n262 n263 n264 n265
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 3, 4} a65
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n149 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact n205 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n261 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 4} = {2, 3, 4, 5} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 4} = {2, 3, 4, 6} by decide)) hS)
  · exact n263 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 4} = {2, 3, 4, 7} by decide)) hS)
  · exact n264 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 4} = {2, 3, 4, 8} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 4} = {2, 3, 4, 9} by decide)) hS)

theorem c963 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ T {2, 3, 4} → False := by
  intro a149 n65
  exact n65 (h.down {0, 2, 3, 4} {2, 3, 4} a149 (by decide) (by decide))

theorem c968 (h : TenSystem T Q) :
    Q {2, 3, 4, 5} → ¬ Q {0, 2, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 3, 4, 9} → False := by
  intro a261 n149 n205 n262 n263 n264 n265
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 5} {2, 3, 4} a261 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n149 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact n205 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n262 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 4} = {2, 3, 4, 6} by decide)) hS)
  · exact n263 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 4} = {2, 3, 4, 7} by decide)) hS)
  · exact n264 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 4} = {2, 3, 4, 8} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 4} = {2, 3, 4, 9} by decide)) hS)

theorem c969 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ T {2, 3, 4} → False := by
  intro a262 n65
  exact n65 (h.down {2, 3, 4, 6} {2, 3, 4} a262 (by decide) (by decide))

theorem c970 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ Q {0, 2, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {2, 3, 4, 5} → ¬ Q {2, 3, 4, 7} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 3, 4, 9} → False := by
  intro a262 n149 n205 n261 n263 n264 n265
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 6} {2, 3, 4} a262 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n149 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact n205 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n261 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 4} = {2, 3, 4, 5} by decide)) hS)
  · exact hne (by decide)
  · exact n263 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 4} = {2, 3, 4, 7} by decide)) hS)
  · exact n264 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 4} = {2, 3, 4, 8} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 4} = {2, 3, 4, 9} by decide)) hS)

theorem c971 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → ¬ T {2, 3, 4} → False := by
  intro a263 n65
  exact n65 (h.down {2, 3, 4, 7} {2, 3, 4} a263 (by decide) (by decide))

theorem c972 (h : TenSystem T Q) :
    Q {2, 3, 4, 7} → ¬ Q {0, 2, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {2, 3, 4, 5} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 4, 8} → ¬ Q {2, 3, 4, 9} → False := by
  intro a263 n149 n205 n261 n262 n264 n265
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 7} {2, 3, 4} a263 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n149 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 4} = {0, 2, 3, 4} by decide)) hS)
  · exact n205 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 4} = {1, 2, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n261 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 3, 4} = {2, 3, 4, 5} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 4} = {2, 3, 4, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n264 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 4} = {2, 3, 4, 8} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 4} = {2, 3, 4, 9} by decide)) hS)

theorem c975 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {2, 3, 4} → False := by
  intro a265 n65
  exact n65 (h.down {2, 3, 4, 9} {2, 3, 4} a265 (by decide) (by decide))

theorem c977 (h : TenSystem T Q) :
    T {2, 3, 5} → ¬ Q {0, 2, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {2, 3, 4, 5} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 3, 5, 7} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 3, 5, 9} → False := by
  intro a66 n150 n206 n261 n266 n267 n268 n269
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 3, 5} a66
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n150 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 5} = {0, 2, 3, 5} by decide)) hS)
  · exact n206 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n261 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 5} = {2, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n266 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 5} = {2, 3, 5, 6} by decide)) hS)
  · exact n267 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 5} = {2, 3, 5, 7} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 5} = {2, 3, 5, 8} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 5} = {2, 3, 5, 9} by decide)) hS)

theorem c983 (h : TenSystem T Q) :
    Q {2, 3, 4, 5} → ¬ Q {0, 2, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 3, 5, 7} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 3, 5, 9} → False := by
  intro a261 n150 n206 n266 n267 n268 n269
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 5} {2, 3, 5} a261 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n150 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 5} = {0, 2, 3, 5} by decide)) hS)
  · exact n206 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n266 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 3, 5} = {2, 3, 5, 6} by decide)) hS)
  · exact n267 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 5} = {2, 3, 5, 7} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 5} = {2, 3, 5, 8} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 5} = {2, 3, 5, 9} by decide)) hS)

theorem c985 (h : TenSystem T Q) :
    Q {2, 3, 5, 6} → ¬ Q {0, 2, 3, 5} → ¬ Q {1, 2, 3, 5} → ¬ Q {2, 3, 4, 5} → ¬ Q {2, 3, 5, 7} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 3, 5, 9} → False := by
  intro a266 n150 n206 n261 n267 n268 n269
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 5, 6} {2, 3, 5} a266 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 3, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n150 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 3, 5} = {0, 2, 3, 5} by decide)) hS)
  · exact n206 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 3, 5} = {1, 2, 3, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n261 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 3, 5} = {2, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n267 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 3, 5} = {2, 3, 5, 7} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 3, 5} = {2, 3, 5, 8} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 5} = {2, 3, 5, 9} by decide)) hS)

theorem c988 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {2, 3, 5} → False := by
  intro a268 n66
  exact n66 (h.down {2, 3, 5, 8} {2, 3, 5} a268 (by decide) (by decide))

theorem c990 (h : TenSystem T Q) :
    Q {2, 3, 5, 9} → ¬ T {2, 3, 5} → False := by
  intro a269 n66
  exact n66 (h.down {2, 3, 5, 9} {2, 3, 5} a269 (by decide) (by decide))

theorem c992 (h : TenSystem T Q) :
    T {2, 3, 6} → ¬ Q {0, 2, 3, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 3, 6, 7} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 3, 6, 9} → False := by
  intro a67 n151 n207 n262 n266 n270 n271 n272
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 3, 6} a67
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
  · exact n272 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 3, 6} = {2, 3, 6, 9} by decide)) hS)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases017
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases017.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1491 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a240 n184 n275 n305 n311 n314 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 8, 9} {3, 8, 9} a240 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n184 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n275 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n315 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1494 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {3, 8, 9} → False := by
  intro a305 n100
  exact n100 (h.down {3, 4, 8, 9} {3, 8, 9} a305 (by decide) (by decide))

theorem c1495 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a305 n184 n240 n275 n311 n314 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 8, 9} {3, 8, 9} a305 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n184 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n315 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1496 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {3, 8, 9} → False := by
  intro a311 n100
  exact n100 (h.down {3, 5, 8, 9} {3, 8, 9} a311 (by decide) (by decide))

theorem c1497 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a311 n184 n240 n275 n305 n314 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 8, 9} {3, 8, 9} a311 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n184 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n315 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1499 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a314 n184 n240 n275 n305 n311 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 8, 9} {3, 8, 9} a314 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n184 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1500 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {3, 8, 9} → False := by
  intro a315 n100
  exact n100 (h.down {3, 7, 8, 9} {3, 8, 9} a315 (by decide) (by decide))

theorem c1501 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {3, 6, 8, 9} → False := by
  intro a315 n184 n240 n275 n305 n311 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 7, 8, 9} {3, 8, 9} a315 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n184 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1502 (h : TenSystem T Q) :
    T {4, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 6, 9} → False := by
  intro a101 n185 n241 n276 n296 n316 n317 n318
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 5, 6} a101
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n185 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact n276 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact n296 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 6} = {4, 5, 6, 7} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 6} = {4, 5, 6, 8} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 6} = {4, 5, 6, 9} by decide)) hS)

theorem c1504 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 6, 9} → False := by
  intro a185 n241 n276 n296 n316 n317 n318
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 6} {4, 5, 6} a185 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n241 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact n276 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact n296 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 6} = {4, 5, 6, 7} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 6} = {4, 5, 6, 8} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 6} = {4, 5, 6, 9} by decide)) hS)

theorem c1506 (h : TenSystem T Q) :
    Q {1, 4, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 6, 9} → False := by
  intro a241 n185 n276 n296 n316 n317 n318
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 6} {4, 5, 6} a241 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n185 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n276 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact n296 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 6} = {4, 5, 6, 7} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 6} = {4, 5, 6, 8} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 6} = {4, 5, 6, 9} by decide)) hS)

theorem c1508 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 6, 9} → False := by
  intro a276 n185 n241 n296 n316 n317 n318
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 5, 6} {4, 5, 6} a276 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n185 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 6} = {4, 5, 6, 7} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 6} = {4, 5, 6, 8} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 6} = {4, 5, 6, 9} by decide)) hS)

theorem c1510 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ Q {0, 4, 5, 6} → ¬ Q {1, 4, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 6, 9} → False := by
  intro a296 n185 n241 n276 n316 n317 n318
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 5, 6} {4, 5, 6} a296 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n185 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 6} = {0, 4, 5, 6} by decide)) hS)
  · exact n241 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 6} = {1, 4, 5, 6} by decide)) hS)
  · exact n276 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 6} = {4, 5, 6, 7} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 6} = {4, 5, 6, 8} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 6} = {4, 5, 6, 9} by decide)) hS)

theorem c1517 (h : TenSystem T Q) :
    T {4, 5, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 7, 9} → False := by
  intro a102 n186 n242 n277 n297 n316 n319 n320
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 5, 7} a102
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n186 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact n277 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 7} = {2, 4, 5, 7} by decide)) hS)
  · exact n297 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n319 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 7} = {4, 5, 7, 8} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 7} = {4, 5, 7, 9} by decide)) hS)

theorem c1518 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → ¬ T {4, 5, 7} → False := by
  intro a186 n102
  exact n102 (h.down {0, 4, 5, 7} {4, 5, 7} a186 (by decide) (by decide))

theorem c1521 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 7, 9} → False := by
  intro a242 n186 n277 n297 n316 n319 n320
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 7} {4, 5, 7} a242 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n186 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n277 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 7} = {2, 4, 5, 7} by decide)) hS)
  · exact n297 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n319 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 7} = {4, 5, 7, 8} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 7} = {4, 5, 7, 9} by decide)) hS)

theorem c1522 (h : TenSystem T Q) :
    Q {2, 4, 5, 7} → ¬ T {4, 5, 7} → False := by
  intro a277 n102
  exact n102 (h.down {2, 4, 5, 7} {4, 5, 7} a277 (by decide) (by decide))

theorem c1524 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → ¬ T {4, 5, 7} → False := by
  intro a297 n102
  exact n102 (h.down {3, 4, 5, 7} {4, 5, 7} a297 (by decide) (by decide))

theorem c1525 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → ¬ Q {0, 4, 5, 7} → ¬ Q {1, 4, 5, 7} → ¬ Q {2, 4, 5, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 7, 9} → False := by
  intro a297 n186 n242 n277 n316 n319 n320
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 5, 7} {4, 5, 7} a297 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n186 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 7} = {0, 4, 5, 7} by decide)) hS)
  · exact n242 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 7} = {1, 4, 5, 7} by decide)) hS)
  · exact n277 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 7} = {2, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n319 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 7} = {4, 5, 7, 8} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 7} = {4, 5, 7, 9} by decide)) hS)

theorem c1532 (h : TenSystem T Q) :
    T {4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 8, 9} → False := by
  intro a103 n187 n243 n278 n298 n317 n319 n321
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 5, 8} a103
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n187 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact n278 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact n298 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 8} = {4, 5, 8, 9} by decide)) hS)

theorem c1533 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a187 n103
  exact n103 (h.down {0, 4, 5, 8} {4, 5, 8} a187 (by decide) (by decide))

theorem c1534 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 8, 9} → False := by
  intro a187 n243 n278 n298 n317 n319 n321
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 8} {4, 5, 8} a187 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n243 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact n278 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact n298 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 8} = {4, 5, 8, 9} by decide)) hS)

theorem c1535 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a243 n103
  exact n103 (h.down {1, 4, 5, 8} {4, 5, 8} a243 (by decide) (by decide))

theorem c1536 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 8, 9} → False := by
  intro a243 n187 n278 n298 n317 n319 n321
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 5, 8} {4, 5, 8} a243 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n187 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n278 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact n298 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 8} = {4, 5, 8, 9} by decide)) hS)

theorem c1538 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 8, 9} → False := by
  intro a278 n187 n243 n298 n317 n319 n321
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 5, 8} {4, 5, 8} a278 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n187 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 8} = {4, 5, 8, 9} by decide)) hS)

theorem c1539 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {4, 5, 8} → False := by
  intro a298 n103
  exact n103 (h.down {3, 4, 5, 8} {4, 5, 8} a298 (by decide) (by decide))

theorem c1540 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ Q {0, 4, 5, 8} → ¬ Q {1, 4, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {4, 5, 8, 9} → False := by
  intro a298 n187 n243 n278 n317 n319 n321
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 5, 8} {4, 5, 8} a298 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n187 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 8} = {0, 4, 5, 8} by decide)) hS)
  · exact n243 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 8} = {1, 4, 5, 8} by decide)) hS)
  · exact n278 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 5, 8} = {4, 5, 8, 9} by decide)) hS)

theorem c1547 (h : TenSystem T Q) :
    T {4, 5, 9} → ¬ Q {0, 4, 5, 9} → ¬ Q {1, 4, 5, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 5, 8, 9} → False := by
  intro a104 n188 n244 n279 n299 n318 n320 n321
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 5, 9} a104
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n188 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 5, 9} = {0, 4, 5, 9} by decide)) hS)
  · exact n244 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 9} = {1, 4, 5, 9} by decide)) hS)
  · exact n279 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact n299 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n321 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1549 (h : TenSystem T Q) :
    Q {0, 4, 5, 9} → ¬ Q {1, 4, 5, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 5, 8, 9} → False := by
  intro a188 n244 n279 n299 n318 n320 n321
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 5, 9} {4, 5, 9} a188 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n244 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 5, 9} = {1, 4, 5, 9} by decide)) hS)
  · exact n279 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 5, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact n299 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 5, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 5, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 5, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n321 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 5, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1562 (h : TenSystem T Q) :
    T {4, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 7, 9} → False := by
  intro a105 n189 n245 n280 n300 n316 n322 n323
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 6, 7} a105
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n189 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact n245 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact n300 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 7} = {4, 6, 7, 8} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 7} = {4, 6, 7, 9} by decide)) hS)

theorem c1563 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a189 n105
  exact n105 (h.down {0, 4, 6, 7} {4, 6, 7} a189 (by decide) (by decide))

theorem c1564 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 7, 9} → False := by
  intro a189 n245 n280 n300 n316 n322 n323
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 7} {4, 6, 7} a189 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n245 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact n300 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 7} = {4, 6, 7, 8} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 7} = {4, 6, 7, 9} by decide)) hS)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases019
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases019.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1644 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {4, 8, 9} → False := by
  intro a305 n110
  exact n110 (h.down {3, 4, 8, 9} {4, 8, 9} a305 (by decide) (by decide))

theorem c1652 (h : TenSystem T Q) :
    T {5, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 7, 9} → False := by
  intro a111 n195 n251 n286 n306 n316 n326 n327
  obtain ⟨S, hS, hUS⟩ := h.pure {5, 6, 7} a111
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n195 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact n251 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact n286 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 7} = {2, 5, 6, 7} by decide)) hS)
  · exact n306 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 7} = {3, 5, 6, 7} by decide)) hS)
  · exact n316 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 6, 7} = {5, 6, 7, 8} by decide)) hS)
  · exact n327 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 7} = {5, 6, 7, 9} by decide)) hS)

theorem c1653 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a195 n111
  exact n111 (h.down {0, 5, 6, 7} {5, 6, 7} a195 (by decide) (by decide))

theorem c1655 (h : TenSystem T Q) :
    Q {1, 5, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a251 n111
  exact n111 (h.down {1, 5, 6, 7} {5, 6, 7} a251 (by decide) (by decide))

theorem c1657 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a286 n111
  exact n111 (h.down {2, 5, 6, 7} {5, 6, 7} a286 (by decide) (by decide))

theorem c1659 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a306 n111
  exact n111 (h.down {3, 5, 6, 7} {5, 6, 7} a306 (by decide) (by decide))

theorem c1660 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ Q {0, 5, 6, 7} → ¬ Q {1, 5, 6, 7} → ¬ Q {2, 5, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 7, 9} → False := by
  intro a306 n195 n251 n286 n316 n326 n327
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 7} {5, 6, 7} a306 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n195 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 7} = {0, 5, 6, 7} by decide)) hS)
  · exact n251 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 7} = {1, 5, 6, 7} by decide)) hS)
  · exact n286 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 7} = {2, 5, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 6, 7} = {5, 6, 7, 8} by decide)) hS)
  · exact n327 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 7} = {5, 6, 7, 9} by decide)) hS)

theorem c1667 (h : TenSystem T Q) :
    T {5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 8, 9} → False := by
  intro a112 n196 n252 n287 n307 n317 n326 n328
  obtain ⟨S, hS, hUS⟩ := h.pure {5, 6, 8} a112
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n196 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 8} = {5, 6, 8, 9} by decide)) hS)

theorem c1668 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {5, 6, 8} → False := by
  intro a196 n112
  exact n112 (h.down {0, 5, 6, 8} {5, 6, 8} a196 (by decide) (by decide))

theorem c1669 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 8, 9} → False := by
  intro a196 n252 n287 n307 n317 n326 n328
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 6, 8} {5, 6, 8} a196 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n252 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 8} = {5, 6, 8, 9} by decide)) hS)

theorem c1670 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ T {5, 6, 8} → False := by
  intro a252 n112
  exact n112 (h.down {1, 5, 6, 8} {5, 6, 8} a252 (by decide) (by decide))

theorem c1671 (h : TenSystem T Q) :
    Q {1, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 8, 9} → False := by
  intro a252 n196 n287 n307 n317 n326 n328
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 6, 8} {5, 6, 8} a252 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n196 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n287 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 8} = {5, 6, 8, 9} by decide)) hS)

theorem c1672 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {5, 6, 8} → False := by
  intro a287 n112
  exact n112 (h.down {2, 5, 6, 8} {5, 6, 8} a287 (by decide) (by decide))

theorem c1673 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 8, 9} → False := by
  intro a287 n196 n252 n307 n317 n326 n328
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 6, 8} {5, 6, 8} a287 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n196 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n317 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 8} = {5, 6, 8, 9} by decide)) hS)

theorem c1674 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {5, 6, 8} → False := by
  intro a307 n112
  exact n112 (h.down {3, 5, 6, 8} {5, 6, 8} a307 (by decide) (by decide))

theorem c1675 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ Q {0, 5, 6, 8} → ¬ Q {1, 5, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 6, 8, 9} → False := by
  intro a307 n196 n252 n287 n317 n326 n328
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 8} {5, 6, 8} a307 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n196 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 8} = {0, 5, 6, 8} by decide)) hS)
  · exact n252 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 8} = {1, 5, 6, 8} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 6, 8} = {5, 6, 8, 9} by decide)) hS)

theorem c1682 (h : TenSystem T Q) :
    T {5, 6, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {5, 6, 8, 9} → False := by
  intro a113 n197 n253 n288 n308 n318 n327 n328
  obtain ⟨S, hS, hUS⟩ := h.pure {5, 6, 9} a113
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n197 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 9} = {0, 5, 6, 9} by decide)) hS)
  · exact n253 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact n288 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n327 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 6, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1684 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {5, 6, 8, 9} → False := by
  intro a197 n253 n288 n308 n318 n327 n328
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 6, 9} {5, 6, 9} a197 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n253 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact n288 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact n318 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n327 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 6, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1689 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → ¬ T {5, 6, 9} → False := by
  intro a308 n113
  exact n113 (h.down {3, 5, 6, 9} {5, 6, 9} a308 (by decide) (by decide))

theorem c1690 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → ¬ Q {0, 5, 6, 9} → ¬ Q {1, 5, 6, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {5, 6, 8, 9} → False := by
  intro a308 n197 n253 n288 n318 n327 n328
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 9} {5, 6, 9} a308 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n197 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 6, 9} = {0, 5, 6, 9} by decide)) hS)
  · exact n253 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 6, 9} = {1, 5, 6, 9} by decide)) hS)
  · exact n288 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 6, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n327 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 6, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact n328 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 6, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1697 (h : TenSystem T Q) :
    T {5, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 7, 8, 9} → False := by
  intro a114 n198 n254 n289 n309 n319 n326 n329
  obtain ⟨S, hS, hUS⟩ := h.pure {5, 7, 8} a114
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n198 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact n289 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 7, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 7, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 7, 8} = {5, 7, 8, 9} by decide)) hS)

theorem c1698 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {5, 7, 8} → False := by
  intro a198 n114
  exact n114 (h.down {0, 5, 7, 8} {5, 7, 8} a198 (by decide) (by decide))

theorem c1699 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 7, 8, 9} → False := by
  intro a198 n254 n289 n309 n319 n326 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 7, 8} {5, 7, 8} a198 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n254 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact n289 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 7, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 7, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 7, 8} = {5, 7, 8, 9} by decide)) hS)

theorem c1700 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ T {5, 7, 8} → False := by
  intro a254 n114
  exact n114 (h.down {1, 5, 7, 8} {5, 7, 8} a254 (by decide) (by decide))

theorem c1701 (h : TenSystem T Q) :
    Q {1, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 7, 8, 9} → False := by
  intro a254 n198 n289 n309 n319 n326 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 7, 8} {5, 7, 8} a254 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n198 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n289 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 7, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 7, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 7, 8} = {5, 7, 8, 9} by decide)) hS)

theorem c1703 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 7, 8, 9} → False := by
  intro a289 n198 n254 n309 n319 n326 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 7, 8} {5, 7, 8} a289 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n198 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n309 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 7, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact n319 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 7, 8} = {5, 7, 8, 9} by decide)) hS)

theorem c1704 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {5, 7, 8} → False := by
  intro a309 n114
  exact n114 (h.down {3, 5, 7, 8} {5, 7, 8} a309 (by decide) (by decide))

theorem c1705 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ Q {0, 5, 7, 8} → ¬ Q {1, 5, 7, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {4, 5, 7, 8} → ¬ Q {5, 6, 7, 8} → ¬ Q {5, 7, 8, 9} → False := by
  intro a309 n198 n254 n289 n319 n326 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 7, 8} {5, 7, 8} a309 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n198 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 7, 8} = {0, 5, 7, 8} by decide)) hS)
  · exact n254 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 7, 8} = {1, 5, 7, 8} by decide)) hS)
  · exact n289 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 7, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n319 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 8} = {4, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n326 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 8} = {5, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (9 : Labels) {5, 7, 8} = {5, 7, 8, 9} by decide)) hS)

theorem c1712 (h : TenSystem T Q) :
    T {5, 7, 9} → ¬ Q {0, 5, 7, 9} → ¬ Q {1, 5, 7, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a115 n199 n255 n290 n310 n320 n327 n329
  obtain ⟨S, hS, hUS⟩ := h.pure {5, 7, 9} a115
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n199 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 7, 9} = {0, 5, 7, 9} by decide)) hS)
  · exact n255 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 7, 9} = {1, 5, 7, 9} by decide)) hS)
  · exact n290 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 7, 9} = {2, 5, 7, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n327 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 7, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1715 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ T {5, 7, 9} → False := by
  intro a255 n115
  exact n115 (h.down {1, 5, 7, 9} {5, 7, 9} a255 (by decide) (by decide))

theorem c1716 (h : TenSystem T Q) :
    Q {1, 5, 7, 9} → ¬ Q {0, 5, 7, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {5, 6, 7, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a255 n199 n290 n310 n320 n327 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 7, 9} {5, 7, 9} a255 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n199 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 7, 9} = {0, 5, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n290 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 7, 9} = {2, 5, 7, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n320 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n327 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 7, 9} = {5, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n329 (Eq.mp (congrArg Q (show insert (8 : Labels) {5, 7, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1717 (h : TenSystem T Q) :
    Q {2, 5, 7, 9} → ¬ T {5, 7, 9} → False := by
  intro a290 n115
  exact n115 (h.down {2, 5, 7, 9} {5, 7, 9} a290 (by decide) (by decide))

theorem c1719 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → ¬ T {5, 7, 9} → False := by
  intro a310 n115
  exact n115 (h.down {3, 5, 7, 9} {5, 7, 9} a310 (by decide) (by decide))

theorem c1727 (h : TenSystem T Q) :
    T {5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a116 n200 n256 n291 n311 n321 n328 n329
  obtain ⟨S, hS, hUS⟩ := h.pure {5, 8, 9} a116
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n200 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 8, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact n256 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact n291 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 8, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n321 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1728 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a200 n116
  exact n116 (h.down {0, 5, 8, 9} {5, 8, 9} a200 (by decide) (by decide))

theorem c1729 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ Q {1, 5, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a200 n256 n291 n311 n321 n328 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 5, 8, 9} {5, 8, 9} a200 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n256 (Eq.mp (congrArg Q (show insert (1 : Labels) {5, 8, 9} = {1, 5, 8, 9} by decide)) hS)
  · exact n291 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 8, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n321 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1730 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a256 n116
  exact n116 (h.down {1, 5, 8, 9} {5, 8, 9} a256 (by decide) (by decide))

theorem c1731 (h : TenSystem T Q) :
    Q {1, 5, 8, 9} → ¬ Q {0, 5, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {5, 6, 8, 9} → ¬ Q {5, 7, 8, 9} → False := by
  intro a256 n200 n291 n311 n321 n328 n329
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 5, 8, 9} {5, 8, 9} a256 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {5, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n200 (Eq.mp (congrArg Q (show insert (0 : Labels) {5, 8, 9} = {0, 5, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n291 (Eq.mp (congrArg Q (show insert (2 : Labels) {5, 8, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (3 : Labels) {5, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n321 (Eq.mp (congrArg Q (show insert (4 : Labels) {5, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n328 (Eq.mp (congrArg Q (show insert (6 : Labels) {5, 8, 9} = {5, 6, 8, 9} by decide)) hS)
  · exact n329 (Eq.mp (congrArg Q (show insert (7 : Labels) {5, 8, 9} = {5, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases021
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases021.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1810 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 7} → ¬ T {5, 8, 9} → False := by
  intro a121 n105 n116
  have hc := h.complementary {0, 1, 2, 3} {4, 6, 7} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n105 (hc.mpr n116)

theorem c1811 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 7} → T {5, 8, 9} → False := by
  intro a121 a105 a116
  have hc := h.complementary {0, 1, 2, 3} {4, 6, 7} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a105 a116

theorem c1812 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 8} → ¬ T {5, 7, 9} → False := by
  intro a121 n106 n115
  have hc := h.complementary {0, 1, 2, 3} {4, 6, 8} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 6, 8} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n106 (hc.mpr n115)

theorem c1813 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 8} → T {5, 7, 9} → False := by
  intro a121 a106 a115
  have hc := h.complementary {0, 1, 2, 3} {4, 6, 8} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 6, 8} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a106 a115

theorem c1814 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 9} → ¬ T {5, 7, 8} → False := by
  intro a121 n107 n114
  have hc := h.complementary {0, 1, 2, 3} {4, 6, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 6, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n107 (hc.mpr n114)

theorem c1815 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 9} → T {5, 7, 8} → False := by
  intro a121 a107 a114
  have hc := h.complementary {0, 1, 2, 3} {4, 6, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 6, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a107 a114

theorem c1816 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 7, 8} → ¬ T {5, 6, 9} → False := by
  intro a121 n108 n113
  have hc := h.complementary {0, 1, 2, 3} {4, 7, 8} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 7, 8} = {5, 6, 9} := by decide
  rw [he] at hc
  exact n108 (hc.mpr n113)

theorem c1817 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 7, 8} → T {5, 6, 9} → False := by
  intro a121 a108 a113
  have hc := h.complementary {0, 1, 2, 3} {4, 7, 8} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 7, 8} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a108 a113

theorem c1818 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 7, 9} → ¬ T {5, 6, 8} → False := by
  intro a121 n109 n112
  have hc := h.complementary {0, 1, 2, 3} {4, 7, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 7, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n109 (hc.mpr n112)

theorem c1819 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 7, 9} → T {5, 6, 8} → False := by
  intro a121 a109 a112
  have hc := h.complementary {0, 1, 2, 3} {4, 7, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 7, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a109 a112

theorem c1820 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 8, 9} → ¬ T {5, 6, 7} → False := by
  intro a121 n110 n111
  have hc := h.complementary {0, 1, 2, 3} {4, 8, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 8, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n110 (hc.mpr n111)

theorem c1821 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 8, 9} → T {5, 6, 7} → False := by
  intro a121 a110 a111
  have hc := h.complementary {0, 1, 2, 3} {4, 8, 9} a121 (by decide) (by decide)
  have he : ( {0, 1, 2, 3} : Finset Labels)ᶜ \ {4, 8, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a110 a111

theorem c1822 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {4, 5, 7} → ¬ T {4, 5, 8} → False := by
  intro a121 n101 n102 n103
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 5} {6, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)

theorem c1823 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {4, 5, 7} → T {4, 5, 8} → False := by
  intro a121 a101 a102 a103
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 5} {6, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) a103)

theorem c1824 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {4, 5, 7} → ¬ T {4, 5, 9} → False := by
  intro a121 n101 n102 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 5} {6, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c1825 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {4, 5, 7} → T {4, 5, 9} → False := by
  intro a121 a101 a102 a104
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 5} {6, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) a104)

theorem c1826 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {4, 5, 8} → ¬ T {4, 5, 9} → False := by
  intro a121 n101 n103 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 5} {6, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c1828 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {4, 5, 8} → ¬ T {4, 5, 9} → False := by
  intro a121 n102 n103 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 5} {7, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n102 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c1830 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 8} → False := by
  intro a121 n101 n105 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 6} {5, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) ht)

theorem c1831 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {4, 6, 7} → T {4, 6, 8} → False := by
  intro a121 a101 a105 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 6} {5, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c1832 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a121 n101 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 6} {5, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c1833 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a121 a101 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 6} {5, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c1834 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {4, 6, 8} → ¬ T {4, 6, 9} → False := by
  intro a121 n101 n106 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 6} {5, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c1835 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {4, 6, 8} → T {4, 6, 9} → False := by
  intro a121 a101 a106 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 6} {5, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c1836 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 7} → ¬ T {4, 6, 8} → ¬ T {4, 6, 9} → False := by
  intro a121 n105 n106 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 6} {7, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c1837 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 7} → T {4, 6, 8} → T {4, 6, 9} → False := by
  intro a121 a105 a106 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 6} {7, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c1838 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 8} → False := by
  intro a121 n102 n105 n108
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 7} {5, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n102 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)

theorem c1840 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a121 n102 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 7} {5, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n102 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c1841 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a121 a102 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 7} {5, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c1842 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {4, 7, 8} → ¬ T {4, 7, 9} → False := by
  intro a121 n102 n108 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 7} {5, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n102 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c1843 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 7} → T {4, 7, 8} → T {4, 7, 9} → False := by
  intro a121 a102 a108 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 7} {5, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c1844 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 7} → ¬ T {4, 7, 8} → ¬ T {4, 7, 9} → False := by
  intro a121 n105 n108 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 7} {6, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c1845 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 7} → T {4, 7, 8} → T {4, 7, 9} → False := by
  intro a121 a105 a108 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 7} {6, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c1846 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {4, 6, 8} → ¬ T {4, 7, 8} → False := by
  intro a121 n103 n106 n108
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 8} {5, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n103 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) ht)

theorem c1847 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {4, 6, 8} → T {4, 7, 8} → False := by
  intro a121 a103 a106 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 8} {5, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)

theorem c1848 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {4, 6, 8} → ¬ T {4, 8, 9} → False := by
  intro a121 n103 n106 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 8} {5, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n103 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) ht)

theorem c1849 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {4, 6, 8} → T {4, 8, 9} → False := by
  intro a121 a103 a106 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 8} {5, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) a110)

theorem c1850 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {4, 7, 8} → ¬ T {4, 8, 9} → False := by
  intro a121 n103 n108 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 8} {5, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n103 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) ht)

theorem c1851 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {4, 7, 8} → T {4, 8, 9} → False := by
  intro a121 a103 a108 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 8} {5, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) a110)

theorem c1852 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 8} → ¬ T {4, 7, 8} → ¬ T {4, 8, 9} → False := by
  intro a121 n106 n108 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 8} {6, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n106 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) ht)

theorem c1853 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 8} → T {4, 7, 8} → T {4, 8, 9} → False := by
  intro a121 a106 a108 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 8} {6, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 8} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) a110)

theorem c1854 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 9} → ¬ T {4, 6, 9} → ¬ T {4, 7, 9} → False := by
  intro a121 n104 n107 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 9} {5, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n104 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)

theorem c1855 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a121 a104 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 9} {5, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c1856 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 9} → ¬ T {4, 6, 9} → ¬ T {4, 8, 9} → False := by
  intro a121 n104 n107 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 9} {5, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n104 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) ht)

theorem c1857 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 9} → T {4, 6, 9} → T {4, 8, 9} → False := by
  intro a121 a104 a107 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 9} {5, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases022
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases022.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1858 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 9} → ¬ T {4, 7, 9} → ¬ T {4, 8, 9} → False := by
  intro a121 n104 n109 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 9} {5, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n104 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) ht)

theorem c1860 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 9} → ¬ T {4, 7, 9} → ¬ T {4, 8, 9} → False := by
  intro a121 n107 n109 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {4, 9} {6, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) ht)

theorem c1861 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a121 a107 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {4, 9} {6, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c1865 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {5, 6, 7} → T {5, 6, 9} → False := by
  intro a121 a101 a111 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 6} {4, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c1866 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 6} → ¬ T {5, 6, 8} → ¬ T {5, 6, 9} → False := by
  intro a121 n101 n112 n113
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 6} {4, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n101 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) ht)

theorem c1867 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 6} → T {5, 6, 8} → T {5, 6, 9} → False := by
  intro a121 a101 a112 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 6} {4, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c1868 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 6, 7} → ¬ T {5, 6, 8} → ¬ T {5, 6, 9} → False := by
  intro a121 n111 n112 n113
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 6} {7, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) ht)

theorem c1869 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 6, 7} → T {5, 6, 8} → T {5, 6, 9} → False := by
  intro a121 a111 a112 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 6} {7, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c1870 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {5, 6, 7} → ¬ T {5, 7, 8} → False := by
  intro a121 n102 n111 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 7} {4, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 7} = {5, 7, 8} by decide)) ht)

theorem c1872 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 7} → ¬ T {5, 6, 7} → ¬ T {5, 7, 9} → False := by
  intro a121 n102 n111 n115
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 7} {4, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) ht)

theorem c1878 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a121 n103 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 8} {4, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c1879 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {5, 6, 8} → T {5, 7, 8} → False := by
  intro a121 a103 a112 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 8} {4, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c1880 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a121 n103 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 8} {4, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c1881 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a121 a103 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 8} {4, 6, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c1882 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 8} → ¬ T {5, 7, 8} → ¬ T {5, 8, 9} → False := by
  intro a121 n103 n114 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 8} {4, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c1883 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 8} → T {5, 7, 8} → T {5, 8, 9} → False := by
  intro a121 a103 a114 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 8} {4, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c1884 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → ¬ T {5, 8, 9} → False := by
  intro a121 n112 n114 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 8} {6, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c1885 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 6, 8} → T {5, 7, 8} → T {5, 8, 9} → False := by
  intro a121 a112 a114 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 8} {6, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c1886 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 9} → ¬ T {5, 6, 9} → ¬ T {5, 7, 9} → False := by
  intro a121 n104 n113 n115
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 9} {4, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n104 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) ht)

theorem c1887 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 9} → T {5, 6, 9} → T {5, 7, 9} → False := by
  intro a121 a104 a113 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 9} {4, 6, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)

theorem c1889 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 5, 9} → T {5, 6, 9} → T {5, 8, 9} → False := by
  intro a121 a104 a113 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 9} {4, 6, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c1890 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 5, 9} → ¬ T {5, 7, 9} → ¬ T {5, 8, 9} → False := by
  intro a121 n104 n115 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {5, 9} {4, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n104 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) ht)

theorem c1893 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 6, 9} → T {5, 7, 9} → T {5, 8, 9} → False := by
  intro a121 a113 a115 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {5, 9} {6, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c1894 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 7} → ¬ T {5, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a121 n105 n111 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 7} {4, 5, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c1895 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 7} → T {5, 6, 7} → T {6, 7, 8} → False := by
  intro a121 a105 a111 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 7} {4, 5, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)

theorem c1896 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 7} → ¬ T {5, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a121 n105 n111 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 7} {4, 5, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c1897 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a121 a105 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 7} {4, 5, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c1898 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 7} → ¬ T {6, 7, 8} → ¬ T {6, 7, 9} → False := by
  intro a121 n105 n117 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 7} {4, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c1899 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 7} → T {6, 7, 8} → T {6, 7, 9} → False := by
  intro a121 a105 a117 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 7} {4, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c1900 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 6, 7} → ¬ T {6, 7, 8} → ¬ T {6, 7, 9} → False := by
  intro a121 n111 n117 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 7} {5, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c1901 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {5, 6, 7} → T {6, 7, 8} → T {6, 7, 9} → False := by
  intro a121 a111 a117 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 7} {5, 8, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c1902 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 8} → ¬ T {5, 6, 8} → ¬ T {6, 7, 8} → False := by
  intro a121 n106 n112 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 8} {4, 5, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) ht)

theorem c1903 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 8} → T {5, 6, 8} → T {6, 7, 8} → False := by
  intro a121 a106 a112 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 8} {4, 5, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)

theorem c1904 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 8} → ¬ T {5, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a121 n106 n112 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 8} {4, 5, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c1906 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 8} → ¬ T {6, 7, 8} → ¬ T {6, 8, 9} → False := by
  intro a121 n106 n117 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 8} {4, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c1907 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 8} → T {6, 7, 8} → T {6, 8, 9} → False := by
  intro a121 a106 a117 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 8} {4, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) a106)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) a119)

theorem c1908 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {5, 6, 8} → ¬ T {6, 7, 8} → ¬ T {6, 8, 9} → False := by
  intro a121 n112 n117 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 8} {5, 7, 9} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c1910 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 9} → ¬ T {5, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a121 n107 n113 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 9} {4, 5, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c1911 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 9} → T {5, 6, 9} → T {6, 7, 9} → False := by
  intro a121 a107 a113 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 9} {4, 5, 7} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c1912 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 9} → ¬ T {5, 6, 9} → ¬ T {6, 8, 9} → False := by
  intro a121 n107 n113 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 9} {4, 5, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) ht)

theorem c1913 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → T {4, 6, 9} → T {5, 6, 9} → T {6, 8, 9} → False := by
  intro a121 a107 a113 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 3} {6, 9} {4, 5, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c1914 (h : TenSystem T Q) :
    Q {0, 1, 2, 3} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → ¬ T {6, 8, 9} → False := by
  intro a121 n107 n118 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 3} {6, 9} {4, 7, 8} a121 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases028
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases028.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c4939 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → T {2, 3, 9} → T {2, 5, 9} → T {2, 8, 9} → False := by
  intro a143 a70 a79 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 7} {2, 9} {3, 5, 8} a143 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c4978 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → ¬ T {2, 4, 5} → ¬ T {4, 5, 8} → ¬ T {4, 5, 9} → False := by
  intro a143 n71 n103 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 6, 7} {4, 5} {2, 8, 9} a143 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c5003 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → T {2, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a143 a78 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 7} {5, 8} {2, 4, 9} a143 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c5004 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a143 n93 n103 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 6, 7} {5, 8} {3, 4, 9} a143 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c5005 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → T {3, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a143 a93 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 7} {5, 8} {3, 4, 9} a143 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c5024 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → ¬ T {2, 3, 5} → ¬ T {4, 7, 9} → False := by
  intro a144 n66 n109
  have hc := h.complementary {0, 1, 6, 8} {2, 3, 5} a144 (by decide) (by decide)
  have he : ( {0, 1, 6, 8} : Finset Labels)ᶜ \ {2, 3, 5} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n66 (hc.mpr n109)

theorem c5028 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → ¬ T {2, 3, 9} → ¬ T {4, 5, 7} → False := by
  intro a144 n70 n102
  have hc := h.complementary {0, 1, 6, 8} {2, 3, 9} a144 (by decide) (by decide)
  have he : ( {0, 1, 6, 8} : Finset Labels)ᶜ \ {2, 3, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n70 (hc.mpr n102)

theorem c5031 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → T {2, 4, 5} → T {3, 7, 9} → False := by
  intro a144 a71 a99
  have hc := h.complementary {0, 1, 6, 8} {2, 4, 5} a144 (by decide) (by decide)
  have he : ( {0, 1, 6, 8} : Finset Labels)ᶜ \ {2, 4, 5} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a71 a99

theorem c5089 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → T {3, 4, 5} → T {3, 4, 7} → T {3, 4, 9} → False := by
  intro a144 a86 a88 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 8} {3, 4} {5, 7, 9} a144 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c5115 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → T {2, 4, 5} → T {3, 4, 5} → T {4, 5, 7} → False := by
  intro a144 a71 a86 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 8} {4, 5} {2, 3, 7} a144 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c5137 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → T {3, 4, 9} → T {4, 5, 9} → T {4, 7, 9} → False := by
  intro a144 a90 a104 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 8} {4, 9} {3, 5, 7} a144 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c5142 (h : TenSystem T Q) :
    Q {0, 1, 6, 8} → ¬ T {2, 5, 7} → ¬ T {4, 5, 7} → ¬ T {5, 7, 9} → False := by
  intro a144 n77 n102 n115
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 6, 8} {5, 7} {2, 4, 9} a144 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n77 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 7} = {2, 5, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) ht)

theorem c5171 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → T {2, 4, 5} → T {3, 7, 8} → False := by
  intro a145 a71 a98
  have hc := h.complementary {0, 1, 6, 9} {2, 4, 5} a145 (by decide) (by decide)
  have he : ( {0, 1, 6, 9} : Finset Labels)ᶜ \ {2, 4, 5} = {3, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a71 a98

theorem c5173 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → T {2, 4, 7} → T {3, 5, 8} → False := by
  intro a145 a73 a93
  have hc := h.complementary {0, 1, 6, 9} {2, 4, 7} a145 (by decide) (by decide)
  have he : ( {0, 1, 6, 9} : Finset Labels)ᶜ \ {2, 4, 7} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a73 a93

theorem c5179 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → T {2, 5, 8} → T {3, 4, 7} → False := by
  intro a145 a78 a88
  have hc := h.complementary {0, 1, 6, 9} {2, 5, 8} a145 (by decide) (by decide)
  have he : ( {0, 1, 6, 9} : Finset Labels)ᶜ \ {2, 5, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a78 a88

theorem c5229 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → T {3, 4, 5} → T {3, 4, 7} → T {3, 4, 8} → False := by
  intro a145 a86 a88 a89
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 9} {3, 4} {5, 7, 8} a145 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)

theorem c5255 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → T {2, 4, 5} → T {3, 4, 5} → T {4, 5, 7} → False := by
  intro a145 a71 a86 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 9} {4, 5} {2, 3, 7} a145 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c5292 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a145 n93 n103 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 6, 9} {5, 8} {3, 4, 7} a145 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c5293 (h : TenSystem T Q) :
    Q {0, 1, 6, 9} → T {3, 5, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  intro a145 a93 a103 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 6, 9} {5, 8} {3, 4, 7} a145 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c5306 (h : TenSystem T Q) :
    Q {0, 1, 7, 8} → ¬ T {2, 3, 6} → ¬ T {4, 5, 9} → False := by
  intro a146 n67 n104
  have hc := h.complementary {0, 1, 7, 8} {2, 3, 6} a146 (by decide) (by decide)
  have he : ( {0, 1, 7, 8} : Finset Labels)ᶜ \ {2, 3, 6} = {4, 5, 9} := by decide
  rw [he] at hc
  exact n67 (hc.mpr n104)

theorem c5313 (h : TenSystem T Q) :
    Q {0, 1, 7, 8} → T {2, 4, 6} → T {3, 5, 9} → False := by
  intro a146 a72 a94
  have hc := h.complementary {0, 1, 7, 8} {2, 4, 6} a146 (by decide) (by decide)
  have he : ( {0, 1, 7, 8} : Finset Labels)ᶜ \ {2, 4, 6} = {3, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a72 a94

theorem c5369 (h : TenSystem T Q) :
    Q {0, 1, 7, 8} → T {3, 4, 5} → T {3, 4, 6} → T {3, 4, 9} → False := by
  intro a146 a86 a87 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 7, 8} {3, 4} {5, 6, 9} a146 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c5442 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → ¬ T {2, 3, 4} → ¬ T {5, 6, 8} → False := by
  intro a147 n65 n112
  have hc := h.complementary {0, 1, 7, 9} {2, 3, 4} a147 (by decide) (by decide)
  have he : ( {0, 1, 7, 9} : Finset Labels)ᶜ \ {2, 3, 4} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n65 (hc.mpr n112)

theorem c5449 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → T {2, 3, 8} → T {4, 5, 6} → False := by
  intro a147 a69 a101
  have hc := h.complementary {0, 1, 7, 9} {2, 3, 8} a147 (by decide) (by decide)
  have he : ( {0, 1, 7, 9} : Finset Labels)ᶜ \ {2, 3, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a69 a101

theorem c5501 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → T {2, 4, 8} → T {2, 5, 8} → T {2, 6, 8} → False := by
  intro a147 a74 a78 a81
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 7, 9} {2, 8} {4, 5, 6} a147 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 8} = {2, 4, 8} by decide)) a74)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 8} = {2, 6, 8} by decide)) a81)

theorem c5509 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → T {3, 4, 5} → T {3, 4, 6} → T {3, 4, 8} → False := by
  intro a147 a86 a87 a89
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 7, 9} {3, 4} {5, 6, 8} a147 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)

theorem c5535 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → T {2, 4, 5} → T {3, 4, 5} → T {4, 5, 6} → False := by
  intro a147 a71 a86 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 7, 9} {4, 5} {2, 3, 6} a147 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c5571 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → T {2, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a147 a78 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 7, 9} {5, 8} {2, 4, 6} a147 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c5580 (h : TenSystem T Q) :
    Q {0, 1, 7, 9} → ¬ T {3, 6, 8} → ¬ T {4, 6, 8} → ¬ T {5, 6, 8} → False := by
  intro a147 n96 n106 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 7, 9} {6, 8} {3, 4, 5} a147 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)

theorem c5591 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → T {2, 4, 5} → T {3, 6, 7} → False := by
  intro a148 a71 a95
  have hc := h.complementary {0, 1, 8, 9} {2, 4, 5} a148 (by decide) (by decide)
  have he : ( {0, 1, 8, 9} : Finset Labels)ᶜ \ {2, 4, 5} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a71 a95

theorem c5595 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → T {2, 4, 7} → T {3, 5, 6} → False := by
  intro a148 a73 a91
  have hc := h.complementary {0, 1, 8, 9} {2, 4, 7} a148 (by decide) (by decide)
  have he : ( {0, 1, 8, 9} : Finset Labels)ᶜ \ {2, 4, 7} = {3, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a73 a91

theorem c5611 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → T {2, 3, 4} → T {2, 4, 5} → T {2, 4, 6} → False := by
  intro a148 a65 a71 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 8, 9} {2, 4} {3, 5, 6} a148 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)

theorem c5685 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → T {2, 4, 6} → T {3, 4, 6} → T {4, 6, 7} → False := by
  intro a148 a72 a87 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 8, 9} {4, 6} {2, 3, 7} a148 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c5712 (h : TenSystem T Q) :
    Q {0, 1, 8, 9} → ¬ T {3, 5, 7} → ¬ T {4, 5, 7} → ¬ T {5, 6, 7} → False := by
  intro a148 n92 n102 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 8, 9} {5, 7} {3, 4, 6} a148 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) ht)

theorem c5723 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 5, 6} → T {7, 8, 9} → False := by
  intro a149 a55 a120
  have hc := h.complementary {0, 2, 3, 4} {1, 5, 6} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 5, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a55 a120

theorem c5727 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 5, 8} → T {6, 7, 9} → False := by
  intro a149 a57 a118
  have hc := h.complementary {0, 2, 3, 4} {1, 5, 8} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a57 a118

theorem c5728 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ T {1, 5, 9} → ¬ T {6, 7, 8} → False := by
  intro a149 n58 n117
  have hc := h.complementary {0, 2, 3, 4} {1, 5, 9} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 5, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n58 (hc.mpr n117)

theorem c5729 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 5, 9} → T {6, 7, 8} → False := by
  intro a149 a58 a117
  have hc := h.complementary {0, 2, 3, 4} {1, 5, 9} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 5, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a58 a117

theorem c5731 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 6, 7} → T {5, 8, 9} → False := by
  intro a149 a59 a116
  have hc := h.complementary {0, 2, 3, 4} {1, 6, 7} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a59 a116

theorem c5738 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ T {1, 7, 9} → ¬ T {5, 6, 8} → False := by
  intro a149 n63 n112
  have hc := h.complementary {0, 2, 3, 4} {1, 7, 9} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 7, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n63 (hc.mpr n112)

theorem c5739 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 7, 9} → T {5, 6, 8} → False := by
  intro a149 a63 a112
  have hc := h.complementary {0, 2, 3, 4} {1, 7, 9} a149 (by decide) (by decide)
  have he : ( {0, 2, 3, 4} : Finset Labels)ᶜ \ {1, 7, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a63 a112

theorem c5746 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ T {1, 5, 6} → ¬ T {1, 5, 8} → ¬ T {1, 5, 9} → False := by
  intro a149 n55 n57 n58
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 4} {1, 5} {6, 8, 9} a149 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n55 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 5} = {1, 5, 8} by decide)) ht)
  · exact n58 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 5} = {1, 5, 9} by decide)) ht)

theorem c5801 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a149 a57 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 4} {5, 8} {1, 6, 9} a149 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c5848 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → ¬ T {1, 7, 9} → ¬ T {5, 7, 9} → ¬ T {7, 8, 9} → False := by
  intro a149 n63 n115 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 4} {7, 9} {1, 5, 8} a149 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n63 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) ht)

theorem c5855 (h : TenSystem T Q) :
    Q {0, 2, 3, 4} → T {1, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a149 a64 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 4} {8, 9} {1, 5, 6} a149 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c5863 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 4, 6} → T {7, 8, 9} → False := by
  intro a150 a51 a120
  have hc := h.complementary {0, 2, 3, 5} {1, 4, 6} a150 (by decide) (by decide)
  have he : ( {0, 2, 3, 5} : Finset Labels)ᶜ \ {1, 4, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a51 a120

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases029
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases029.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c5867 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 4, 8} → T {6, 7, 9} → False := by
  intro a150 a53 a118
  have hc := h.complementary {0, 2, 3, 5} {1, 4, 8} a150 (by decide) (by decide)
  have he : ( {0, 2, 3, 5} : Finset Labels)ᶜ \ {1, 4, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a53 a118

theorem c5872 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → ¬ T {1, 6, 8} → ¬ T {4, 7, 9} → False := by
  intro a150 n60 n109
  have hc := h.complementary {0, 2, 3, 5} {1, 6, 8} a150 (by decide) (by decide)
  have he : ( {0, 2, 3, 5} : Finset Labels)ᶜ \ {1, 6, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n60 (hc.mpr n109)

theorem c5873 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 6, 8} → T {4, 7, 9} → False := by
  intro a150 a60 a109
  have hc := h.complementary {0, 2, 3, 5} {1, 6, 8} a150 (by decide) (by decide)
  have he : ( {0, 2, 3, 5} : Finset Labels)ᶜ \ {1, 6, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a60 a109

theorem c5878 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → ¬ T {1, 7, 9} → ¬ T {4, 6, 8} → False := by
  intro a150 n63 n106
  have hc := h.complementary {0, 2, 3, 5} {1, 7, 9} a150 (by decide) (by decide)
  have he : ( {0, 2, 3, 5} : Finset Labels)ᶜ \ {1, 7, 9} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n63 (hc.mpr n106)

theorem c5881 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 8, 9} → T {4, 6, 7} → False := by
  intro a150 a64 a105
  have hc := h.complementary {0, 2, 3, 5} {1, 8, 9} a150 (by decide) (by decide)
  have he : ( {0, 2, 3, 5} : Finset Labels)ᶜ \ {1, 8, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a64 a105

theorem c5924 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → ¬ T {1, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a150 n51 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 5} {4, 6} {1, 7, 9} a150 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c5925 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a150 a51 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 5} {4, 6} {1, 7, 9} a150 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c5932 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → ¬ T {1, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a150 n52 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 5} {4, 7} {1, 6, 9} a150 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c5933 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a150 a52 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 5} {4, 7} {1, 6, 9} a150 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c5987 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a150 a63 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 5} {7, 9} {1, 4, 6} a150 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c5995 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → T {1, 8, 9} → T {4, 8, 9} → T {6, 8, 9} → False := by
  intro a150 a64 a110 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 5} {8, 9} {1, 4, 6} a150 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c6002 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ T {1, 4, 5} → ¬ T {7, 8, 9} → False := by
  intro a151 n50 n120
  have hc := h.complementary {0, 2, 3, 6} {1, 4, 5} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 4, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n50 (hc.mpr n120)

theorem c6003 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 4, 5} → T {7, 8, 9} → False := by
  intro a151 a50 a120
  have hc := h.complementary {0, 2, 3, 6} {1, 4, 5} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 4, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a50 a120

theorem c6004 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ T {1, 4, 7} → ¬ T {5, 8, 9} → False := by
  intro a151 n52 n116
  have hc := h.complementary {0, 2, 3, 6} {1, 4, 7} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 4, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n52 (hc.mpr n116)

theorem c6005 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 4, 7} → T {5, 8, 9} → False := by
  intro a151 a52 a116
  have hc := h.complementary {0, 2, 3, 6} {1, 4, 7} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 4, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a52 a116

theorem c6009 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 4, 9} → T {5, 7, 8} → False := by
  intro a151 a54 a114
  have hc := h.complementary {0, 2, 3, 6} {1, 4, 9} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 4, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a54 a114

theorem c6012 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ T {1, 5, 8} → ¬ T {4, 7, 9} → False := by
  intro a151 n57 n109
  have hc := h.complementary {0, 2, 3, 6} {1, 5, 8} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n109)

theorem c6015 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 5, 9} → T {4, 7, 8} → False := by
  intro a151 a58 a108
  have hc := h.complementary {0, 2, 3, 6} {1, 5, 9} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 5, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a58 a108

theorem c6019 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 7, 9} → T {4, 5, 8} → False := by
  intro a151 a63 a103
  have hc := h.complementary {0, 2, 3, 6} {1, 7, 9} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 7, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a63 a103

theorem c6021 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 8, 9} → T {4, 5, 7} → False := by
  intro a151 a64 a102
  have hc := h.complementary {0, 2, 3, 6} {1, 8, 9} a151 (by decide) (by decide)
  have he : ( {0, 2, 3, 6} : Finset Labels)ᶜ \ {1, 8, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a64 a102

theorem c6041 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → T {1, 4, 7} → T {1, 5, 7} → T {1, 7, 9} → False := by
  intro a151 a52 a56 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 6} {1, 7} {4, 5, 9} a151 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 7} = {1, 7, 9} by decide)) a63)

theorem c6130 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ T {1, 7, 9} → ¬ T {5, 7, 9} → ¬ T {7, 8, 9} → False := by
  intro a151 n63 n115 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 6} {7, 9} {1, 5, 8} a151 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n63 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) ht)

theorem c6143 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 4, 5} → T {6, 8, 9} → False := by
  intro a152 a50 a119
  have hc := h.complementary {0, 2, 3, 7} {1, 4, 5} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 4, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a50 a119

theorem c6144 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ T {1, 4, 6} → ¬ T {5, 8, 9} → False := by
  intro a152 n51 n116
  have hc := h.complementary {0, 2, 3, 7} {1, 4, 6} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 4, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n51 (hc.mpr n116)

theorem c6145 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 4, 6} → T {5, 8, 9} → False := by
  intro a152 a51 a116
  have hc := h.complementary {0, 2, 3, 7} {1, 4, 6} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 4, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a51 a116

theorem c6149 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 4, 9} → T {5, 6, 8} → False := by
  intro a152 a54 a112
  have hc := h.complementary {0, 2, 3, 7} {1, 4, 9} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 4, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a54 a112

theorem c6151 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 5, 6} → T {4, 8, 9} → False := by
  intro a152 a55 a110
  have hc := h.complementary {0, 2, 3, 7} {1, 5, 6} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 5, 6} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a55 a110

theorem c6152 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ T {1, 5, 8} → ¬ T {4, 6, 9} → False := by
  intro a152 n57 n107
  have hc := h.complementary {0, 2, 3, 7} {1, 5, 8} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n107)

theorem c6157 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 6, 8} → T {4, 5, 9} → False := by
  intro a152 a60 a104
  have hc := h.complementary {0, 2, 3, 7} {1, 6, 8} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 6, 8} = {4, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a60 a104

theorem c6158 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ T {1, 6, 9} → ¬ T {4, 5, 8} → False := by
  intro a152 n61 n103
  have hc := h.complementary {0, 2, 3, 7} {1, 6, 9} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 6, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n61 (hc.mpr n103)

theorem c6159 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 6, 9} → T {4, 5, 8} → False := by
  intro a152 a61 a103
  have hc := h.complementary {0, 2, 3, 7} {1, 6, 9} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 6, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a61 a103

theorem c6161 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 8, 9} → T {4, 5, 6} → False := by
  intro a152 a64 a101
  have hc := h.complementary {0, 2, 3, 7} {1, 8, 9} a152 (by decide) (by decide)
  have he : ( {0, 2, 3, 7} : Finset Labels)ᶜ \ {1, 8, 9} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a64 a101

theorem c6187 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 4, 8} → T {1, 5, 8} → T {1, 6, 8} → False := by
  intro a152 a53 a57 a60
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 7} {1, 8} {4, 5, 6} a152 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 8} = {1, 4, 8} by decide)) a53)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 8} = {1, 6, 8} by decide)) a60)

theorem c6201 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 5, 9} → T {1, 6, 9} → T {1, 8, 9} → False := by
  intro a152 a58 a61 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 7} {1, 9} {5, 6, 8} a152 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c6229 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 4, 9} → T {4, 5, 9} → T {4, 8, 9} → False := by
  intro a152 a54 a104 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 7} {4, 9} {1, 5, 8} a152 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c6247 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → T {1, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a152 a57 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 7} {5, 8} {1, 6, 9} a152 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c6260 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ T {1, 6, 8} → ¬ T {4, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a152 n60 n106 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 7} {6, 8} {1, 4, 9} a152 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n60 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 8} = {1, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c6283 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 4, 5} → T {6, 7, 9} → False := by
  intro a153 a50 a118
  have hc := h.complementary {0, 2, 3, 8} {1, 4, 5} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 4, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a50 a118

theorem c6284 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {1, 4, 6} → ¬ T {5, 7, 9} → False := by
  intro a153 n51 n115
  have hc := h.complementary {0, 2, 3, 8} {1, 4, 6} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 4, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n51 (hc.mpr n115)

theorem c6285 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 4, 6} → T {5, 7, 9} → False := by
  intro a153 a51 a115
  have hc := h.complementary {0, 2, 3, 8} {1, 4, 6} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 4, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a51 a115

theorem c6288 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {1, 4, 9} → ¬ T {5, 6, 7} → False := by
  intro a153 n54 n111
  have hc := h.complementary {0, 2, 3, 8} {1, 4, 9} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 4, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n54 (hc.mpr n111)

theorem c6292 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {1, 5, 7} → ¬ T {4, 6, 9} → False := by
  intro a153 n56 n107
  have hc := h.complementary {0, 2, 3, 8} {1, 5, 7} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 5, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n56 (hc.mpr n107)

theorem c6293 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 5, 7} → T {4, 6, 9} → False := by
  intro a153 a56 a107
  have hc := h.complementary {0, 2, 3, 8} {1, 5, 7} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 5, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a56 a107

theorem c6294 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {1, 5, 9} → ¬ T {4, 6, 7} → False := by
  intro a153 n58 n105
  have hc := h.complementary {0, 2, 3, 8} {1, 5, 9} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 5, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n58 (hc.mpr n105)

theorem c6295 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 5, 9} → T {4, 6, 7} → False := by
  intro a153 a58 a105
  have hc := h.complementary {0, 2, 3, 8} {1, 5, 9} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 5, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a58 a105

theorem c6297 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 6, 7} → T {4, 5, 9} → False := by
  intro a153 a59 a104
  have hc := h.complementary {0, 2, 3, 8} {1, 6, 7} a153 (by decide) (by decide)
  have he : ( {0, 2, 3, 8} : Finset Labels)ᶜ \ {1, 6, 7} = {4, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a59 a104

theorem c6303 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 4, 5} → T {1, 4, 6} → T {1, 4, 7} → False := by
  intro a153 a50 a51 a52
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 8} {1, 4} {5, 6, 7} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 4} = {1, 4, 7} by decide)) a52)

theorem c6329 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 4, 7} → T {1, 5, 7} → T {1, 7, 9} → False := by
  intro a153 a52 a56 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 8} {1, 7} {4, 5, 9} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 7} = {1, 7, 9} by decide)) a63)

theorem c6350 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {1, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → False := by
  intro a153 n51 n101 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 8} {4, 6} {1, 5, 7} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases032
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases032.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c7251 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 6, 8} → T {5, 6, 8} → T {6, 7, 8} → False := by
  intro a159 a60 a112 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {6, 8} {1, 5, 7} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 8} = {1, 6, 8} by decide)) a60)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)

theorem c7266 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → ¬ T {1, 3, 8} → ¬ T {4, 7, 9} → False := by
  intro a160 n48 n109
  have hc := h.complementary {0, 2, 5, 6} {1, 3, 8} a160 (by decide) (by decide)
  have he : ( {0, 2, 5, 6} : Finset Labels)ᶜ \ {1, 3, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n48 (hc.mpr n109)

theorem c7268 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → ¬ T {1, 3, 9} → ¬ T {4, 7, 8} → False := by
  intro a160 n49 n108
  have hc := h.complementary {0, 2, 5, 6} {1, 3, 9} a160 (by decide) (by decide)
  have he : ( {0, 2, 5, 6} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n108)

theorem c7269 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → T {1, 3, 9} → T {4, 7, 8} → False := by
  intro a160 a49 a108
  have hc := h.complementary {0, 2, 5, 6} {1, 3, 9} a160 (by decide) (by decide)
  have he : ( {0, 2, 5, 6} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a49 a108

theorem c7371 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → T {1, 4, 9} → T {3, 4, 9} → T {4, 7, 9} → False := by
  intro a160 a54 a90 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 6} {4, 9} {1, 3, 7} a160 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c7395 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → T {1, 8, 9} → T {3, 8, 9} → T {4, 8, 9} → False := by
  intro a160 a64 a100 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 6} {8, 9} {1, 3, 4} a160 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)

theorem c7411 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → T {1, 4, 6} → T {3, 8, 9} → False := by
  intro a161 a51 a100
  have hc := h.complementary {0, 2, 5, 7} {1, 4, 6} a161 (by decide) (by decide)
  have he : ( {0, 2, 5, 7} : Finset Labels)ᶜ \ {1, 4, 6} = {3, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a51 a100

theorem c7425 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → T {1, 3, 4} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a161 a44 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 7} {1, 3} {4, 6, 9} a161 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c7441 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → T {1, 3, 6} → T {1, 4, 6} → T {1, 6, 9} → False := by
  intro a161 a46 a51 a61
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 7} {1, 6} {3, 4, 9} a161 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 6} = {1, 6, 9} by decide)) a61)

theorem c7469 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → T {3, 4, 6} → T {3, 4, 8} → T {3, 4, 9} → False := by
  intro a161 a87 a89 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 7} {3, 4} {6, 8, 9} a161 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c7513 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → T {1, 4, 9} → T {3, 4, 9} → T {4, 8, 9} → False := by
  intro a161 a54 a90 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 7} {4, 9} {1, 3, 8} a161 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c7534 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → ¬ T {1, 8, 9} → ¬ T {3, 8, 9} → ¬ T {4, 8, 9} → False := by
  intro a161 n64 n100 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 7} {8, 9} {1, 3, 4} a161 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) ht)

theorem c7536 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → ¬ T {1, 8, 9} → ¬ T {3, 8, 9} → ¬ T {6, 8, 9} → False := by
  intro a161 n64 n100 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 7} {8, 9} {1, 3, 6} a161 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)

theorem c7548 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {1, 3, 9} → ¬ T {4, 6, 7} → False := by
  intro a162 n49 n105
  have hc := h.complementary {0, 2, 5, 8} {1, 3, 9} a162 (by decide) (by decide)
  have he : ( {0, 2, 5, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n105)

theorem c7549 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 3, 9} → T {4, 6, 7} → False := by
  intro a162 a49 a105
  have hc := h.complementary {0, 2, 5, 8} {1, 3, 9} a162 (by decide) (by decide)
  have he : ( {0, 2, 5, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a49 a105

theorem c7555 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 4, 9} → T {3, 6, 7} → False := by
  intro a162 a54 a95
  have hc := h.complementary {0, 2, 5, 8} {1, 4, 9} a162 (by decide) (by decide)
  have he : ( {0, 2, 5, 8} : Finset Labels)ᶜ \ {1, 4, 9} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a54 a95

theorem c7557 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 6, 7} → T {3, 4, 9} → False := by
  intro a162 a59 a90
  have hc := h.complementary {0, 2, 5, 8} {1, 6, 7} a162 (by decide) (by decide)
  have he : ( {0, 2, 5, 8} : Finset Labels)ᶜ \ {1, 6, 7} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a59 a90

theorem c7565 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 3, 4} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a162 a44 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {1, 3} {4, 6, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c7573 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 3, 4} → T {1, 4, 6} → T {1, 4, 9} → False := by
  intro a162 a44 a51 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {1, 4} {3, 6, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) a54)

theorem c7578 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {1, 3, 6} → ¬ T {1, 4, 6} → ¬ T {1, 6, 7} → False := by
  intro a162 n46 n51 n59
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 8} {1, 6} {3, 4, 7} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) ht)
  · exact n51 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) ht)

theorem c7592 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {1, 4, 7} → ¬ T {1, 6, 7} → ¬ T {1, 7, 9} → False := by
  intro a162 n52 n59 n63
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 8} {1, 7} {4, 6, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 7} = {1, 4, 7} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 7} = {1, 6, 7} by decide)) ht)
  · exact n63 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 7} = {1, 7, 9} by decide)) ht)

theorem c7597 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 3, 9} → T {1, 4, 9} → T {1, 7, 9} → False := by
  intro a162 a49 a54 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {1, 9} {3, 4, 7} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)

theorem c7615 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 3, 6} → T {3, 6, 7} → T {3, 6, 9} → False := by
  intro a162 a46 a95 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {3, 6} {1, 7, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 6} = {3, 6, 9} by decide)) a97)

theorem c7621 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 3, 7} → T {3, 4, 7} → T {3, 7, 9} → False := by
  intro a162 a47 a88 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {3, 7} {1, 4, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) a99)

theorem c7625 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {3, 4, 7} → T {3, 6, 7} → T {3, 7, 9} → False := by
  intro a162 a88 a95 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {3, 7} {4, 6, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) a99)

theorem c7634 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {1, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a162 n51 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 8} {4, 6} {1, 3, 7} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c7635 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 4, 6} → T {3, 4, 6} → T {4, 6, 7} → False := by
  intro a162 a51 a87 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {4, 6} {1, 3, 7} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c7639 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a162 a51 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {4, 6} {1, 7, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c7640 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a162 n87 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 8} {4, 6} {3, 7, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c7647 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {1, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a162 a52 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {4, 7} {1, 6, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c7649 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → T {3, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a162 a88 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 8} {4, 7} {3, 6, 9} a162 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c7683 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {1, 3, 4} → T {6, 7, 8} → False := by
  intro a163 a44 a117
  have hc := h.complementary {0, 2, 5, 9} {1, 3, 4} a163 (by decide) (by decide)
  have he : ( {0, 2, 5, 9} : Finset Labels)ᶜ \ {1, 3, 4} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a44 a117

theorem c7685 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {1, 3, 6} → T {4, 7, 8} → False := by
  intro a163 a46 a108
  have hc := h.complementary {0, 2, 5, 9} {1, 3, 6} a163 (by decide) (by decide)
  have he : ( {0, 2, 5, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a46 a108

theorem c7688 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → ¬ T {1, 3, 8} → ¬ T {4, 6, 7} → False := by
  intro a163 n48 n105
  have hc := h.complementary {0, 2, 5, 9} {1, 3, 8} a163 (by decide) (by decide)
  have he : ( {0, 2, 5, 9} : Finset Labels)ᶜ \ {1, 3, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n48 (hc.mpr n105)

theorem c7689 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {1, 3, 8} → T {4, 6, 7} → False := by
  intro a163 a48 a105
  have hc := h.complementary {0, 2, 5, 9} {1, 3, 8} a163 (by decide) (by decide)
  have he : ( {0, 2, 5, 9} : Finset Labels)ᶜ \ {1, 3, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a48 a105

theorem c7695 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {1, 4, 8} → T {3, 6, 7} → False := by
  intro a163 a53 a95
  have hc := h.complementary {0, 2, 5, 9} {1, 4, 8} a163 (by decide) (by decide)
  have he : ( {0, 2, 5, 9} : Finset Labels)ᶜ \ {1, 4, 8} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a53 a95

theorem c7718 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → ¬ T {1, 3, 6} → ¬ T {1, 4, 6} → ¬ T {1, 6, 7} → False := by
  intro a163 n46 n51 n59
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 9} {1, 6} {3, 4, 7} a163 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) ht)
  · exact n51 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) ht)

theorem c7774 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → ¬ T {1, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a163 n51 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 5, 9} {4, 6} {1, 3, 7} a163 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c7775 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {1, 4, 6} → T {3, 4, 6} → T {4, 6, 7} → False := by
  intro a163 a51 a87 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 9} {4, 6} {1, 3, 7} a163 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c7783 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {1, 4, 7} → T {3, 4, 7} → T {4, 6, 7} → False := by
  intro a163 a52 a88 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 9} {4, 7} {1, 3, 6} a163 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c7805 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → T {3, 6, 7} → T {4, 6, 7} → T {6, 7, 8} → False := by
  intro a163 a95 a105 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 5, 9} {6, 7} {3, 4, 8} a163 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)

theorem c7823 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 3, 4} → T {5, 8, 9} → False := by
  intro a164 a44 a116
  have hc := h.complementary {0, 2, 6, 7} {1, 3, 4} a164 (by decide) (by decide)
  have he : ( {0, 2, 6, 7} : Finset Labels)ᶜ \ {1, 3, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a44 a116

theorem c7828 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ T {1, 3, 9} → ¬ T {4, 5, 8} → False := by
  intro a164 n49 n103
  have hc := h.complementary {0, 2, 6, 7} {1, 3, 9} a164 (by decide) (by decide)
  have he : ( {0, 2, 6, 7} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n103)

theorem c7829 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 3, 9} → T {4, 5, 8} → False := by
  intro a164 a49 a103
  have hc := h.complementary {0, 2, 6, 7} {1, 3, 9} a164 (by decide) (by decide)
  have he : ( {0, 2, 6, 7} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a49 a103

theorem c7837 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 5, 8} → T {3, 4, 9} → False := by
  intro a164 a57 a90
  have hc := h.complementary {0, 2, 6, 7} {1, 5, 8} a164 (by decide) (by decide)
  have he : ( {0, 2, 6, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a57 a90

theorem c7841 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 8, 9} → T {3, 4, 5} → False := by
  intro a164 a64 a86
  have hc := h.complementary {0, 2, 6, 7} {1, 8, 9} a164 (by decide) (by decide)
  have he : ( {0, 2, 6, 7} : Finset Labels)ᶜ \ {1, 8, 9} = {3, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a64 a86

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases034
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases034.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c8513 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {3, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a168 a93 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 9} {5, 8} {3, 4, 6} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c8520 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → ¬ T {3, 6, 8} → ¬ T {4, 6, 8} → ¬ T {5, 6, 8} → False := by
  intro a168 n96 n106 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 7, 9} {6, 8} {3, 4, 5} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)

theorem c8527 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → T {1, 3, 6} → T {4, 5, 7} → False := by
  intro a169 a46 a102
  have hc := h.complementary {0, 2, 8, 9} {1, 3, 6} a169 (by decide) (by decide)
  have he : ( {0, 2, 8, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a46 a102

theorem c8528 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ T {1, 3, 7} → ¬ T {4, 5, 6} → False := by
  intro a169 n47 n101
  have hc := h.complementary {0, 2, 8, 9} {1, 3, 7} a169 (by decide) (by decide)
  have he : ( {0, 2, 8, 9} : Finset Labels)ᶜ \ {1, 3, 7} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n47 (hc.mpr n101)

theorem c8531 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → T {1, 4, 5} → T {3, 6, 7} → False := by
  intro a169 a50 a95
  have hc := h.complementary {0, 2, 8, 9} {1, 4, 5} a169 (by decide) (by decide)
  have he : ( {0, 2, 8, 9} : Finset Labels)ᶜ \ {1, 4, 5} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a50 a95

theorem c8568 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ T {1, 3, 6} → ¬ T {1, 4, 6} → ¬ T {1, 6, 7} → False := by
  intro a169 n46 n51 n59
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 8, 9} {1, 6} {3, 4, 7} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) ht)
  · exact n51 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) ht)
  · exact n59 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 6} = {1, 6, 7} by decide)) ht)

theorem c8615 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → T {1, 4, 5} → T {3, 4, 5} → T {4, 5, 6} → False := by
  intro a169 a50 a86 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 8, 9} {4, 5} {1, 3, 6} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c8625 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → T {1, 4, 6} → T {3, 4, 6} → T {4, 6, 7} → False := by
  intro a169 a51 a87 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 8, 9} {4, 6} {1, 3, 7} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c8626 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ T {1, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → False := by
  intro a169 n51 n101 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 8, 9} {4, 6} {1, 5, 7} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c8627 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → T {1, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a169 a51 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 8, 9} {4, 6} {1, 5, 7} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c8633 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → T {1, 4, 7} → T {3, 4, 7} → T {4, 6, 7} → False := by
  intro a169 a52 a88 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 8, 9} {4, 7} {1, 3, 6} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c8648 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ T {1, 5, 7} → ¬ T {3, 5, 7} → ¬ T {5, 6, 7} → False := by
  intro a169 n56 n92 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 8, 9} {5, 7} {1, 3, 6} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n56 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) ht)
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) ht)

theorem c8652 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ T {3, 5, 7} → ¬ T {4, 5, 7} → ¬ T {5, 6, 7} → False := by
  intro a169 n92 n102 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 8, 9} {5, 7} {3, 4, 6} a169 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) ht)

theorem c8662 (h : TenSystem T Q) :
    Q {0, 3, 4, 5} → ¬ T {1, 2, 6} → ¬ T {7, 8, 9} → False := by
  intro a170 n40 n120
  have hc := h.complementary {0, 3, 4, 5} {1, 2, 6} a170 (by decide) (by decide)
  have he : ( {0, 3, 4, 5} : Finset Labels)ᶜ \ {1, 2, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n120)

theorem c8664 (h : TenSystem T Q) :
    Q {0, 3, 4, 5} → ¬ T {1, 2, 7} → ¬ T {6, 8, 9} → False := by
  intro a170 n41 n119
  have hc := h.complementary {0, 3, 4, 5} {1, 2, 7} a170 (by decide) (by decide)
  have he : ( {0, 3, 4, 5} : Finset Labels)ᶜ \ {1, 2, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n119)

theorem c8666 (h : TenSystem T Q) :
    Q {0, 3, 4, 5} → ¬ T {1, 2, 8} → ¬ T {6, 7, 9} → False := by
  intro a170 n42 n118
  have hc := h.complementary {0, 3, 4, 5} {1, 2, 8} a170 (by decide) (by decide)
  have he : ( {0, 3, 4, 5} : Finset Labels)ᶜ \ {1, 2, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n118)

theorem c8789 (h : TenSystem T Q) :
    Q {0, 3, 4, 5} → T {1, 7, 9} → T {2, 7, 9} → T {7, 8, 9} → False := by
  intro a170 a63 a84 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 5} {7, 9} {1, 2, 8} a170 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) a120)

theorem c8799 (h : TenSystem T Q) :
    Q {0, 3, 4, 5} → T {1, 8, 9} → T {6, 8, 9} → T {7, 8, 9} → False := by
  intro a170 a64 a119 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 5} {8, 9} {1, 6, 7} a170 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c8804 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → ¬ T {1, 2, 7} → ¬ T {5, 8, 9} → False := by
  intro a171 n41 n116
  have hc := h.complementary {0, 3, 4, 6} {1, 2, 7} a171 (by decide) (by decide)
  have he : ( {0, 3, 4, 6} : Finset Labels)ᶜ \ {1, 2, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n116)

theorem c8805 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 2, 7} → T {5, 8, 9} → False := by
  intro a171 a41 a116
  have hc := h.complementary {0, 3, 4, 6} {1, 2, 7} a171 (by decide) (by decide)
  have he : ( {0, 3, 4, 6} : Finset Labels)ᶜ \ {1, 2, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a41 a116

theorem c8813 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 5, 8} → T {2, 7, 9} → False := by
  intro a171 a57 a84
  have hc := h.complementary {0, 3, 4, 6} {1, 5, 8} a171 (by decide) (by decide)
  have he : ( {0, 3, 4, 6} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a57 a84

theorem c8857 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 2, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a171 a43 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 6} {1, 9} {2, 5, 8} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c8889 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 2, 9} → T {2, 5, 9} → T {2, 8, 9} → False := by
  intro a171 a43 a79 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 6} {2, 9} {1, 5, 8} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c8903 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 5, 8} → T {2, 5, 8} → T {5, 7, 8} → False := by
  intro a171 a57 a78 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 6} {5, 8} {1, 2, 7} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c8905 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 5, 8} → T {2, 5, 8} → T {5, 8, 9} → False := by
  intro a171 a57 a78 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 6} {5, 8} {1, 2, 9} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c8915 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 5, 9} → T {5, 7, 9} → T {5, 8, 9} → False := by
  intro a171 a58 a115 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 6} {5, 9} {1, 7, 8} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c8939 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → T {1, 8, 9} → T {5, 8, 9} → T {7, 8, 9} → False := by
  intro a171 a64 a116 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 6} {8, 9} {1, 5, 7} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c8940 (h : TenSystem T Q) :
    Q {0, 3, 4, 6} → ¬ T {2, 8, 9} → ¬ T {5, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a171 n85 n116 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 4, 6} {8, 9} {2, 5, 7} a171 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n85 (Eq.mp (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) ht)

theorem c8942 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ T {1, 2, 5} → ¬ T {6, 8, 9} → False := by
  intro a172 n39 n119
  have hc := h.complementary {0, 3, 4, 7} {1, 2, 5} a172 (by decide) (by decide)
  have he : ( {0, 3, 4, 7} : Finset Labels)ᶜ \ {1, 2, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n119)

theorem c8944 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ T {1, 2, 6} → ¬ T {5, 8, 9} → False := by
  intro a172 n40 n116
  have hc := h.complementary {0, 3, 4, 7} {1, 2, 6} a172 (by decide) (by decide)
  have he : ( {0, 3, 4, 7} : Finset Labels)ᶜ \ {1, 2, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n116)

theorem c8945 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 2, 6} → T {5, 8, 9} → False := by
  intro a172 a40 a116
  have hc := h.complementary {0, 3, 4, 7} {1, 2, 6} a172 (by decide) (by decide)
  have he : ( {0, 3, 4, 7} : Finset Labels)ᶜ \ {1, 2, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a40 a116

theorem c8948 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ T {1, 2, 9} → ¬ T {5, 6, 8} → False := by
  intro a172 n43 n112
  have hc := h.complementary {0, 3, 4, 7} {1, 2, 9} a172 (by decide) (by decide)
  have he : ( {0, 3, 4, 7} : Finset Labels)ᶜ \ {1, 2, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n43 (hc.mpr n112)

theorem c8952 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ T {1, 5, 8} → ¬ T {2, 6, 9} → False := by
  intro a172 n57 n82
  have hc := h.complementary {0, 3, 4, 7} {1, 5, 8} a172 (by decide) (by decide)
  have he : ( {0, 3, 4, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 6, 9} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n82)

theorem c8953 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 5, 8} → T {2, 6, 9} → False := by
  intro a172 a57 a82
  have hc := h.complementary {0, 3, 4, 7} {1, 5, 8} a172 (by decide) (by decide)
  have he : ( {0, 3, 4, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a57 a82

theorem c9037 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 5, 6} → T {2, 5, 6} → T {5, 6, 9} → False := by
  intro a172 a55 a76 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 7} {5, 6} {1, 2, 9} a172 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c9045 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 5, 8} → T {2, 5, 8} → T {5, 8, 9} → False := by
  intro a172 a57 a78 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 7} {5, 8} {1, 2, 9} a172 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c9047 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a172 a57 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 7} {5, 8} {1, 6, 9} a172 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c9071 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 6, 9} → T {5, 6, 9} → T {6, 8, 9} → False := by
  intro a172 a61 a113 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 7} {6, 9} {1, 5, 8} a172 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c9073 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {2, 6, 9} → T {5, 6, 9} → T {6, 8, 9} → False := by
  intro a172 a82 a113 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 7} {6, 9} {2, 5, 8} a172 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c9079 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → T {1, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a172 a64 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 7} {8, 9} {1, 5, 6} a172 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c9082 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → ¬ T {1, 2, 5} → ¬ T {6, 7, 9} → False := by
  intro a173 n39 n118
  have hc := h.complementary {0, 3, 4, 8} {1, 2, 5} a173 (by decide) (by decide)
  have he : ( {0, 3, 4, 8} : Finset Labels)ᶜ \ {1, 2, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n118)

theorem c9084 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → ¬ T {1, 2, 6} → ¬ T {5, 7, 9} → False := by
  intro a173 n40 n115
  have hc := h.complementary {0, 3, 4, 8} {1, 2, 6} a173 (by decide) (by decide)
  have he : ( {0, 3, 4, 8} : Finset Labels)ᶜ \ {1, 2, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n115)

theorem c9086 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → ¬ T {1, 2, 7} → ¬ T {5, 6, 9} → False := by
  intro a173 n41 n113
  have hc := h.complementary {0, 3, 4, 8} {1, 2, 7} a173 (by decide) (by decide)
  have he : ( {0, 3, 4, 8} : Finset Labels)ᶜ \ {1, 2, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n113)

theorem c9087 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {1, 2, 7} → T {5, 6, 9} → False := by
  intro a173 a41 a113
  have hc := h.complementary {0, 3, 4, 8} {1, 2, 7} a173 (by decide) (by decide)
  have he : ( {0, 3, 4, 8} : Finset Labels)ᶜ \ {1, 2, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a41 a113

theorem c9115 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {1, 2, 5} → T {1, 5, 7} → T {1, 5, 9} → False := by
  intro a173 a39 a56 a58
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {1, 5} {2, 7, 9} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 5} = {1, 5, 9} by decide)) a58)

theorem c9151 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {1, 2, 6} → T {2, 5, 6} → T {2, 6, 7} → False := by
  intro a173 a40 a76 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {2, 6} {1, 5, 7} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases036
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases036.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c9739 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a177 a51 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {4, 6} {1, 7, 9} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c9741 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {2, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a177 a72 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {4, 6} {2, 7, 9} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c9742 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 4, 7} → ¬ T {2, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a177 n52 n73 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 5, 8} {4, 7} {1, 2, 6} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c9745 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 4, 7} → T {2, 4, 7} → T {4, 7, 9} → False := by
  intro a177 a52 a73 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {4, 7} {1, 2, 9} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c9746 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a177 n52 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 5, 8} {4, 7} {1, 6, 9} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c9755 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 4, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a177 a54 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {4, 9} {1, 6, 7} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c9763 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  intro a177 a59 a105 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {6, 7} {1, 4, 9} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c9773 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {2, 6, 9} → T {4, 6, 9} → T {6, 7, 9} → False := by
  intro a177 a82 a107 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {6, 9} {2, 4, 7} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c9779 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a177 a63 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {7, 9} {1, 4, 6} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c9782 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → ¬ T {1, 2, 4} → ¬ T {6, 7, 8} → False := by
  intro a178 n38 n117
  have hc := h.complementary {0, 3, 5, 9} {1, 2, 4} a178 (by decide) (by decide)
  have he : ( {0, 3, 5, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n117)

theorem c9784 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → ¬ T {1, 2, 6} → ¬ T {4, 7, 8} → False := by
  intro a178 n40 n108
  have hc := h.complementary {0, 3, 5, 9} {1, 2, 6} a178 (by decide) (by decide)
  have he : ( {0, 3, 5, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n108)

theorem c9788 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → ¬ T {1, 2, 8} → ¬ T {4, 6, 7} → False := by
  intro a178 n42 n105
  have hc := h.complementary {0, 3, 5, 9} {1, 2, 8} a178 (by decide) (by decide)
  have he : ( {0, 3, 5, 9} : Finset Labels)ᶜ \ {1, 2, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n105)

theorem c9793 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → T {1, 4, 7} → T {2, 6, 8} → False := by
  intro a178 a52 a81
  have hc := h.complementary {0, 3, 5, 9} {1, 4, 7} a178 (by decide) (by decide)
  have he : ( {0, 3, 5, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a52 a81

theorem c9801 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → T {1, 7, 8} → T {2, 4, 6} → False := by
  intro a178 a62 a72
  have hc := h.complementary {0, 3, 5, 9} {1, 7, 8} a178 (by decide) (by decide)
  have he : ( {0, 3, 5, 9} : Finset Labels)ᶜ \ {1, 7, 8} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a62 a72

theorem c9875 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → T {1, 4, 6} → T {2, 4, 6} → T {4, 6, 7} → False := by
  intro a178 a51 a72 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 9} {4, 6} {1, 2, 7} a178 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c9922 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {1, 2, 4} → ¬ T {5, 8, 9} → False := by
  intro a179 n38 n116
  have hc := h.complementary {0, 3, 6, 7} {1, 2, 4} a179 (by decide) (by decide)
  have he : ( {0, 3, 6, 7} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n116)

theorem c9923 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 2, 4} → T {5, 8, 9} → False := by
  intro a179 a38 a116
  have hc := h.complementary {0, 3, 6, 7} {1, 2, 4} a179 (by decide) (by decide)
  have he : ( {0, 3, 6, 7} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a38 a116

theorem c9924 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {1, 2, 5} → ¬ T {4, 8, 9} → False := by
  intro a179 n39 n110
  have hc := h.complementary {0, 3, 6, 7} {1, 2, 5} a179 (by decide) (by decide)
  have he : ( {0, 3, 6, 7} : Finset Labels)ᶜ \ {1, 2, 5} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n110)

theorem c9928 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {1, 2, 9} → ¬ T {4, 5, 8} → False := by
  intro a179 n43 n103
  have hc := h.complementary {0, 3, 6, 7} {1, 2, 9} a179 (by decide) (by decide)
  have he : ( {0, 3, 6, 7} : Finset Labels)ᶜ \ {1, 2, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n43 (hc.mpr n103)

theorem c9929 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 2, 9} → T {4, 5, 8} → False := by
  intro a179 a43 a103
  have hc := h.complementary {0, 3, 6, 7} {1, 2, 9} a179 (by decide) (by decide)
  have he : ( {0, 3, 6, 7} : Finset Labels)ᶜ \ {1, 2, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a43 a103

theorem c9937 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 5, 8} → T {2, 4, 9} → False := by
  intro a179 a57 a75
  have hc := h.complementary {0, 3, 6, 7} {1, 5, 8} a179 (by decide) (by decide)
  have he : ( {0, 3, 6, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a57 a75

theorem c9979 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 2, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a179 a43 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 7} {1, 9} {2, 5, 8} a179 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c10011 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 2, 9} → T {2, 5, 9} → T {2, 8, 9} → False := by
  intro a179 a43 a79 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 7} {2, 9} {1, 5, 8} a179 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c10020 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {2, 4, 5} → ¬ T {4, 5, 8} → ¬ T {4, 5, 9} → False := by
  intro a179 n71 n103 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 6, 7} {4, 5} {2, 8, 9} a179 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 5} = {4, 5, 8} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c10035 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 4, 9} → T {4, 5, 9} → T {4, 8, 9} → False := by
  intro a179 a54 a104 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 7} {4, 9} {1, 5, 8} a179 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c10039 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → T {1, 5, 8} → T {2, 5, 8} → T {4, 5, 8} → False := by
  intro a179 a57 a78 a103
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 7} {5, 8} {1, 2, 4} a179 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)

theorem c10042 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a179 n57 n103 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 6, 7} {5, 8} {1, 4, 9} a179 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c10062 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → ¬ T {1, 2, 4} → ¬ T {5, 7, 9} → False := by
  intro a180 n38 n115
  have hc := h.complementary {0, 3, 6, 8} {1, 2, 4} a180 (by decide) (by decide)
  have he : ( {0, 3, 6, 8} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n115)

theorem c10064 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → ¬ T {1, 2, 5} → ¬ T {4, 7, 9} → False := by
  intro a180 n39 n109
  have hc := h.complementary {0, 3, 6, 8} {1, 2, 5} a180 (by decide) (by decide)
  have he : ( {0, 3, 6, 8} : Finset Labels)ᶜ \ {1, 2, 5} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n109)

theorem c10067 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → T {1, 2, 7} → T {4, 5, 9} → False := by
  intro a180 a41 a104
  have hc := h.complementary {0, 3, 6, 8} {1, 2, 7} a180 (by decide) (by decide)
  have he : ( {0, 3, 6, 8} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a41 a104

theorem c10081 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → T {1, 7, 9} → T {2, 4, 5} → False := by
  intro a180 a63 a71
  have hc := h.complementary {0, 3, 6, 8} {1, 7, 9} a180 (by decide) (by decide)
  have he : ( {0, 3, 6, 8} : Finset Labels)ᶜ \ {1, 7, 9} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a63 a71

theorem c10155 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → T {1, 4, 5} → T {2, 4, 5} → T {4, 5, 7} → False := by
  intro a180 a50 a71 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 8} {4, 5} {1, 2, 7} a180 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c10165 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → T {1, 4, 7} → T {2, 4, 7} → T {4, 7, 9} → False := by
  intro a180 a52 a73 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 8} {4, 7} {1, 2, 9} a180 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c10184 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → ¬ T {2, 5, 7} → ¬ T {4, 5, 7} → ¬ T {5, 7, 9} → False := by
  intro a180 n77 n102 n115
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 6, 8} {5, 7} {2, 4, 9} a180 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n77 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 7} = {2, 5, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) ht)

theorem c10202 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ T {1, 2, 4} → ¬ T {5, 7, 8} → False := by
  intro a181 n38 n114
  have hc := h.complementary {0, 3, 6, 9} {1, 2, 4} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n114)

theorem c10203 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → T {1, 2, 4} → T {5, 7, 8} → False := by
  intro a181 a38 a114
  have hc := h.complementary {0, 3, 6, 9} {1, 2, 4} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a38 a114

theorem c10204 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ T {1, 2, 5} → ¬ T {4, 7, 8} → False := by
  intro a181 n39 n108
  have hc := h.complementary {0, 3, 6, 9} {1, 2, 5} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 2, 5} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n108)

theorem c10206 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ T {1, 2, 7} → ¬ T {4, 5, 8} → False := by
  intro a181 n41 n103
  have hc := h.complementary {0, 3, 6, 9} {1, 2, 7} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n103)

theorem c10207 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → T {1, 2, 7} → T {4, 5, 8} → False := by
  intro a181 a41 a103
  have hc := h.complementary {0, 3, 6, 9} {1, 2, 7} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a41 a103

theorem c10208 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ T {1, 2, 8} → ¬ T {4, 5, 7} → False := by
  intro a181 n42 n102
  have hc := h.complementary {0, 3, 6, 9} {1, 2, 8} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 2, 8} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n102)

theorem c10213 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → T {1, 4, 7} → T {2, 5, 8} → False := by
  intro a181 a52 a78
  have hc := h.complementary {0, 3, 6, 9} {1, 4, 7} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a52 a78

theorem c10219 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → T {1, 5, 8} → T {2, 4, 7} → False := by
  intro a181 a57 a73
  have hc := h.complementary {0, 3, 6, 9} {1, 5, 8} a181 (by decide) (by decide)
  have he : ( {0, 3, 6, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a57 a73

theorem c10295 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → T {1, 4, 5} → T {2, 4, 5} → T {4, 5, 7} → False := by
  intro a181 a50 a71 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 6, 9} {4, 5} {1, 2, 7} a181 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c10330 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a181 n57 n103 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 6, 9} {5, 8} {1, 4, 7} a181 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c10343 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 2, 4} → T {5, 6, 9} → False := by
  intro a182 a38 a113
  have hc := h.complementary {0, 3, 7, 8} {1, 2, 4} a182 (by decide) (by decide)
  have he : ( {0, 3, 7, 8} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a38 a113

theorem c10344 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → ¬ T {1, 2, 5} → ¬ T {4, 6, 9} → False := by
  intro a182 n39 n107
  have hc := h.complementary {0, 3, 7, 8} {1, 2, 5} a182 (by decide) (by decide)
  have he : ( {0, 3, 7, 8} : Finset Labels)ᶜ \ {1, 2, 5} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n107)

theorem c10347 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 2, 6} → T {4, 5, 9} → False := by
  intro a182 a40 a104
  have hc := h.complementary {0, 3, 7, 8} {1, 2, 6} a182 (by decide) (by decide)
  have he : ( {0, 3, 7, 8} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a40 a104

theorem c10359 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 5, 9} → T {2, 4, 6} → False := by
  intro a182 a58 a72
  have hc := h.complementary {0, 3, 7, 8} {1, 5, 9} a182 (by decide) (by decide)
  have he : ( {0, 3, 7, 8} : Finset Labels)ᶜ \ {1, 5, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a58 a72

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases037
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases037.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c10366 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → ¬ T {1, 2, 4} → ¬ T {1, 2, 6} → ¬ T {1, 2, 9} → False := by
  intro a182 n38 n40 n43
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 7, 8} {1, 2} {4, 6, 9} a182 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) ht)

theorem c10379 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 2, 5} → T {1, 4, 5} → T {1, 5, 6} → False := by
  intro a182 a39 a50 a55
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 8} {1, 5} {2, 4, 6} a182 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)

theorem c10411 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 2, 5} → T {2, 4, 5} → T {2, 5, 6} → False := by
  intro a182 a39 a71 a76
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 8} {2, 5} {1, 4, 6} a182 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)

theorem c10421 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 2, 6} → T {2, 4, 6} → T {2, 6, 9} → False := by
  intro a182 a40 a72 a82
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 8} {2, 6} {1, 4, 9} a182 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) a82)

theorem c10435 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 4, 5} → T {2, 4, 5} → T {4, 5, 6} → False := by
  intro a182 a50 a71 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 8} {4, 5} {1, 2, 6} a182 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c10455 (h : TenSystem T Q) :
    Q {0, 3, 7, 8} → T {1, 4, 9} → T {4, 5, 9} → T {4, 6, 9} → False := by
  intro a182 a54 a104 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 8} {4, 9} {1, 5, 6} a182 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)

theorem c10482 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {1, 2, 4} → ¬ T {5, 6, 8} → False := by
  intro a183 n38 n112
  have hc := h.complementary {0, 3, 7, 9} {1, 2, 4} a183 (by decide) (by decide)
  have he : ( {0, 3, 7, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n112)

theorem c10484 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {1, 2, 5} → ¬ T {4, 6, 8} → False := by
  intro a183 n39 n106
  have hc := h.complementary {0, 3, 7, 9} {1, 2, 5} a183 (by decide) (by decide)
  have he : ( {0, 3, 7, 9} : Finset Labels)ᶜ \ {1, 2, 5} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n106)

theorem c10485 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 2, 5} → T {4, 6, 8} → False := by
  intro a183 a39 a106
  have hc := h.complementary {0, 3, 7, 9} {1, 2, 5} a183 (by decide) (by decide)
  have he : ( {0, 3, 7, 9} : Finset Labels)ᶜ \ {1, 2, 5} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a39 a106

theorem c10486 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {1, 2, 6} → ¬ T {4, 5, 8} → False := by
  intro a183 n40 n103
  have hc := h.complementary {0, 3, 7, 9} {1, 2, 6} a183 (by decide) (by decide)
  have he : ( {0, 3, 7, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n103)

theorem c10493 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 4, 6} → T {2, 5, 8} → False := by
  intro a183 a51 a78
  have hc := h.complementary {0, 3, 7, 9} {1, 4, 6} a183 (by decide) (by decide)
  have he : ( {0, 3, 7, 9} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a51 a78

theorem c10499 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 5, 8} → T {2, 4, 6} → False := by
  intro a183 a57 a72
  have hc := h.complementary {0, 3, 7, 9} {1, 5, 8} a183 (by decide) (by decide)
  have he : ( {0, 3, 7, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a57 a72

theorem c10519 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 2, 5} → T {1, 4, 5} → T {1, 5, 6} → False := by
  intro a183 a39 a50 a55
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 9} {1, 5} {2, 4, 6} a183 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)

theorem c10583 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 4, 6} → T {2, 4, 6} → T {4, 5, 6} → False := by
  intro a183 a51 a72 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 9} {4, 6} {1, 2, 5} a183 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)

theorem c10585 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 4, 6} → T {2, 4, 6} → T {4, 6, 8} → False := by
  intro a183 a51 a72 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 9} {4, 6} {1, 2, 8} a183 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c10587 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → T {1, 4, 6} → T {4, 5, 6} → T {4, 6, 8} → False := by
  intro a183 a51 a101 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 7, 9} {4, 6} {1, 5, 8} a183 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c10608 (h : TenSystem T Q) :
    Q {0, 3, 7, 9} → ¬ T {1, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a183 n57 n78 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 7, 9} {5, 8} {1, 2, 6} a183 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c10623 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 2, 4} → T {5, 6, 7} → False := by
  intro a184 a38 a111
  have hc := h.complementary {0, 3, 8, 9} {1, 2, 4} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a38 a111

theorem c10626 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {1, 2, 6} → ¬ T {4, 5, 7} → False := by
  intro a184 n40 n102
  have hc := h.complementary {0, 3, 8, 9} {1, 2, 6} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n102)

theorem c10627 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 2, 6} → T {4, 5, 7} → False := by
  intro a184 a40 a102
  have hc := h.complementary {0, 3, 8, 9} {1, 2, 6} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a40 a102

theorem c10635 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 4, 7} → T {2, 5, 6} → False := by
  intro a184 a52 a76
  have hc := h.complementary {0, 3, 8, 9} {1, 4, 7} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a52 a76

theorem c10636 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {1, 5, 6} → ¬ T {2, 4, 7} → False := by
  intro a184 n55 n73
  have hc := h.complementary {0, 3, 8, 9} {1, 5, 6} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 5, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n55 (hc.mpr n73)

theorem c10637 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 5, 6} → T {2, 4, 7} → False := by
  intro a184 a55 a73
  have hc := h.complementary {0, 3, 8, 9} {1, 5, 6} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 5, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a55 a73

theorem c10638 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {1, 5, 7} → ¬ T {2, 4, 6} → False := by
  intro a184 n56 n72
  have hc := h.complementary {0, 3, 8, 9} {1, 5, 7} a184 (by decide) (by decide)
  have he : ( {0, 3, 8, 9} : Finset Labels)ᶜ \ {1, 5, 7} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n56 (hc.mpr n72)

theorem c10691 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 2, 5} → T {2, 4, 5} → T {2, 5, 6} → False := by
  intro a184 a39 a71 a76
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {2, 5} {1, 4, 6} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)

theorem c10693 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 2, 5} → T {2, 4, 5} → T {2, 5, 7} → False := by
  intro a184 a39 a71 a77
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {2, 5} {1, 4, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) a77)

theorem c10715 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 4, 5} → T {2, 4, 5} → T {4, 5, 6} → False := by
  intro a184 a50 a71 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {4, 5} {1, 2, 6} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c10717 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 4, 5} → T {2, 4, 5} → T {4, 5, 7} → False := by
  intro a184 a50 a71 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {4, 5} {1, 2, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c10718 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {1, 4, 5} → ¬ T {4, 5, 6} → ¬ T {4, 5, 7} → False := by
  intro a184 n50 n101 n102
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 8, 9} {4, 5} {1, 6, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n50 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) ht)

theorem c10719 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 4, 5} → T {4, 5, 6} → T {4, 5, 7} → False := by
  intro a184 a50 a101 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {4, 5} {1, 6, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c10725 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 4, 6} → T {2, 4, 6} → T {4, 6, 7} → False := by
  intro a184 a51 a72 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {4, 6} {1, 2, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c10727 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a184 a51 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {4, 6} {1, 5, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c10743 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 5, 6} → T {4, 5, 6} → T {5, 6, 7} → False := by
  intro a184 a55 a101 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {5, 6} {1, 4, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)

theorem c10744 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → ¬ T {2, 5, 6} → ¬ T {4, 5, 6} → ¬ T {5, 6, 7} → False := by
  intro a184 n76 n101 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 8, 9} {5, 6} {2, 4, 7} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)

theorem c10751 (h : TenSystem T Q) :
    Q {0, 3, 8, 9} → T {1, 5, 7} → T {4, 5, 7} → T {5, 6, 7} → False := by
  intro a184 a56 a102 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 8, 9} {5, 7} {1, 4, 6} a184 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)

theorem c10763 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 3} → T {7, 8, 9} → False := by
  intro a185 a37 a120
  have hc := h.complementary {0, 4, 5, 6} {1, 2, 3} a185 (by decide) (by decide)
  have he : ( {0, 4, 5, 6} : Finset Labels)ᶜ \ {1, 2, 3} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a120

theorem c10778 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ T {1, 7, 9} → ¬ T {2, 3, 8} → False := by
  intro a185 n63 n69
  have hc := h.complementary {0, 4, 5, 6} {1, 7, 9} a185 (by decide) (by decide)
  have he : ( {0, 4, 5, 6} : Finset Labels)ᶜ \ {1, 7, 9} = {2, 3, 8} := by decide
  rw [he] at hc
  exact n63 (hc.mpr n69)

theorem c10780 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ T {1, 8, 9} → ¬ T {2, 3, 7} → False := by
  intro a185 n64 n68
  have hc := h.complementary {0, 4, 5, 6} {1, 8, 9} a185 (by decide) (by decide)
  have he : ( {0, 4, 5, 6} : Finset Labels)ᶜ \ {1, 8, 9} = {2, 3, 7} := by decide
  rw [he] at hc
  exact n64 (hc.mpr n68)

theorem c10785 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 3} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a185 a37 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {1, 2} {3, 7, 9} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c10793 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a185 a37 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {1, 3} {2, 7, 9} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c10795 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a185 a37 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {1, 3} {2, 8, 9} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c10817 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 9} → T {1, 3, 9} → T {1, 8, 9} → False := by
  intro a185 a43 a49 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {1, 9} {2, 3, 8} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c10827 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 3} → T {2, 3, 8} → T {2, 3, 9} → False := by
  intro a185 a37 a69 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {2, 3} {1, 8, 9} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 3} = {2, 3, 8} by decide)) a69)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c10833 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 7} → T {2, 3, 7} → T {2, 7, 9} → False := by
  intro a185 a41 a68 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {2, 7} {1, 3, 9} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 7} = {2, 7, 9} by decide)) a84)

theorem c10849 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 9} → T {2, 3, 9} → T {2, 8, 9} → False := by
  intro a185 a43 a70 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {2, 9} {1, 3, 8} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c10851 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → T {1, 2, 9} → T {2, 7, 9} → T {2, 8, 9} → False := by
  intro a185 a43 a84 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 6} {2, 9} {1, 7, 8} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases038
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases038.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c10870 (h : TenSystem T Q) :
    Q {0, 4, 5, 6} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 7, 9} → False := by
  intro a185 n49 n70 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 6} {3, 9} {1, 2, 7} a185 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)

theorem c10903 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → T {1, 2, 3} → T {6, 8, 9} → False := by
  intro a186 a37 a119
  have hc := h.complementary {0, 4, 5, 7} {1, 2, 3} a186 (by decide) (by decide)
  have he : ( {0, 4, 5, 7} : Finset Labels)ᶜ \ {1, 2, 3} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a119

theorem c10925 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → T {1, 2, 3} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a186 a37 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 7} {1, 2} {3, 6, 9} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c10933 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a186 a37 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 7} {1, 3} {2, 6, 9} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c10935 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → T {1, 2, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a186 a37 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 7} {1, 3} {2, 8, 9} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c10965 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → T {1, 2, 3} → T {2, 3, 6} → T {2, 3, 9} → False := by
  intro a186 a37 a67 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 7} {2, 3} {1, 6, 9} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c11012 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 8, 9} → False := by
  intro a186 n49 n70 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 7} {3, 9} {1, 2, 8} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c11013 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → T {1, 3, 9} → T {2, 3, 9} → T {3, 8, 9} → False := by
  intro a186 a49 a70 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 7} {3, 9} {1, 2, 8} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

theorem c11032 (h : TenSystem T Q) :
    Q {0, 4, 5, 7} → ¬ T {2, 6, 9} → ¬ T {3, 6, 9} → ¬ T {6, 8, 9} → False := by
  intro a186 n82 n97 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 7} {6, 9} {2, 3, 8} a186 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n82 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) ht)
  · exact n97 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 9} = {3, 6, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) ht)

theorem c11043 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 3} → T {6, 7, 9} → False := by
  intro a187 a37 a118
  have hc := h.complementary {0, 4, 5, 8} {1, 2, 3} a187 (by decide) (by decide)
  have he : ( {0, 4, 5, 8} : Finset Labels)ᶜ \ {1, 2, 3} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a118

theorem c11048 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 2, 9} → ¬ T {3, 6, 7} → False := by
  intro a187 n43 n95
  have hc := h.complementary {0, 4, 5, 8} {1, 2, 9} a187 (by decide) (by decide)
  have he : ( {0, 4, 5, 8} : Finset Labels)ᶜ \ {1, 2, 9} = {3, 6, 7} := by decide
  rw [he] at hc
  exact n43 (hc.mpr n95)

theorem c11052 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 3, 7} → ¬ T {2, 6, 9} → False := by
  intro a187 n47 n82
  have hc := h.complementary {0, 4, 5, 8} {1, 3, 7} a187 (by decide) (by decide)
  have he : ( {0, 4, 5, 8} : Finset Labels)ᶜ \ {1, 3, 7} = {2, 6, 9} := by decide
  rw [he] at hc
  exact n47 (hc.mpr n82)

theorem c11054 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 3, 9} → ¬ T {2, 6, 7} → False := by
  intro a187 n49 n80
  have hc := h.complementary {0, 4, 5, 8} {1, 3, 9} a187 (by decide) (by decide)
  have he : ( {0, 4, 5, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 6, 7} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n80)

theorem c11058 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 6, 9} → ¬ T {2, 3, 7} → False := by
  intro a187 n61 n68
  have hc := h.complementary {0, 4, 5, 8} {1, 6, 9} a187 (by decide) (by decide)
  have he : ( {0, 4, 5, 8} : Finset Labels)ᶜ \ {1, 6, 9} = {2, 3, 7} := by decide
  rw [he] at hc
  exact n61 (hc.mpr n68)

theorem c11061 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 7, 9} → T {2, 3, 6} → False := by
  intro a187 a63 a67
  have hc := h.complementary {0, 4, 5, 8} {1, 7, 9} a187 (by decide) (by decide)
  have he : ( {0, 4, 5, 8} : Finset Labels)ᶜ \ {1, 7, 9} = {2, 3, 6} := by decide
  rw [he] at hc
  exact hc.mp a63 a67

theorem c11065 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 3} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a187 a37 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {1, 2} {3, 6, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c11067 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 3} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a187 a37 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {1, 2} {3, 7, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c11068 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 2, 6} → ¬ T {1, 2, 7} → ¬ T {1, 2, 9} → False := by
  intro a187 n40 n41 n43
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 8} {1, 2} {6, 7, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) ht)

theorem c11073 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a187 a37 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {1, 3} {2, 6, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11075 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a187 a37 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {1, 3} {2, 7, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11076 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 3, 6} → ¬ T {1, 3, 7} → ¬ T {1, 3, 9} → False := by
  intro a187 n46 n47 n49
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 8} {1, 3} {6, 7, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) ht)

theorem c11087 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 7} → T {1, 3, 7} → T {1, 6, 7} → False := by
  intro a187 a41 a47 a59
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {1, 7} {2, 3, 6} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 7} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 7} = {1, 6, 7} by decide)) a59)

theorem c11097 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 9} → T {1, 3, 9} → T {1, 7, 9} → False := by
  intro a187 a43 a49 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {1, 9} {2, 3, 7} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)

theorem c11115 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 6} → T {2, 6, 7} → T {2, 6, 9} → False := by
  intro a187 a40 a80 a82
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {2, 6} {1, 7, 9} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) a82)

theorem c11119 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 2, 7} → T {2, 3, 7} → T {2, 6, 7} → False := by
  intro a187 a41 a68 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {2, 7} {1, 3, 6} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c11133 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {2, 3, 9} → T {2, 6, 9} → T {2, 7, 9} → False := by
  intro a187 a70 a82 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {2, 9} {3, 6, 7} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c11134 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 6, 7} → False := by
  intro a187 n46 n67 n95
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 8} {3, 6} {1, 2, 7} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) ht)

theorem c11150 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 6, 9} → False := by
  intro a187 n49 n70 n97
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 8} {3, 9} {1, 2, 6} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n97 (Eq.mp (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) ht)

theorem c11152 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 7, 9} → False := by
  intro a187 n49 n70 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 8} {3, 9} {1, 2, 7} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)

theorem c11153 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → T {1, 3, 9} → T {2, 3, 9} → T {3, 7, 9} → False := by
  intro a187 a49 a70 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 8} {3, 9} {1, 2, 7} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c11168 (h : TenSystem T Q) :
    Q {0, 4, 5, 8} → ¬ T {1, 6, 9} → ¬ T {2, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a187 n61 n82 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 5, 8} {6, 9} {1, 2, 7} a187 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n61 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c11183 (h : TenSystem T Q) :
    Q {0, 4, 5, 9} → T {1, 2, 3} → T {6, 7, 8} → False := by
  intro a188 a37 a117
  have hc := h.complementary {0, 4, 5, 9} {1, 2, 3} a188 (by decide) (by decide)
  have he : ( {0, 4, 5, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a37 a117

theorem c11211 (h : TenSystem T Q) :
    Q {0, 4, 5, 9} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 7} → False := by
  intro a188 a37 a46 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 9} {1, 3} {2, 6, 7} a188 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c11315 (h : TenSystem T Q) :
    Q {0, 4, 5, 9} → T {1, 7, 8} → T {2, 7, 8} → T {3, 7, 8} → False := by
  intro a188 a62 a83 a98
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 5, 9} {7, 8} {1, 2, 3} a188 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 8} = {1, 7, 8} by decide)) a62)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 8} = {2, 7, 8} by decide)) a83)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 8} = {3, 7, 8} by decide)) a98)

theorem c11323 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {5, 8, 9} → False := by
  intro a189 a37 a116
  have hc := h.complementary {0, 4, 6, 7} {1, 2, 3} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 2, 3} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a116

theorem c11325 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 5} → T {3, 8, 9} → False := by
  intro a189 a39 a100
  have hc := h.complementary {0, 4, 6, 7} {1, 2, 5} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 2, 5} = {3, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a39 a100

theorem c11326 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 2, 8} → ¬ T {3, 5, 9} → False := by
  intro a189 n42 n94
  have hc := h.complementary {0, 4, 6, 7} {1, 2, 8} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 2, 8} = {3, 5, 9} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n94)

theorem c11328 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 2, 9} → ¬ T {3, 5, 8} → False := by
  intro a189 n43 n93
  have hc := h.complementary {0, 4, 6, 7} {1, 2, 9} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 2, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n43 (hc.mpr n93)

theorem c11329 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 9} → T {3, 5, 8} → False := by
  intro a189 a43 a93
  have hc := h.complementary {0, 4, 6, 7} {1, 2, 9} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 2, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a43 a93

theorem c11330 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 3, 5} → ¬ T {2, 8, 9} → False := by
  intro a189 n45 n85
  have hc := h.complementary {0, 4, 6, 7} {1, 3, 5} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 3, 5} = {2, 8, 9} := by decide
  rw [he] at hc
  exact n45 (hc.mpr n85)

theorem c11334 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 3, 9} → ¬ T {2, 5, 8} → False := by
  intro a189 n49 n78
  have hc := h.complementary {0, 4, 6, 7} {1, 3, 9} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 5, 8} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n78)

theorem c11336 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 5, 8} → ¬ T {2, 3, 9} → False := by
  intro a189 n57 n70
  have hc := h.complementary {0, 4, 6, 7} {1, 5, 8} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n70)

theorem c11337 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 5, 8} → T {2, 3, 9} → False := by
  intro a189 a57 a70
  have hc := h.complementary {0, 4, 6, 7} {1, 5, 8} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a57 a70

theorem c11339 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 5, 9} → T {2, 3, 8} → False := by
  intro a189 a58 a69
  have hc := h.complementary {0, 4, 6, 7} {1, 5, 9} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 5, 9} = {2, 3, 8} := by decide
  rw [he] at hc
  exact hc.mp a58 a69

theorem c11341 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 8, 9} → T {2, 3, 5} → False := by
  intro a189 a64 a66
  have hc := h.complementary {0, 4, 6, 7} {1, 8, 9} a189 (by decide) (by decide)
  have he : ( {0, 4, 6, 7} : Finset Labels)ᶜ \ {1, 8, 9} = {2, 3, 5} := by decide
  rw [he] at hc
  exact hc.mp a64 a66

theorem c11345 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {1, 2, 5} → T {1, 2, 9} → False := by
  intro a189 a37 a39 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {1, 2} {3, 5, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases041
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases041.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c12311 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 3, 4} → T {2, 7, 9} → False := by
  intro a196 a44 a84
  have hc := h.complementary {0, 5, 6, 8} {1, 3, 4} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 3, 4} = {2, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a44 a84

theorem c12314 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 3, 9} → ¬ T {2, 4, 7} → False := by
  intro a196 n49 n73
  have hc := h.complementary {0, 5, 6, 8} {1, 3, 9} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n73)

theorem c12316 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 4, 7} → ¬ T {2, 3, 9} → False := by
  intro a196 n52 n70
  have hc := h.complementary {0, 5, 6, 8} {1, 4, 7} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n52 (hc.mpr n70)

theorem c12317 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 4, 7} → T {2, 3, 9} → False := by
  intro a196 a52 a70
  have hc := h.complementary {0, 5, 6, 8} {1, 4, 7} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a52 a70

theorem c12321 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 7, 9} → T {2, 3, 4} → False := by
  intro a196 a63 a65
  have hc := h.complementary {0, 5, 6, 8} {1, 7, 9} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 7, 9} = {2, 3, 4} := by decide
  rw [he] at hc
  exact hc.mp a63 a65

theorem c12327 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a196 a37 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {1, 2} {3, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c12328 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 4} → ¬ T {1, 2, 7} → ¬ T {1, 2, 9} → False := by
  intro a196 n38 n41 n43
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {1, 2} {4, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) ht)

theorem c12331 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 7} → False := by
  intro a196 a37 a44 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {1, 3} {2, 4, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c12333 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a196 a37 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {1, 3} {2, 4, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c12335 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a196 a37 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {1, 3} {2, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c12336 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 3, 4} → ¬ T {1, 3, 7} → ¬ T {1, 3, 9} → False := by
  intro a196 n44 n47 n49
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {1, 3} {4, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) ht)

theorem c12338 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 4} → ¬ T {1, 3, 4} → ¬ T {1, 4, 7} → False := by
  intro a196 n38 n44 n52
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {1, 4} {2, 3, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) ht)
  · exact n44 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 4} = {1, 3, 4} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 4} = {1, 4, 7} by decide)) ht)

theorem c12341 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 4} → T {1, 3, 4} → T {1, 4, 9} → False := by
  intro a196 a38 a44 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {1, 4} {2, 3, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) a54)

theorem c12354 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 9} → ¬ T {1, 3, 9} → ¬ T {1, 4, 9} → False := by
  intro a196 n43 n49 n54
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {1, 9} {2, 3, 4} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n54 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) ht)

theorem c12356 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 9} → ¬ T {1, 3, 9} → ¬ T {1, 7, 9} → False := by
  intro a196 n43 n49 n63
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {1, 9} {2, 3, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n63 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) ht)

theorem c12363 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {2, 3, 4} → T {2, 3, 7} → False := by
  intro a196 a37 a65 a68
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 3} {1, 4, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) a68)

theorem c12365 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {2, 3, 4} → T {2, 3, 9} → False := by
  intro a196 a37 a65 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 3} {1, 4, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c12367 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {2, 3, 7} → T {2, 3, 9} → False := by
  intro a196 a37 a68 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 3} {1, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c12370 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 7} → False := by
  intro a196 n38 n65 n73
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {2, 4} {1, 3, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) ht)

theorem c12372 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 9} → False := by
  intro a196 n38 n65 n75
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {2, 4} {1, 3, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 4} = {2, 4, 9} by decide)) ht)

theorem c12375 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 4} → T {2, 4, 7} → T {2, 4, 9} → False := by
  intro a196 a38 a73 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 4} {1, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 4} = {2, 4, 9} by decide)) a75)

theorem c12377 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {2, 3, 4} → T {2, 4, 7} → T {2, 4, 9} → False := by
  intro a196 a65 a73 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 4} {3, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 4} = {2, 4, 9} by decide)) a75)

theorem c12380 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 7} → ¬ T {2, 3, 7} → ¬ T {2, 7, 9} → False := by
  intro a196 n41 n68 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {2, 7} {1, 3, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n41 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 7} = {2, 7, 9} by decide)) ht)

theorem c12381 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 7} → T {2, 3, 7} → T {2, 7, 9} → False := by
  intro a196 a41 a68 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 7} {1, 3, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 7} = {2, 7, 9} by decide)) a84)

theorem c12390 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 9} → ¬ T {2, 4, 9} → ¬ T {2, 7, 9} → False := by
  intro a196 n43 n75 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {2, 9} {1, 4, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) ht)

theorem c12393 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {2, 3, 9} → T {2, 4, 9} → T {2, 7, 9} → False := by
  intro a196 a70 a75 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {2, 9} {3, 4, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c12396 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 3, 4} → ¬ T {2, 3, 4} → ¬ T {3, 4, 9} → False := by
  intro a196 n44 n65 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {3, 4} {1, 2, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 4} = {1, 3, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) ht)

theorem c12397 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 3, 4} → T {2, 3, 4} → T {3, 4, 9} → False := by
  intro a196 a44 a65 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {3, 4} {1, 2, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c12399 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 3, 4} → T {3, 4, 7} → T {3, 4, 9} → False := by
  intro a196 a44 a88 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {3, 4} {1, 7, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c12410 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 4, 9} → False := by
  intro a196 n49 n70 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {3, 9} {1, 2, 4} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) ht)

theorem c12413 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 3, 9} → T {2, 3, 9} → T {3, 7, 9} → False := by
  intro a196 a49 a70 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {3, 9} {1, 2, 7} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c12419 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 4, 7} → T {2, 4, 7} → T {3, 4, 7} → False := by
  intro a196 a52 a73 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 8} {4, 7} {1, 2, 3} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c12422 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a196 n52 n88 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {4, 7} {1, 3, 9} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c12436 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 7, 9} → ¬ T {2, 7, 9} → ¬ T {4, 7, 9} → False := by
  intro a196 n63 n84 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 8} {7, 9} {1, 2, 4} a196 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n63 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) ht)

theorem c12443 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → T {1, 2, 3} → T {4, 7, 8} → False := by
  intro a197 a37 a108
  have hc := h.complementary {0, 5, 6, 9} {1, 2, 3} a197 (by decide) (by decide)
  have he : ( {0, 5, 6, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a37 a108

theorem c12448 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → ¬ T {1, 2, 8} → ¬ T {3, 4, 7} → False := by
  intro a197 n42 n88
  have hc := h.complementary {0, 5, 6, 9} {1, 2, 8} a197 (by decide) (by decide)
  have he : ( {0, 5, 6, 9} : Finset Labels)ᶜ \ {1, 2, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n88)

theorem c12459 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → T {1, 4, 8} → T {2, 3, 7} → False := by
  intro a197 a53 a68
  have hc := h.complementary {0, 5, 6, 9} {1, 4, 8} a197 (by decide) (by decide)
  have he : ( {0, 5, 6, 9} : Finset Labels)ᶜ \ {1, 4, 8} = {2, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a53 a68

theorem c12471 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 7} → False := by
  intro a197 a37 a44 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 9} {1, 3} {2, 4, 7} a197 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c12510 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → ¬ T {1, 2, 4} → ¬ T {2, 3, 4} → ¬ T {2, 4, 7} → False := by
  intro a197 n38 n65 n73
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 9} {2, 4} {1, 3, 7} a197 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 4} = {1, 2, 4} by decide)) ht)
  · exact n65 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 4} = {2, 4, 7} by decide)) ht)

theorem c12559 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → T {1, 4, 7} → T {2, 4, 7} → T {3, 4, 7} → False := by
  intro a197 a52 a73 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 9} {4, 7} {1, 2, 3} a197 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c12575 (h : TenSystem T Q) :
    Q {0, 5, 6, 9} → T {1, 7, 8} → T {2, 7, 8} → T {3, 7, 8} → False := by
  intro a197 a62 a83 a98
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 9} {7, 8} {1, 2, 3} a197 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 8} = {1, 7, 8} by decide)) a62)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 8} = {2, 7, 8} by decide)) a83)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 8} = {3, 7, 8} by decide)) a98)

theorem c12583 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {4, 6, 9} → False := by
  intro a198 a37 a107
  have hc := h.complementary {0, 5, 7, 8} {1, 2, 3} a198 (by decide) (by decide)
  have he : ( {0, 5, 7, 8} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a107

theorem c12587 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 6} → T {3, 4, 9} → False := by
  intro a198 a40 a90
  have hc := h.complementary {0, 5, 7, 8} {1, 2, 6} a198 (by decide) (by decide)
  have he : ( {0, 5, 7, 8} : Finset Labels)ᶜ \ {1, 2, 6} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a40 a90

theorem c12591 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 3, 4} → T {2, 6, 9} → False := by
  intro a198 a44 a82
  have hc := h.complementary {0, 5, 7, 8} {1, 3, 4} a198 (by decide) (by decide)
  have he : ( {0, 5, 7, 8} : Finset Labels)ᶜ \ {1, 3, 4} = {2, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a44 a82

theorem c12594 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 3, 9} → ¬ T {2, 4, 6} → False := by
  intro a198 n49 n72
  have hc := h.complementary {0, 5, 7, 8} {1, 3, 9} a198 (by decide) (by decide)
  have he : ( {0, 5, 7, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n72)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases042
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases042.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c12596 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 4, 6} → ¬ T {2, 3, 9} → False := by
  intro a198 n51 n70
  have hc := h.complementary {0, 5, 7, 8} {1, 4, 6} a198 (by decide) (by decide)
  have he : ( {0, 5, 7, 8} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n51 (hc.mpr n70)

theorem c12597 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 4, 6} → T {2, 3, 9} → False := by
  intro a198 a51 a70
  have hc := h.complementary {0, 5, 7, 8} {1, 4, 6} a198 (by decide) (by decide)
  have he : ( {0, 5, 7, 8} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a51 a70

theorem c12605 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a198 a37 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {1, 2} {3, 4, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c12607 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a198 a37 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {1, 2} {3, 6, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c12613 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a198 a37 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {1, 3} {2, 4, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c12615 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a198 a37 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {1, 3} {2, 6, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c12616 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 3, 4} → ¬ T {1, 3, 6} → ¬ T {1, 3, 9} → False := by
  intro a198 n44 n46 n49
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {1, 3} {4, 6, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n44 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) ht)

theorem c12634 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 2, 9} → ¬ T {1, 3, 9} → ¬ T {1, 4, 9} → False := by
  intro a198 n43 n49 n54
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {1, 9} {2, 3, 4} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n54 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) ht)

theorem c12635 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 9} → T {1, 3, 9} → T {1, 4, 9} → False := by
  intro a198 a43 a49 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {1, 9} {2, 3, 4} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) a54)

theorem c12636 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 2, 9} → ¬ T {1, 3, 9} → ¬ T {1, 6, 9} → False := by
  intro a198 n43 n49 n61
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {1, 9} {2, 3, 6} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n61 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) ht)

theorem c12645 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {2, 3, 4} → T {2, 3, 9} → False := by
  intro a198 a37 a65 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {2, 3} {1, 4, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 3} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c12647 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 3} → T {2, 3, 6} → T {2, 3, 9} → False := by
  intro a198 a37 a67 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {2, 3} {1, 6, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c12657 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {2, 3, 4} → T {2, 4, 6} → T {2, 4, 9} → False := by
  intro a198 a65 a72 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {2, 4} {3, 6, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 4} = {2, 4, 9} by decide)) a75)

theorem c12663 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 2, 6} → T {2, 4, 6} → T {2, 6, 9} → False := by
  intro a198 a40 a72 a82
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {2, 6} {1, 4, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) a82)

theorem c12682 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 4, 6} → False := by
  intro a198 n46 n67 n87
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {3, 6} {1, 2, 4} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) ht)

theorem c12684 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 6, 9} → False := by
  intro a198 n46 n67 n97
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {3, 6} {1, 2, 9} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n97 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 6} = {3, 6, 9} by decide)) ht)

theorem c12690 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 4, 9} → False := by
  intro a198 n49 n70 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {3, 9} {1, 2, 4} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) ht)

theorem c12691 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 3, 9} → T {2, 3, 9} → T {3, 4, 9} → False := by
  intro a198 a49 a70 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {3, 9} {1, 2, 4} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)

theorem c12695 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 3, 9} → T {3, 4, 9} → T {3, 6, 9} → False := by
  intro a198 a49 a90 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {3, 9} {1, 4, 6} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)

theorem c12699 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 4, 6} → T {2, 4, 6} → T {3, 4, 6} → False := by
  intro a198 a51 a72 a87
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {4, 6} {1, 2, 3} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)

theorem c12707 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → T {1, 4, 9} → T {2, 4, 9} → T {3, 4, 9} → False := by
  intro a198 a54 a75 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 8} {4, 9} {1, 2, 3} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)

theorem c12710 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 4, 9} → ¬ T {3, 4, 9} → ¬ T {4, 6, 9} → False := by
  intro a198 n54 n90 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {4, 9} {1, 3, 6} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n54 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) ht)

theorem c12716 (h : TenSystem T Q) :
    Q {0, 5, 7, 8} → ¬ T {1, 6, 9} → ¬ T {2, 6, 9} → ¬ T {4, 6, 9} → False := by
  intro a198 n61 n82 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 7, 8} {6, 9} {1, 2, 4} a198 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n61 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)

theorem c12723 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → T {1, 2, 3} → T {4, 6, 8} → False := by
  intro a199 a37 a106
  have hc := h.complementary {0, 5, 7, 9} {1, 2, 3} a199 (by decide) (by decide)
  have he : ( {0, 5, 7, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a37 a106

theorem c12726 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → ¬ T {1, 2, 6} → ¬ T {3, 4, 8} → False := by
  intro a199 n40 n89
  have hc := h.complementary {0, 5, 7, 9} {1, 2, 6} a199 (by decide) (by decide)
  have he : ( {0, 5, 7, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {3, 4, 8} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n89)

theorem c12735 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → T {1, 3, 8} → T {2, 4, 6} → False := by
  intro a199 a48 a72
  have hc := h.complementary {0, 5, 7, 9} {1, 3, 8} a199 (by decide) (by decide)
  have he : ( {0, 5, 7, 9} : Finset Labels)ᶜ \ {1, 3, 8} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a48 a72

theorem c12736 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → ¬ T {1, 4, 6} → ¬ T {2, 3, 8} → False := by
  intro a199 n51 n69
  have hc := h.complementary {0, 5, 7, 9} {1, 4, 6} a199 (by decide) (by decide)
  have he : ( {0, 5, 7, 9} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 3, 8} := by decide
  rw [he] at hc
  exact n51 (hc.mpr n69)

theorem c12751 (h : TenSystem T Q) :
    Q {0, 5, 7, 9} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 6} → False := by
  intro a199 a37 a44 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 7, 9} {1, 3} {2, 4, 6} a199 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c12863 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {4, 6, 7} → False := by
  intro a200 a37 a105
  have hc := h.complementary {0, 5, 8, 9} {1, 2, 3} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a37 a105

theorem c12864 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 4} → ¬ T {3, 6, 7} → False := by
  intro a200 n38 n95
  have hc := h.complementary {0, 5, 8, 9} {1, 2, 4} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {3, 6, 7} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n95)

theorem c12866 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 6} → ¬ T {3, 4, 7} → False := by
  intro a200 n40 n88
  have hc := h.complementary {0, 5, 8, 9} {1, 2, 6} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n88)

theorem c12867 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 6} → T {3, 4, 7} → False := by
  intro a200 a40 a88
  have hc := h.complementary {0, 5, 8, 9} {1, 2, 6} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a40 a88

theorem c12868 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 7} → ¬ T {3, 4, 6} → False := by
  intro a200 n41 n87
  have hc := h.complementary {0, 5, 8, 9} {1, 2, 7} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 2, 7} = {3, 4, 6} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n87)

theorem c12869 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 7} → T {3, 4, 6} → False := by
  intro a200 a41 a87
  have hc := h.complementary {0, 5, 8, 9} {1, 2, 7} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 2, 7} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a41 a87

theorem c12871 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 3, 4} → T {2, 6, 7} → False := by
  intro a200 a44 a80
  have hc := h.complementary {0, 5, 8, 9} {1, 3, 4} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 3, 4} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a44 a80

theorem c12872 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 3, 6} → ¬ T {2, 4, 7} → False := by
  intro a200 n46 n73
  have hc := h.complementary {0, 5, 8, 9} {1, 3, 6} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {2, 4, 7} := by decide
  rw [he] at hc
  exact n46 (hc.mpr n73)

theorem c12874 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 3, 7} → ¬ T {2, 4, 6} → False := by
  intro a200 n47 n72
  have hc := h.complementary {0, 5, 8, 9} {1, 3, 7} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 3, 7} = {2, 4, 6} := by decide
  rw [he] at hc
  exact n47 (hc.mpr n72)

theorem c12875 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 3, 7} → T {2, 4, 6} → False := by
  intro a200 a47 a72
  have hc := h.complementary {0, 5, 8, 9} {1, 3, 7} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 3, 7} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a47 a72

theorem c12877 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 4, 6} → T {2, 3, 7} → False := by
  intro a200 a51 a68
  have hc := h.complementary {0, 5, 8, 9} {1, 4, 6} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a51 a68

theorem c12878 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 4, 7} → ¬ T {2, 3, 6} → False := by
  intro a200 n52 n67
  have hc := h.complementary {0, 5, 8, 9} {1, 4, 7} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {2, 3, 6} := by decide
  rw [he] at hc
  exact n52 (hc.mpr n67)

theorem c12881 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 6, 7} → T {2, 3, 4} → False := by
  intro a200 a59 a65
  have hc := h.complementary {0, 5, 8, 9} {1, 6, 7} a200 (by decide) (by decide)
  have he : ( {0, 5, 8, 9} : Finset Labels)ᶜ \ {1, 6, 7} = {2, 3, 4} := by decide
  rw [he] at hc
  exact hc.mp a59 a65

theorem c12883 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {1, 2, 4} → T {1, 2, 6} → False := by
  intro a200 a37 a38 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 2} {3, 4, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c12885 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {1, 2, 4} → T {1, 2, 7} → False := by
  intro a200 a37 a38 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 2} {3, 4, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c12887 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {1, 2, 6} → T {1, 2, 7} → False := by
  intro a200 a37 a40 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 2} {3, 6, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c12888 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → ¬ T {1, 2, 4} → ¬ T {1, 2, 6} → ¬ T {1, 2, 7} → False := by
  intro a200 n38 n40 n41
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 8, 9} {1, 2} {4, 6, 7} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) ht)

theorem c12891 (h : TenSystem T Q) :
    Q {0, 5, 8, 9} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 6} → False := by
  intro a200 a37 a44 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 8, 9} {1, 3} {2, 4, 6} a200 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases044
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases044.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c13399 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 4, 5} → T {2, 4, 5} → T {3, 4, 5} → False := by
  intro a203 a50 a71 a86
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 8, 9} {4, 5} {1, 2, 3} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)

theorem c13407 (h : TenSystem T Q) :
    Q {0, 6, 8, 9} → T {1, 4, 7} → T {2, 4, 7} → T {3, 4, 7} → False := by
  intro a203 a52 a73 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 6, 8, 9} {4, 7} {1, 2, 3} a203 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c13423 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → T {1, 2, 3} → T {4, 5, 6} → False := by
  intro a204 a37 a101
  have hc := h.complementary {0, 7, 8, 9} {1, 2, 3} a204 (by decide) (by decide)
  have he : ( {0, 7, 8, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a37 a101

theorem c13425 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → T {1, 2, 4} → T {3, 5, 6} → False := by
  intro a204 a38 a91
  have hc := h.complementary {0, 7, 8, 9} {1, 2, 4} a204 (by decide) (by decide)
  have he : ( {0, 7, 8, 9} : Finset Labels)ᶜ \ {1, 2, 4} = {3, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a38 a91

theorem c13439 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → T {1, 4, 6} → T {2, 3, 5} → False := by
  intro a204 a51 a66
  have hc := h.complementary {0, 7, 8, 9} {1, 4, 6} a204 (by decide) (by decide)
  have he : ( {0, 7, 8, 9} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 3, 5} := by decide
  rw [he] at hc
  exact hc.mp a51 a66

theorem c13455 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 6} → False := by
  intro a204 a37 a45 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 7, 8, 9} {1, 3} {2, 5, 6} a204 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c13497 (h : TenSystem T Q) :
    Q {0, 7, 8, 9} → T {2, 3, 4} → T {2, 4, 5} → T {2, 4, 6} → False := by
  intro a204 a65 a71 a72
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 7, 8, 9} {2, 4} {3, 5, 6} a204 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 4} = {2, 3, 4} by decide)) a65)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 4} = {2, 4, 5} by decide)) a71)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 4} = {2, 4, 6} by decide)) a72)

theorem c13562 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 5, 6} → ¬ T {7, 8, 9} → False := by
  intro a205 n27 n120
  have hc := h.complementary {1, 2, 3, 4} {0, 5, 6} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 5, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n27 (hc.mpr n120)

theorem c13563 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 5, 6} → T {7, 8, 9} → False := by
  intro a205 a27 a120
  have hc := h.complementary {1, 2, 3, 4} {0, 5, 6} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 5, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a27 a120

theorem c13566 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 5, 8} → ¬ T {6, 7, 9} → False := by
  intro a205 n29 n118
  have hc := h.complementary {1, 2, 3, 4} {0, 5, 8} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n118)

theorem c13567 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 5, 8} → T {6, 7, 9} → False := by
  intro a205 a29 a118
  have hc := h.complementary {1, 2, 3, 4} {0, 5, 8} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 5, 8} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a118

theorem c13571 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 6, 7} → T {5, 8, 9} → False := by
  intro a205 a31 a116
  have hc := h.complementary {1, 2, 3, 4} {0, 6, 7} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 6, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a31 a116

theorem c13572 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 6, 8} → ¬ T {5, 7, 9} → False := by
  intro a205 n32 n115
  have hc := h.complementary {1, 2, 3, 4} {0, 6, 8} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 6, 8} = {5, 7, 9} := by decide
  rw [he] at hc
  exact n32 (hc.mpr n115)

theorem c13574 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 6, 9} → ¬ T {5, 7, 8} → False := by
  intro a205 n33 n114
  have hc := h.complementary {1, 2, 3, 4} {0, 6, 9} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 6, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n33 (hc.mpr n114)

theorem c13575 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 6, 9} → T {5, 7, 8} → False := by
  intro a205 a33 a114
  have hc := h.complementary {1, 2, 3, 4} {0, 6, 9} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 6, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a33 a114

theorem c13577 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 7, 8} → T {5, 6, 9} → False := by
  intro a205 a34 a113
  have hc := h.complementary {1, 2, 3, 4} {0, 7, 8} a205 (by decide) (by decide)
  have he : ( {1, 2, 3, 4} : Finset Labels)ᶜ \ {0, 7, 8} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a34 a113

theorem c13592 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 5, 6} → ¬ T {0, 6, 7} → ¬ T {0, 6, 9} → False := by
  intro a205 n27 n31 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 4} {0, 6} {5, 7, 9} a205 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) ht)
  · exact n31 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 6} = {0, 6, 9} by decide)) ht)

theorem c13631 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 5, 7} → T {5, 6, 7} → T {5, 7, 8} → False := by
  intro a205 a28 a111 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 4} {5, 7} {0, 6, 8} a205 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 7} = {0, 5, 7} by decide)) a28)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 7} = {5, 7, 8} by decide)) a114)

theorem c13640 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a205 n29 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 4} {5, 8} {0, 6, 9} a205 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c13641 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a205 a29 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 4} {5, 8} {0, 6, 9} a205 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c13649 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → T {0, 5, 9} → T {5, 6, 9} → T {5, 8, 9} → False := by
  intro a205 a30 a113 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 4} {5, 9} {0, 6, 8} a205 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c13698 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {0, 8, 9} → ¬ T {6, 8, 9} → ¬ T {7, 8, 9} → False := by
  intro a205 n36 n119 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 4} {8, 9} {0, 6, 7} a205 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n36 (Eq.mp (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) ht)

theorem c13702 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → ¬ T {0, 4, 6} → ¬ T {7, 8, 9} → False := by
  intro a206 n23 n120
  have hc := h.complementary {1, 2, 3, 5} {0, 4, 6} a206 (by decide) (by decide)
  have he : ( {1, 2, 3, 5} : Finset Labels)ᶜ \ {0, 4, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n120)

theorem c13703 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 6} → T {7, 8, 9} → False := by
  intro a206 a23 a120
  have hc := h.complementary {1, 2, 3, 5} {0, 4, 6} a206 (by decide) (by decide)
  have he : ( {1, 2, 3, 5} : Finset Labels)ᶜ \ {0, 4, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a120

theorem c13709 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 9} → T {6, 7, 8} → False := by
  intro a206 a26 a117
  have hc := h.complementary {1, 2, 3, 5} {0, 4, 9} a206 (by decide) (by decide)
  have he : ( {1, 2, 3, 5} : Finset Labels)ᶜ \ {0, 4, 9} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a26 a117

theorem c13719 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 7, 9} → T {4, 6, 8} → False := by
  intro a206 a35 a106
  have hc := h.complementary {1, 2, 3, 5} {0, 7, 9} a206 (by decide) (by decide)
  have he : ( {1, 2, 3, 5} : Finset Labels)ᶜ \ {0, 7, 9} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a35 a106

theorem c13720 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → ¬ T {0, 8, 9} → ¬ T {4, 6, 7} → False := by
  intro a206 n36 n105
  have hc := h.complementary {1, 2, 3, 5} {0, 8, 9} a206 (by decide) (by decide)
  have he : ( {1, 2, 3, 5} : Finset Labels)ᶜ \ {0, 8, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n36 (hc.mpr n105)

theorem c13757 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 9} → T {0, 6, 9} → T {0, 8, 9} → False := by
  intro a206 a26 a33 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 5} {0, 9} {4, 6, 8} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c13772 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → ¬ T {0, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a206 n24 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 5} {4, 7} {0, 6, 9} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c13773 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a206 a24 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 5} {4, 7} {0, 6, 9} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c13775 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 7} → T {4, 7, 8} → T {4, 7, 9} → False := by
  intro a206 a24 a108 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 5} {4, 7} {0, 8, 9} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c13787 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a206 a26 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 5} {4, 9} {0, 6, 7} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c13791 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 4, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a206 a26 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 5} {4, 9} {0, 7, 8} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c13827 (h : TenSystem T Q) :
    Q {1, 2, 3, 5} → T {0, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a206 a35 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 5} {7, 9} {0, 4, 6} a206 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c13842 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {0, 4, 5} → ¬ T {7, 8, 9} → False := by
  intro a207 n22 n120
  have hc := h.complementary {1, 2, 3, 6} {0, 4, 5} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 4, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n120)

theorem c13843 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → T {0, 4, 5} → T {7, 8, 9} → False := by
  intro a207 a22 a120
  have hc := h.complementary {1, 2, 3, 6} {0, 4, 5} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 4, 5} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a22 a120

theorem c13844 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {0, 4, 7} → ¬ T {5, 8, 9} → False := by
  intro a207 n24 n116
  have hc := h.complementary {1, 2, 3, 6} {0, 4, 7} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 4, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n116)

theorem c13845 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → T {0, 4, 7} → T {5, 8, 9} → False := by
  intro a207 a24 a116
  have hc := h.complementary {1, 2, 3, 6} {0, 4, 7} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 4, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a116

theorem c13849 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → T {0, 4, 9} → T {5, 7, 8} → False := by
  intro a207 a26 a114
  have hc := h.complementary {1, 2, 3, 6} {0, 4, 9} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 4, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a26 a114

theorem c13850 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {0, 5, 7} → ¬ T {4, 8, 9} → False := by
  intro a207 n28 n110
  have hc := h.complementary {1, 2, 3, 6} {0, 5, 7} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 5, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n110)

theorem c13852 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {0, 5, 8} → ¬ T {4, 7, 9} → False := by
  intro a207 n29 n109
  have hc := h.complementary {1, 2, 3, 6} {0, 5, 8} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n109)

theorem c13853 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → T {0, 5, 8} → T {4, 7, 9} → False := by
  intro a207 a29 a109
  have hc := h.complementary {1, 2, 3, 6} {0, 5, 8} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a109

theorem c13855 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → T {0, 5, 9} → T {4, 7, 8} → False := by
  intro a207 a30 a108
  have hc := h.complementary {1, 2, 3, 6} {0, 5, 9} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 5, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a30 a108

theorem c13859 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → T {0, 7, 9} → T {4, 5, 8} → False := by
  intro a207 a35 a103
  have hc := h.complementary {1, 2, 3, 6} {0, 7, 9} a207 (by decide) (by decide)
  have he : ( {1, 2, 3, 6} : Finset Labels)ᶜ \ {0, 7, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a35 a103

theorem c13982 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 4, 5} → ¬ T {6, 8, 9} → False := by
  intro a208 n22 n119
  have hc := h.complementary {1, 2, 3, 7} {0, 4, 5} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 4, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n119)

theorem c13983 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 4, 5} → T {6, 8, 9} → False := by
  intro a208 a22 a119
  have hc := h.complementary {1, 2, 3, 7} {0, 4, 5} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 4, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a22 a119

theorem c13985 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 4, 6} → T {5, 8, 9} → False := by
  intro a208 a23 a116
  have hc := h.complementary {1, 2, 3, 7} {0, 4, 6} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 4, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a116

theorem c13987 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 4, 8} → T {5, 6, 9} → False := by
  intro a208 a25 a113
  have hc := h.complementary {1, 2, 3, 7} {0, 4, 8} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 4, 8} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a25 a113

theorem c13993 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 5, 8} → T {4, 6, 9} → False := by
  intro a208 a29 a107
  have hc := h.complementary {1, 2, 3, 7} {0, 5, 8} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a107

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases045
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases045.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c13996 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 6, 8} → ¬ T {4, 5, 9} → False := by
  intro a208 n32 n104
  have hc := h.complementary {1, 2, 3, 7} {0, 6, 8} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 6, 8} = {4, 5, 9} := by decide
  rw [he] at hc
  exact n32 (hc.mpr n104)

theorem c13998 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 6, 9} → ¬ T {4, 5, 8} → False := by
  intro a208 n33 n103
  have hc := h.complementary {1, 2, 3, 7} {0, 6, 9} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 6, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n33 (hc.mpr n103)

theorem c14001 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 8, 9} → T {4, 5, 6} → False := by
  intro a208 a36 a101
  have hc := h.complementary {1, 2, 3, 7} {0, 8, 9} a208 (by decide) (by decide)
  have he : ( {1, 2, 3, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a36 a101

theorem c14027 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 4, 8} → T {0, 5, 8} → T {0, 6, 8} → False := by
  intro a208 a25 a29 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {0, 8} {4, 5, 6} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c14039 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 4, 9} → T {0, 6, 9} → T {0, 8, 9} → False := by
  intro a208 a26 a33 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {0, 9} {4, 6, 8} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c14052 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 9} → False := by
  intro a208 n23 n101 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 7} {4, 6} {0, 5, 9} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c14062 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 4, 8} → ¬ T {4, 6, 8} → ¬ T {4, 8, 9} → False := by
  intro a208 n25 n106 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 7} {4, 8} {0, 6, 9} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n25 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 8} = {0, 4, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 8} = {4, 6, 8} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) ht)

theorem c14078 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 5, 6} → ¬ T {5, 6, 8} → ¬ T {5, 6, 9} → False := by
  intro a208 n27 n112 n113
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 7} {5, 6} {0, 8, 9} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) ht)

theorem c14082 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a208 n29 n103 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 7} {5, 8} {0, 4, 6} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c14083 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a208 a29 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {5, 8} {0, 4, 6} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c14086 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a208 n29 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 7} {5, 8} {0, 6, 9} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c14087 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a208 a29 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {5, 8} {0, 6, 9} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c14095 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 5, 9} → T {5, 6, 9} → T {5, 8, 9} → False := by
  intro a208 a30 a113 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {5, 9} {0, 6, 8} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 9} = {5, 8, 9} by decide)) a116)

theorem c14107 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 6, 9} → T {4, 6, 9} → T {5, 6, 9} → False := by
  intro a208 a33 a107 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {6, 9} {0, 4, 5} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) a113)

theorem c14109 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 6, 9} → T {4, 6, 9} → T {6, 8, 9} → False := by
  intro a208 a33 a107 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {6, 9} {0, 4, 8} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) a33)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 9} = {6, 8, 9} by decide)) a119)

theorem c14119 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → T {0, 8, 9} → T {5, 8, 9} → T {6, 8, 9} → False := by
  intro a208 a36 a116 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 7} {8, 9} {0, 5, 6} a208 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)

theorem c14122 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 4, 5} → ¬ T {6, 7, 9} → False := by
  intro a209 n22 n118
  have hc := h.complementary {1, 2, 3, 8} {0, 4, 5} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 4, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n118)

theorem c14123 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 4, 5} → T {6, 7, 9} → False := by
  intro a209 a22 a118
  have hc := h.complementary {1, 2, 3, 8} {0, 4, 5} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 4, 5} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a22 a118

theorem c14125 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 4, 6} → T {5, 7, 9} → False := by
  intro a209 a23 a115
  have hc := h.complementary {1, 2, 3, 8} {0, 4, 6} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a115

theorem c14127 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 4, 7} → T {5, 6, 9} → False := by
  intro a209 a24 a113
  have hc := h.complementary {1, 2, 3, 8} {0, 4, 7} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a113

theorem c14130 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 5, 6} → ¬ T {4, 7, 9} → False := by
  intro a209 n27 n109
  have hc := h.complementary {1, 2, 3, 8} {0, 5, 6} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 5, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n27 (hc.mpr n109)

theorem c14131 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 5, 6} → T {4, 7, 9} → False := by
  intro a209 a27 a109
  have hc := h.complementary {1, 2, 3, 8} {0, 5, 6} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 5, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a27 a109

theorem c14134 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 5, 9} → ¬ T {4, 6, 7} → False := by
  intro a209 n30 n105
  have hc := h.complementary {1, 2, 3, 8} {0, 5, 9} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 5, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n30 (hc.mpr n105)

theorem c14139 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 6, 9} → T {4, 5, 7} → False := by
  intro a209 a33 a102
  have hc := h.complementary {1, 2, 3, 8} {0, 6, 9} a209 (by decide) (by decide)
  have he : ( {1, 2, 3, 8} : Finset Labels)ᶜ \ {0, 6, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a33 a102

theorem c14159 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 4, 6} → T {0, 5, 6} → T {0, 6, 7} → False := by
  intro a209 a23 a27 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 8} {0, 6} {4, 5, 7} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) a31)

theorem c14184 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 4, 5} → ¬ T {4, 5, 6} → ¬ T {4, 5, 9} → False := by
  intro a209 n22 n101 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 8} {4, 5} {0, 6, 9} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c14192 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 9} → False := by
  intro a209 n23 n101 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 8} {4, 6} {0, 5, 9} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c14194 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a209 n23 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 8} {4, 6} {0, 7, 9} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c14202 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {0, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a209 n24 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 8} {4, 7} {0, 6, 9} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c14203 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a209 a24 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 8} {4, 7} {0, 6, 9} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c14211 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 4, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a209 a26 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 8} {4, 9} {0, 6, 7} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c14257 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → T {0, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a209 a35 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 8} {7, 9} {0, 4, 6} a209 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c14262 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 5} → ¬ T {6, 7, 8} → False := by
  intro a210 n22 n117
  have hc := h.complementary {1, 2, 3, 9} {0, 4, 5} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n117)

theorem c14264 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 6} → ¬ T {5, 7, 8} → False := by
  intro a210 n23 n114
  have hc := h.complementary {1, 2, 3, 9} {0, 4, 6} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n114)

theorem c14265 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 6} → T {5, 7, 8} → False := by
  intro a210 a23 a114
  have hc := h.complementary {1, 2, 3, 9} {0, 4, 6} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a23 a114

theorem c14266 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 7} → ¬ T {5, 6, 8} → False := by
  intro a210 n24 n112
  have hc := h.complementary {1, 2, 3, 9} {0, 4, 7} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n112)

theorem c14267 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 7} → T {5, 6, 8} → False := by
  intro a210 a24 a112
  have hc := h.complementary {1, 2, 3, 9} {0, 4, 7} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a24 a112

theorem c14271 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 5, 6} → T {4, 7, 8} → False := by
  intro a210 a27 a108
  have hc := h.complementary {1, 2, 3, 9} {0, 5, 6} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a27 a108

theorem c14274 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 5, 8} → ¬ T {4, 6, 7} → False := by
  intro a210 n29 n105
  have hc := h.complementary {1, 2, 3, 9} {0, 5, 8} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n105)

theorem c14275 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 5, 8} → T {4, 6, 7} → False := by
  intro a210 a29 a105
  have hc := h.complementary {1, 2, 3, 9} {0, 5, 8} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a105

theorem c14276 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 6, 7} → ¬ T {4, 5, 8} → False := by
  intro a210 n31 n103
  have hc := h.complementary {1, 2, 3, 9} {0, 6, 7} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n103)

theorem c14277 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 6, 7} → T {4, 5, 8} → False := by
  intro a210 a31 a103
  have hc := h.complementary {1, 2, 3, 9} {0, 6, 7} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a31 a103

theorem c14279 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 6, 8} → T {4, 5, 7} → False := by
  intro a210 a32 a102
  have hc := h.complementary {1, 2, 3, 9} {0, 6, 8} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 6, 8} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a32 a102

theorem c14280 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 7, 8} → ¬ T {4, 5, 6} → False := by
  intro a210 n34 n101
  have hc := h.complementary {1, 2, 3, 9} {0, 7, 8} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 7, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n34 (hc.mpr n101)

theorem c14281 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 7, 8} → T {4, 5, 6} → False := by
  intro a210 a34 a101
  have hc := h.complementary {1, 2, 3, 9} {0, 7, 8} a210 (by decide) (by decide)
  have he : ( {1, 2, 3, 9} : Finset Labels)ᶜ \ {0, 7, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a34 a101

theorem c14283 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 5} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a210 a22 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {0, 4} {5, 6, 7} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 4} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c14289 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 6} → T {0, 4, 7} → T {0, 4, 8} → False := by
  intro a210 a23 a24 a25
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {0, 4} {6, 7, 8} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 4} = {0, 4, 8} by decide)) a25)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases046
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases046.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c14299 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 6} → T {0, 5, 6} → T {0, 6, 7} → False := by
  intro a210 a23 a27 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {0, 6} {4, 5, 7} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) a31)

theorem c14315 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 8} → T {0, 5, 8} → T {0, 6, 8} → False := by
  intro a210 a25 a29 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {0, 8} {4, 5, 6} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c14330 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → False := by
  intro a210 n23 n101 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 9} {4, 6} {0, 5, 7} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c14331 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a210 a23 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {4, 6} {0, 5, 7} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c14332 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 8} → False := by
  intro a210 n23 n101 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 9} {4, 6} {0, 5, 8} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) ht)

theorem c14338 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 7} → ¬ T {4, 5, 7} → ¬ T {4, 6, 7} → False := by
  intro a210 n24 n102 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 9} {4, 7} {0, 5, 6} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c14339 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 7} → T {4, 5, 7} → T {4, 6, 7} → False := by
  intro a210 a24 a102 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {4, 7} {0, 5, 6} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c14342 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 8} → False := by
  intro a210 n24 n105 n108
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 9} {4, 7} {0, 6, 8} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)

theorem c14343 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 4, 7} → T {4, 6, 7} → T {4, 7, 8} → False := by
  intro a210 a24 a105 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {4, 7} {0, 6, 8} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)

theorem c14370 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a210 n29 n103 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 9} {5, 8} {0, 4, 6} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c14373 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → T {0, 5, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  intro a210 a29 a103 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 3, 9} {5, 8} {0, 4, 7} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c14374 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a210 n29 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 3, 9} {5, 8} {0, 6, 7} a210 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c14404 (h : TenSystem T Q) :
    Q {1, 2, 4, 5} → ¬ T {0, 3, 7} → ¬ T {6, 8, 9} → False := by
  intro a211 n19 n119
  have hc := h.complementary {1, 2, 4, 5} {0, 3, 7} a211 (by decide) (by decide)
  have he : ( {1, 2, 4, 5} : Finset Labels)ᶜ \ {0, 3, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n119)

theorem c14497 (h : TenSystem T Q) :
    Q {1, 2, 4, 5} → T {0, 6, 7} → T {3, 6, 7} → T {6, 7, 9} → False := by
  intro a211 a31 a95 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 5} {6, 7} {0, 3, 9} a211 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c14544 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → ¬ T {0, 3, 7} → ¬ T {5, 8, 9} → False := by
  intro a212 n19 n116
  have hc := h.complementary {1, 2, 4, 6} {0, 3, 7} a212 (by decide) (by decide)
  have he : ( {1, 2, 4, 6} : Finset Labels)ᶜ \ {0, 3, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n116)

theorem c14549 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → T {0, 3, 9} → T {5, 7, 8} → False := by
  intro a212 a21 a114
  have hc := h.complementary {1, 2, 4, 6} {0, 3, 9} a212 (by decide) (by decide)
  have he : ( {1, 2, 4, 6} : Finset Labels)ᶜ \ {0, 3, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a21 a114

theorem c14597 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → T {0, 3, 9} → T {0, 5, 9} → T {0, 8, 9} → False := by
  intro a212 a21 a30 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 6} {0, 9} {3, 5, 8} a212 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) a30)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c14645 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → T {0, 5, 8} → T {3, 5, 8} → T {5, 8, 9} → False := by
  intro a212 a29 a93 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 6} {5, 8} {0, 3, 9} a212 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c14681 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → T {3, 8, 9} → T {5, 8, 9} → T {7, 8, 9} → False := by
  intro a212 a100 a116 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 6} {8, 9} {3, 5, 7} a212 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c14685 (h : TenSystem T Q) :
    Q {1, 2, 4, 7} → T {0, 3, 6} → T {5, 8, 9} → False := by
  intro a213 a18 a116
  have hc := h.complementary {1, 2, 4, 7} {0, 3, 6} a213 (by decide) (by decide)
  have he : ( {1, 2, 4, 7} : Finset Labels)ᶜ \ {0, 3, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a18 a116

theorem c14689 (h : TenSystem T Q) :
    Q {1, 2, 4, 7} → T {0, 3, 9} → T {5, 6, 8} → False := by
  intro a213 a21 a112
  have hc := h.complementary {1, 2, 4, 7} {0, 3, 9} a213 (by decide) (by decide)
  have he : ( {1, 2, 4, 7} : Finset Labels)ᶜ \ {0, 3, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a21 a112

theorem c14786 (h : TenSystem T Q) :
    Q {1, 2, 4, 7} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 8, 9} → False := by
  intro a213 n29 n112 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 4, 7} {5, 8} {0, 6, 9} a213 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c14804 (h : TenSystem T Q) :
    Q {1, 2, 4, 7} → ¬ T {3, 6, 8} → ¬ T {5, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a213 n96 n112 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 4, 7} {6, 8} {3, 5, 9} a213 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 8} = {5, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c14826 (h : TenSystem T Q) :
    Q {1, 2, 4, 8} → ¬ T {0, 3, 7} → ¬ T {5, 6, 9} → False := by
  intro a214 n19 n113
  have hc := h.complementary {1, 2, 4, 8} {0, 3, 7} a214 (by decide) (by decide)
  have he : ( {1, 2, 4, 8} : Finset Labels)ᶜ \ {0, 3, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n113)

theorem c14828 (h : TenSystem T Q) :
    Q {1, 2, 4, 8} → ¬ T {0, 3, 9} → ¬ T {5, 6, 7} → False := by
  intro a214 n21 n111
  have hc := h.complementary {1, 2, 4, 8} {0, 3, 9} a214 (by decide) (by decide)
  have he : ( {1, 2, 4, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n111)

theorem c14937 (h : TenSystem T Q) :
    Q {1, 2, 4, 8} → T {3, 5, 9} → T {5, 6, 9} → T {5, 7, 9} → False := by
  intro a214 a94 a113 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 8} {5, 9} {3, 6, 7} a214 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)

theorem c14941 (h : TenSystem T Q) :
    Q {1, 2, 4, 8} → T {0, 6, 7} → T {3, 6, 7} → T {6, 7, 9} → False := by
  intro a214 a31 a95 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 8} {6, 7} {0, 3, 9} a214 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c14945 (h : TenSystem T Q) :
    Q {1, 2, 4, 8} → T {3, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a214 a95 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 8} {6, 7} {3, 5, 9} a214 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c14966 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → ¬ T {0, 3, 7} → ¬ T {5, 6, 8} → False := by
  intro a215 n19 n112
  have hc := h.complementary {1, 2, 4, 9} {0, 3, 7} a215 (by decide) (by decide)
  have he : ( {1, 2, 4, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n112)

theorem c14967 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → T {0, 3, 7} → T {5, 6, 8} → False := by
  intro a215 a19 a112
  have hc := h.complementary {1, 2, 4, 9} {0, 3, 7} a215 (by decide) (by decide)
  have he : ( {1, 2, 4, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a19 a112

theorem c14975 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → T {0, 5, 8} → T {3, 6, 7} → False := by
  intro a215 a29 a95
  have hc := h.complementary {1, 2, 4, 9} {0, 5, 8} a215 (by decide) (by decide)
  have he : ( {1, 2, 4, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a95

theorem c14977 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → T {0, 6, 7} → T {3, 5, 8} → False := by
  intro a215 a31 a93
  have hc := h.complementary {1, 2, 4, 9} {0, 6, 7} a215 (by decide) (by decide)
  have he : ( {1, 2, 4, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a31 a93

theorem c15071 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → T {0, 5, 8} → T {3, 5, 8} → T {5, 6, 8} → False := by
  intro a215 a29 a93 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 9} {5, 8} {0, 3, 6} a215 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c15072 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a215 n29 n93 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 4, 9} {5, 8} {0, 3, 7} a215 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c15077 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → T {3, 5, 8} → T {5, 6, 8} → T {5, 7, 8} → False := by
  intro a215 a93 a112 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 4, 9} {5, 8} {3, 6, 7} a215 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c15104 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → ¬ T {0, 3, 7} → ¬ T {4, 8, 9} → False := by
  intro a216 n19 n110
  have hc := h.complementary {1, 2, 5, 6} {0, 3, 7} a216 (by decide) (by decide)
  have he : ( {1, 2, 5, 6} : Finset Labels)ᶜ \ {0, 3, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n110)

theorem c15119 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → T {0, 7, 9} → T {3, 4, 8} → False := by
  intro a216 a35 a89
  have hc := h.complementary {1, 2, 5, 6} {0, 7, 9} a216 (by decide) (by decide)
  have he : ( {1, 2, 5, 6} : Finset Labels)ᶜ \ {0, 7, 9} = {3, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a35 a89

theorem c15155 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → T {0, 3, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a216 a21 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 6} {0, 9} {3, 4, 7} a216 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c15169 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → T {3, 4, 7} → T {3, 4, 8} → T {3, 4, 9} → False := by
  intro a216 a88 a89 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 6} {3, 4} {7, 8, 9} a216 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c15187 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → T {0, 3, 9} → T {3, 4, 9} → T {3, 7, 9} → False := by
  intro a216 a21 a90 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 6} {3, 9} {0, 4, 7} a216 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c15215 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → T {0, 4, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a216 a26 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 6} {4, 9} {0, 7, 8} a216 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c15231 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → T {0, 7, 9} → T {4, 7, 9} → T {7, 8, 9} → False := by
  intro a216 a35 a109 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 5, 6} {7, 9} {0, 4, 8} a216 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) a120)

theorem c15242 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {0, 3, 4} → ¬ T {6, 8, 9} → False := by
  intro a217 n16 n119
  have hc := h.complementary {1, 2, 5, 7} {0, 3, 4} a217 (by decide) (by decide)
  have he : ( {1, 2, 5, 7} : Finset Labels)ᶜ \ {0, 3, 4} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n16 (hc.mpr n119)

theorem c15246 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {0, 3, 8} → ¬ T {4, 6, 9} → False := by
  intro a217 n20 n107
  have hc := h.complementary {1, 2, 5, 7} {0, 3, 8} a217 (by decide) (by decide)
  have he : ( {1, 2, 5, 7} : Finset Labels)ᶜ \ {0, 3, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n107)

theorem c15250 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {0, 4, 6} → ¬ T {3, 8, 9} → False := by
  intro a217 n23 n100
  have hc := h.complementary {1, 2, 5, 7} {0, 4, 6} a217 (by decide) (by decide)
  have he : ( {1, 2, 5, 7} : Finset Labels)ᶜ \ {0, 4, 6} = {3, 8, 9} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n100)

theorem c15257 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → T {0, 6, 8} → T {3, 4, 9} → False := by
  intro a217 a32 a90
  have hc := h.complementary {1, 2, 5, 7} {0, 6, 8} a217 (by decide) (by decide)
  have he : ( {1, 2, 5, 7} : Finset Labels)ᶜ \ {0, 6, 8} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a32 a90

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

