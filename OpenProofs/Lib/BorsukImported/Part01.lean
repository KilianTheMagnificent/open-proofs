import Mathlib

/-!
Proof sources adapted from openai/math, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, under Apache 2.0.
Individual source links and notices are retained below.

The original files are grouped in dependency order, with a section around each
file to preserve command scope. Local aliases are expanded, conditional lemma
names are updated, and the signed-vertex equivalence has a distinct name.
The sphere rotation homeomorphism is constructed directly.
-/

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.TenLabels.Labels
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/TenLabels/Labels.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction

abbrev Labels := Fin 10
abbrev Family := Finset Labels → Prop

attribute [local instance] Classical.propDecidable

structure TenSystem (T Q : Family) : Prop where
  tetra_card : ∀ S, Q S → S.card = 4
  down : ∀ S U, Q S → U ⊆ S → U.card = 3 → T U
  pure : ∀ U, T U → ∃ S, Q S ∧ U ⊆ S
  no_boundary : ∀ S U, Q S → U ⊆ S → U.card = 3 →
    ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S
  complementary : ∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
    (T U ↔ ¬ T (Sᶜ \ U))
  pair_count : ∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
    ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2

variable {T Q : Family}

lemma filter_card_eq_two_three_pos {s r : Finset Labels} {p : Labels → Prop}
    [DecidablePred p] (hs : s.card = 4) (hr : r.card = 3) (hrs : r ⊆ s)
    (hp : (s.filter p).card = 2) : ∃ x ∈ r, p x := by
  by_contra hn
  have hsub : s.filter p ⊆ s \ r := by
    intro x hx
    obtain ⟨hxs, hpx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxs, ?_⟩
    intro hxr
    exact hn ⟨x, hxr, hpx⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hrs, hs, hr, hp] at hc
  norm_num at hc

lemma filter_card_eq_two_three_neg {s r : Finset Labels} {p : Labels → Prop}
    [DecidablePred p] (hr : r.card = 3) (hrs : r ⊆ s)
    (hp : (s.filter p).card = 2) : ∃ x ∈ r, ¬ p x := by
  by_contra hn
  have hsub : r ⊆ s.filter p := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨hrs hx, ?_⟩
    by_contra hnp
    exact hn ⟨x, hx, hnp⟩
  have hc := Finset.card_le_card hsub
  rw [hr, hp] at hc
  norm_num at hc

lemma three_pos (h : TenSystem T Q) (S P R : Finset Labels)
    (hS : Q S) (hP : P ⊆ Sᶜ) (hcP : P.card = 2)
    (hR : R ⊆ Sᶜ \ P) (hcR : R.card = 3) :
    ∃ w ∈ R, T (insert w P) := by
  classical
  apply filter_card_eq_two_three_pos (s := Sᶜ \ P) (r := R) ?_ hcR hR
    (h.pair_count S P hS hP hcP)
  rw [Finset.card_sdiff_of_subset hP, Finset.card_compl, h.tetra_card S hS, hcP]
  decide

lemma three_neg (h : TenSystem T Q) (S P R : Finset Labels)
    (hS : Q S) (hP : P ⊆ Sᶜ) (hcP : P.card = 2)
    (hR : R ⊆ Sᶜ \ P) (hcR : R.card = 3) :
    ∃ w ∈ R, ¬ T (insert w P) := by
  classical
  exact filter_card_eq_two_three_neg hcR hR (h.pair_count S P hS hP hcP)

lemma tetra_extension {S U : Finset Labels} (hU : U ⊆ S)
    (hcS : S.card = 4) (hcU : U.card = 3) :
    ∃ v, v ∉ U ∧ S = insert v U := by
  have hcard : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hU, hcS, hcU]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hm : v ∈ S \ U := by rw [hv]; simp
  refine ⟨v, (Finset.mem_sdiff.mp hm).2, ?_⟩
  have he := Finset.sdiff_union_of_subset hU
  rw [hv] at he
  simpa using he.symm

@[simp] lemma map_compl (e : Equiv.Perm Labels) (S : Finset Labels) :
    Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext x
  simp

@[simp] lemma map_symm_map (e : Equiv.Perm Labels) (S : Finset Labels) :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  ext x
  simp

@[simp] lemma symm_map_map (e : Equiv.Perm Labels) (S : Finset Labels) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext x
  simp

lemma TenSystem.relabel (h : TenSystem T Q) (e : Equiv.Perm Labels) :
    TenSystem (fun U => T (U.map e.toEmbedding))
      (fun S => Q (S.map e.toEmbedding)) := by
  constructor
  · intro S hS
    simpa using h.tetra_card _ hS
  · intro S U hS hUS hcU
    exact h.down _ _ hS (Finset.map_subset_map.mpr hUS) (by simpa using hcU)
  · intro U hU
    obtain ⟨S, hS, hUS⟩ := h.pure _ hU
    refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
    · simpa using hS
    · have hh := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hUS
      simpa using hh
  · intro S U hS hUS hcU
    obtain ⟨S', hS', hUS', hne⟩ := h.no_boundary _ _ hS
      (Finset.map_subset_map.mpr hUS) (by simpa using hcU)
    refine ⟨S'.map e.symm.toEmbedding, ?_, ?_, ?_⟩
    · simpa using hS'
    · have hh := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hUS'
      simpa using hh
    · intro he
      have hh := congrArg (Finset.map e.toEmbedding) he
      exact hne (by simpa using hh)
  · intro S U hS hUS hcU
    have hh := h.complementary _ _ hS
      (show U.map e.toEmbedding ⊆ (S.map e.toEmbedding)ᶜ by
        rw [← map_compl]
        exact Finset.map_subset_map.mpr hUS)
      (by simpa using hcU)
    simpa [Finset.map_sdiff] using hh
  · intro S P hS hPS hcP
    have hh := h.pair_count _ _ hS
      (show P.map e.toEmbedding ⊆ (S.map e.toEmbedding)ᶜ by
        rw [← map_compl]
        exact Finset.map_subset_map.mpr hPS)
      (by simpa using hcP)
    rw [← map_compl, ← Finset.map_sdiff, Finset.filter_map, Finset.card_map] at hh
    simpa only [Function.comp_apply, Finset.map_insert] using hh

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases013
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases013.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1117 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ T {2, 4, 9} → False := by
  intro a265 n75
  exact n75 (h.down {2, 3, 4, 9} {2, 4, 9} a265 (by decide) (by decide))

theorem c1121 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ T {2, 4, 9} → False := by
  intro a282 n75
  exact n75 (h.down {2, 4, 6, 9} {2, 4, 9} a282 (by decide) (by decide))

theorem c1123 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {2, 4, 9} → False := by
  intro a284 n75
  exact n75 (h.down {2, 4, 7, 9} {2, 4, 9} a284 (by decide) (by decide))

theorem c1127 (h : TenSystem T Q) :
    T {2, 5, 6} → ¬ Q {0, 2, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {2, 5, 6, 7} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 5, 6, 9} → False := by
  intro a76 n160 n216 n266 n276 n286 n287 n288
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 5, 6} a76
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n160 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 6} = {0, 2, 5, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n266 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact n276 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n286 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 6} = {2, 5, 6, 7} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 5, 6} = {2, 5, 6, 8} by decide)) hS)
  · exact n288 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 5, 6} = {2, 5, 6, 9} by decide)) hS)

theorem c1128 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → ¬ T {2, 5, 6} → False := by
  intro a160 n76
  exact n76 (h.down {0, 2, 5, 6} {2, 5, 6} a160 (by decide) (by decide))

theorem c1134 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {2, 5, 6} → False := by
  intro a276 n76
  exact n76 (h.down {2, 4, 5, 6} {2, 5, 6} a276 (by decide) (by decide))

theorem c1136 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → ¬ T {2, 5, 6} → False := by
  intro a286 n76
  exact n76 (h.down {2, 5, 6, 7} {2, 5, 6} a286 (by decide) (by decide))

theorem c1139 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ Q {0, 2, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {2, 5, 6, 7} → ¬ Q {2, 5, 6, 9} → False := by
  intro a287 n160 n216 n266 n276 n286 n288
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 6, 8} {2, 5, 6} a287 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n160 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 6} = {0, 2, 5, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n266 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact n276 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n286 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 6} = {2, 5, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n288 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 5, 6} = {2, 5, 6, 9} by decide)) hS)

theorem c1141 (h : TenSystem T Q) :
    Q {2, 5, 6, 9} → ¬ Q {0, 2, 5, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {2, 4, 5, 6} → ¬ Q {2, 5, 6, 7} → ¬ Q {2, 5, 6, 8} → False := by
  intro a288 n160 n216 n266 n276 n286 n287
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 6, 9} {2, 5, 6} a288 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n160 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 6} = {0, 2, 5, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n266 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact n276 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 6} = {2, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n286 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 6} = {2, 5, 6, 7} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 5, 6} = {2, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c1157 (h : TenSystem T Q) :
    T {2, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {2, 5, 8, 9} → False := by
  intro a78 n162 n218 n268 n278 n287 n289 n291
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 5, 8} a78
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n162 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n268 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact n278 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n287 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact n289 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n291 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 5, 8} = {2, 5, 8, 9} by decide)) hS)

theorem c1158 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {2, 5, 8} → False := by
  intro a162 n78
  exact n78 (h.down {0, 2, 5, 8} {2, 5, 8} a162 (by decide) (by decide))

theorem c1162 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ T {2, 5, 8} → False := by
  intro a268 n78
  exact n78 (h.down {2, 3, 5, 8} {2, 5, 8} a268 (by decide) (by decide))

theorem c1165 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {2, 5, 8, 9} → False := by
  intro a278 n162 n218 n268 n287 n289 n291
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 5, 8} {2, 5, 8} a278 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n162 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n268 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n287 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact n289 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n291 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 5, 8} = {2, 5, 8, 9} by decide)) hS)

theorem c1166 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {2, 5, 8} → False := by
  intro a287 n78
  exact n78 (h.down {2, 5, 6, 8} {2, 5, 8} a287 (by decide) (by decide))

theorem c1167 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {2, 5, 7, 8} → ¬ Q {2, 5, 8, 9} → False := by
  intro a287 n162 n218 n268 n278 n289 n291
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 6, 8} {2, 5, 8} a287 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n162 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n268 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact n278 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n289 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n291 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 5, 8} = {2, 5, 8, 9} by decide)) hS)

theorem c1170 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {2, 5, 8} → False := by
  intro a291 n78
  exact n78 (h.down {2, 5, 8, 9} {2, 5, 8} a291 (by decide) (by decide))

theorem c1171 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ Q {0, 2, 5, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {2, 4, 5, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 5, 7, 8} → False := by
  intro a291 n162 n218 n268 n278 n287 n289
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 8, 9} {2, 5, 8} a291 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n162 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n268 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact n278 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 8} = {2, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n287 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact n289 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 8} = {2, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c1172 (h : TenSystem T Q) :
    T {2, 5, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {2, 5, 8, 9} → False := by
  intro a79 n163 n219 n269 n279 n288 n290 n291
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 5, 9} a79
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n163 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n269 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n279 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n288 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact n290 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 9} = {2, 5, 7, 9} by decide)) hS)
  · exact n291 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 5, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1176 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {2, 5, 8, 9} → False := by
  intro a219 n163 n269 n279 n288 n290 n291
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 5, 9} {2, 5, 9} a219 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n163 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n269 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n279 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n288 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact n290 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 9} = {2, 5, 7, 9} by decide)) hS)
  · exact n291 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 5, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1184 (h : TenSystem T Q) :
    Q {2, 5, 7, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {2, 5, 8, 9} → False := by
  intro a290 n163 n219 n269 n279 n288 n291
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 7, 9} {2, 5, 9} a290 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n163 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n269 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n279 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n288 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n291 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 5, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1185 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {2, 5, 9} → False := by
  intro a291 n79
  exact n79 (h.down {2, 5, 8, 9} {2, 5, 9} a291 (by decide) (by decide))

theorem c1186 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {2, 4, 5, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {2, 5, 7, 9} → False := by
  intro a291 n163 n219 n269 n279 n288 n290
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 5, 8, 9} {2, 5, 9} a291 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n163 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 5, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 5, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n269 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact n279 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 5, 9} = {2, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n288 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 5, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact n290 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 5, 9} = {2, 5, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c1187 (h : TenSystem T Q) :
    T {2, 6, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {2, 5, 6, 7} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 6, 7, 9} → False := by
  intro a80 n164 n220 n270 n280 n286 n292 n293
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 6, 7} a80
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n164 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 6, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact n220 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 6, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n270 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 6, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact n286 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 6, 7} = {2, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n292 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 6, 7} = {2, 6, 7, 8} by decide)) hS)
  · exact n293 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 6, 7} = {2, 6, 7, 9} by decide)) hS)

theorem c1196 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → ¬ T {2, 6, 7} → False := by
  intro a286 n80
  exact n80 (h.down {2, 5, 6, 7} {2, 6, 7} a286 (by decide) (by decide))

theorem c1201 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → ¬ Q {0, 2, 6, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {2, 5, 6, 7} → ¬ Q {2, 6, 7, 8} → False := by
  intro a293 n164 n220 n270 n280 n286 n292
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 6, 7, 9} {2, 6, 7} a293 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n164 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 6, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact n220 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 6, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n270 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 6, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact n286 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 6, 7} = {2, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n292 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 6, 7} = {2, 6, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c1202 (h : TenSystem T Q) :
    T {2, 6, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 6, 8, 9} → False := by
  intro a81 n165 n221 n271 n281 n287 n292 n294
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 6, 8} a81
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n165 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 6, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 6, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n271 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 6, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n292 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 6, 8} = {2, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n294 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 6, 8} = {2, 6, 8, 9} by decide)) hS)

theorem c1209 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {2, 6, 8} → False := by
  intro a281 n81
  exact n81 (h.down {2, 4, 6, 8} {2, 6, 8} a281 (by decide) (by decide))

theorem c1210 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 6, 7, 8} → ¬ Q {2, 6, 8, 9} → False := by
  intro a281 n165 n221 n271 n287 n292 n294
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 6, 8} {2, 6, 8} a281 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n165 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 6, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 6, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n271 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n287 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n292 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 6, 8} = {2, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n294 (Eq.mp (congrArg Q (show insert (9 : Labels) {2, 6, 8} = {2, 6, 8, 9} by decide)) hS)

theorem c1216 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → ¬ Q {0, 2, 6, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {2, 5, 6, 8} → ¬ Q {2, 6, 7, 8} → False := by
  intro a294 n165 n221 n271 n281 n287 n292
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 6, 8, 9} {2, 6, 8} a294 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n165 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 6, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 6, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n271 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 6, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n287 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 6, 8} = {2, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n292 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 6, 8} = {2, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c1217 (h : TenSystem T Q) :
    T {2, 6, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {2, 5, 6, 9} → ¬ Q {2, 6, 7, 9} → ¬ Q {2, 6, 8, 9} → False := by
  intro a82 n166 n222 n272 n282 n288 n293 n294
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 6, 9} a82
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n166 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 6, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 6, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n272 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 6, 9} = {2, 4, 6, 9} by decide)) hS)
  · exact n288 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 6, 9} = {2, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n293 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 6, 9} = {2, 6, 7, 9} by decide)) hS)
  · exact n294 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 6, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1218 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {2, 6, 9} → False := by
  intro a166 n82
  exact n82 (h.down {0, 2, 6, 9} {2, 6, 9} a166 (by decide) (by decide))

theorem c1222 (h : TenSystem T Q) :
    Q {2, 3, 6, 9} → ¬ T {2, 6, 9} → False := by
  intro a272 n82
  exact n82 (h.down {2, 3, 6, 9} {2, 6, 9} a272 (by decide) (by decide))

theorem c1230 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → ¬ T {2, 6, 9} → False := by
  intro a294 n82
  exact n82 (h.down {2, 6, 8, 9} {2, 6, 9} a294 (by decide) (by decide))

theorem c1247 (h : TenSystem T Q) :
    T {2, 7, 9} → ¬ Q {0, 2, 7, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {2, 5, 7, 9} → ¬ Q {2, 6, 7, 9} → ¬ Q {2, 7, 8, 9} → False := by
  intro a84 n168 n224 n274 n284 n290 n293 n295
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 7, 9} a84
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n168 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 7, 9} = {0, 2, 7, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 7, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n274 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 7, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 7, 9} = {2, 4, 7, 9} by decide)) hS)
  · exact n290 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 7, 9} = {2, 5, 7, 9} by decide)) hS)
  · exact n293 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 7, 9} = {2, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n295 (Eq.mp (congrArg Q (show insert (8 : Labels) {2, 7, 9} = {2, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1248 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → ¬ T {2, 7, 9} → False := by
  intro a168 n84
  exact n84 (h.down {0, 2, 7, 9} {2, 7, 9} a168 (by decide) (by decide))

theorem c1252 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ T {2, 7, 9} → False := by
  intro a274 n84
  exact n84 (h.down {2, 3, 7, 9} {2, 7, 9} a274 (by decide) (by decide))

theorem c1254 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {2, 7, 9} → False := by
  intro a284 n84
  exact n84 (h.down {2, 4, 7, 9} {2, 7, 9} a284 (by decide) (by decide))

theorem c1258 (h : TenSystem T Q) :
    Q {2, 6, 7, 9} → ¬ T {2, 7, 9} → False := by
  intro a293 n84
  exact n84 (h.down {2, 6, 7, 9} {2, 7, 9} a293 (by decide) (by decide))

theorem c1262 (h : TenSystem T Q) :
    T {2, 8, 9} → ¬ Q {0, 2, 8, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {2, 4, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {2, 7, 8, 9} → False := by
  intro a85 n169 n225 n275 n285 n291 n294 n295
  obtain ⟨S, hS, hUS⟩ := h.pure {2, 8, 9} a85
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n169 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 8, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 8, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n275 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact n285 (Eq.mp (congrArg Q (show insert (4 : Labels) {2, 8, 9} = {2, 4, 8, 9} by decide)) hS)
  · exact n291 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 8, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact n294 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 8, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact n295 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 8, 9} = {2, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases039
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases039.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c11347 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {1, 2, 8} → T {1, 2, 9} → False := by
  intro a189 a37 a42 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {1, 2} {3, 8, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c11353 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a189 a37 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {1, 3} {2, 5, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11355 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a189 a37 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {1, 3} {2, 8, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11374 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 2, 9} → ¬ T {1, 3, 9} → ¬ T {1, 5, 9} → False := by
  intro a189 n43 n49 n58
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 7} {1, 9} {2, 3, 5} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n58 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) ht)

theorem c11376 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 2, 9} → ¬ T {1, 3, 9} → ¬ T {1, 8, 9} → False := by
  intro a189 n43 n49 n64
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 7} {1, 9} {2, 3, 8} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n64 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) ht)

theorem c11379 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a189 a43 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {1, 9} {2, 5, 8} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c11385 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {2, 3, 5} → T {2, 3, 9} → False := by
  intro a189 a37 a66 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {2, 3} {1, 5, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 3} = {2, 3, 5} by decide)) a66)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c11387 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 2, 3} → T {2, 3, 8} → T {2, 3, 9} → False := by
  intro a189 a37 a69 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {2, 3} {1, 8, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 3} = {2, 3, 8} by decide)) a69)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c11414 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 3, 5} → ¬ T {2, 3, 5} → ¬ T {3, 5, 8} → False := by
  intro a189 n45 n66 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 7} {3, 5} {1, 2, 8} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n45 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 5} = {1, 3, 5} by decide)) ht)
  · exact n66 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 5} = {2, 3, 5} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) ht)

theorem c11430 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 5, 9} → False := by
  intro a189 n49 n70 n94
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 7} {3, 9} {1, 2, 5} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n94 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) ht)

theorem c11432 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 8, 9} → False := by
  intro a189 n49 n70 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 7} {3, 9} {1, 2, 8} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c11439 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → T {1, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a189 a57 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 7} {5, 8} {1, 2, 3} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c11442 (h : TenSystem T Q) :
    Q {0, 4, 6, 7} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a189 n57 n93 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 7} {5, 8} {1, 3, 9} a189 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c11463 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 3} → T {5, 7, 9} → False := by
  intro a190 a37 a115
  have hc := h.complementary {0, 4, 6, 8} {1, 2, 3} a190 (by decide) (by decide)
  have he : ( {0, 4, 6, 8} : Finset Labels)ᶜ \ {1, 2, 3} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a115

theorem c11465 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 5} → T {3, 7, 9} → False := by
  intro a190 a39 a99
  have hc := h.complementary {0, 4, 6, 8} {1, 2, 5} a190 (by decide) (by decide)
  have he : ( {0, 4, 6, 8} : Finset Labels)ᶜ \ {1, 2, 5} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a39 a99

theorem c11478 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ T {1, 5, 9} → ¬ T {2, 3, 7} → False := by
  intro a190 n58 n68
  have hc := h.complementary {0, 4, 6, 8} {1, 5, 9} a190 (by decide) (by decide)
  have he : ( {0, 4, 6, 8} : Finset Labels)ᶜ \ {1, 5, 9} = {2, 3, 7} := by decide
  rw [he] at hc
  exact n58 (hc.mpr n68)

theorem c11483 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 3} → T {1, 2, 5} → T {1, 2, 7} → False := by
  intro a190 a37 a39 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 2} {3, 5, 7} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c11485 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 3} → T {1, 2, 5} → T {1, 2, 9} → False := by
  intro a190 a37 a39 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 2} {3, 5, 9} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c11487 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 3} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a190 a37 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 2} {3, 7, 9} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c11493 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a190 a37 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 3} {2, 5, 9} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11495 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a190 a37 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 3} {2, 7, 9} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11505 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 3, 5} → T {1, 5, 7} → T {1, 5, 9} → False := by
  intro a190 a45 a56 a58
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 5} {3, 7, 9} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 5} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 5} = {1, 5, 9} by decide)) a58)

theorem c11513 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 3, 7} → T {1, 5, 7} → T {1, 7, 9} → False := by
  intro a190 a47 a56 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 7} {3, 5, 9} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 7} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 7} = {1, 7, 9} by decide)) a63)

theorem c11515 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 9} → T {1, 3, 9} → T {1, 5, 9} → False := by
  intro a190 a43 a49 a58
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {1, 9} {2, 3, 5} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)

theorem c11547 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 9} → T {2, 3, 9} → T {2, 5, 9} → False := by
  intro a190 a43 a70 a79
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {2, 9} {1, 3, 5} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)

theorem c11551 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → T {1, 2, 9} → T {2, 5, 9} → T {2, 7, 9} → False := by
  intro a190 a43 a79 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 8} {2, 9} {1, 5, 7} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c11572 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 7, 9} → False := by
  intro a190 n49 n70 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 8} {3, 9} {1, 2, 7} a190 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)

theorem c11606 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → ¬ T {1, 2, 7} → ¬ T {3, 5, 8} → False := by
  intro a191 n41 n93
  have hc := h.complementary {0, 4, 6, 9} {1, 2, 7} a191 (by decide) (by decide)
  have he : ( {0, 4, 6, 9} : Finset Labels)ᶜ \ {1, 2, 7} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n93)

theorem c11613 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → T {1, 3, 7} → T {2, 5, 8} → False := by
  intro a191 a47 a78
  have hc := h.complementary {0, 4, 6, 9} {1, 3, 7} a191 (by decide) (by decide)
  have he : ( {0, 4, 6, 9} : Finset Labels)ᶜ \ {1, 3, 7} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a47 a78

theorem c11618 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → ¬ T {1, 5, 8} → ¬ T {2, 3, 7} → False := by
  intro a191 n57 n68
  have hc := h.complementary {0, 4, 6, 9} {1, 5, 8} a191 (by decide) (by decide)
  have he : ( {0, 4, 6, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 7} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n68)

theorem c11619 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → T {1, 5, 8} → T {2, 3, 7} → False := by
  intro a191 a57 a68
  have hc := h.complementary {0, 4, 6, 9} {1, 5, 8} a191 (by decide) (by decide)
  have he : ( {0, 4, 6, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a57 a68

theorem c11696 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → ¬ T {1, 3, 5} → ¬ T {2, 3, 5} → ¬ T {3, 5, 8} → False := by
  intro a191 n45 n66 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 9} {3, 5} {1, 2, 8} a191 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n45 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 5} = {1, 3, 5} by decide)) ht)
  · exact n66 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 5} = {2, 3, 5} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) ht)

theorem c11722 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → ¬ T {1, 5, 7} → ¬ T {3, 5, 7} → ¬ T {5, 7, 8} → False := by
  intro a191 n56 n92 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 6, 9} {5, 7} {1, 3, 8} a191 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n56 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) ht)
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 7} = {5, 7, 8} by decide)) ht)

theorem c11727 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → T {1, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a191 a57 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 6, 9} {5, 8} {1, 2, 3} a191 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c11743 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 2, 3} → T {5, 6, 9} → False := by
  intro a192 a37 a113
  have hc := h.complementary {0, 4, 7, 8} {1, 2, 3} a192 (by decide) (by decide)
  have he : ( {0, 4, 7, 8} : Finset Labels)ᶜ \ {1, 2, 3} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a113

theorem c11751 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 3, 5} → T {2, 6, 9} → False := by
  intro a192 a45 a82
  have hc := h.complementary {0, 4, 7, 8} {1, 3, 5} a192 (by decide) (by decide)
  have he : ( {0, 4, 7, 8} : Finset Labels)ᶜ \ {1, 3, 5} = {2, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a45 a82

theorem c11754 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → ¬ T {1, 3, 9} → ¬ T {2, 5, 6} → False := by
  intro a192 n49 n76
  have hc := h.complementary {0, 4, 7, 8} {1, 3, 9} a192 (by decide) (by decide)
  have he : ( {0, 4, 7, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 5, 6} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n76)

theorem c11755 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 3, 9} → T {2, 5, 6} → False := by
  intro a192 a49 a76
  have hc := h.complementary {0, 4, 7, 8} {1, 3, 9} a192 (by decide) (by decide)
  have he : ( {0, 4, 7, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {2, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a49 a76

theorem c11767 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 2, 3} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a192 a37 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {1, 2} {3, 6, 9} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c11773 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a192 a37 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {1, 3} {2, 5, 9} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11775 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a192 a37 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {1, 3} {2, 6, 9} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c11807 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 2, 3} → T {2, 3, 6} → T {2, 3, 9} → False := by
  intro a192 a37 a67 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {2, 3} {1, 6, 9} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c11851 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 3, 9} → T {2, 3, 9} → T {3, 5, 9} → False := by
  intro a192 a49 a70 a94
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {3, 9} {1, 2, 5} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) a94)

theorem c11852 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 6, 9} → False := by
  intro a192 n49 n70 n97
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 8} {3, 9} {1, 2, 6} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n97 (Eq.mp (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) ht)

theorem c11859 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 5, 6} → T {2, 5, 6} → T {3, 5, 6} → False := by
  intro a192 a55 a76 a91
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {5, 6} {1, 2, 3} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases002
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases002.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c155 (h : TenSystem T Q) :
    Q {0, 2, 3, 5} → ¬ T {0, 2, 5} → False := by
  intro a150 n11
  exact n11 (h.down {0, 2, 3, 5} {0, 2, 5} a150 (by decide) (by decide))

theorem c157 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → ¬ T {0, 2, 5} → False := by
  intro a155 n11
  exact n11 (h.down {0, 2, 4, 5} {0, 2, 5} a155 (by decide) (by decide))

theorem c160 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → ¬ Q {0, 1, 2, 5} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 5, 9} → False := by
  intro a160 n123 n150 n155 n161 n162 n163
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 5, 6} {0, 2, 5} a160 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n123 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 5} = {0, 1, 2, 5} by decide)) hS)
  · exact hv (by decide)
  · exact n150 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 5} = {0, 2, 3, 5} by decide)) hS)
  · exact n155 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 5} = {0, 2, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n161 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 5} = {0, 2, 5, 7} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 5} = {0, 2, 5, 8} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 5} = {0, 2, 5, 9} by decide)) hS)

theorem c163 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {0, 2, 5} → False := by
  intro a162 n11
  exact n11 (h.down {0, 2, 5, 8} {0, 2, 5} a162 (by decide) (by decide))

theorem c165 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → ¬ T {0, 2, 5} → False := by
  intro a163 n11
  exact n11 (h.down {0, 2, 5, 9} {0, 2, 5} a163 (by decide) (by decide))

theorem c166 (h : TenSystem T Q) :
    Q {0, 2, 5, 9} → ¬ Q {0, 1, 2, 5} → ¬ Q {0, 2, 3, 5} → ¬ Q {0, 2, 4, 5} → ¬ Q {0, 2, 5, 6} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 5, 8} → False := by
  intro a163 n123 n150 n155 n160 n161 n162
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 5, 9} {0, 2, 5} a163 (by decide) (by decide)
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
  · exact hne (by decide)

theorem c170 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ T {0, 2, 6} → False := by
  intro a151 n12
  exact n12 (h.down {0, 2, 3, 6} {0, 2, 6} a151 (by decide) (by decide))

theorem c171 (h : TenSystem T Q) :
    Q {0, 2, 3, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {0, 2, 4, 6} → ¬ Q {0, 2, 5, 6} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 6, 9} → False := by
  intro a151 n124 n156 n160 n164 n165 n166
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 6} {0, 2, 6} a151 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n124 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n156 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 6} = {0, 2, 4, 6} by decide)) hS)
  · exact n160 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 6} = {0, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n164 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 6} = {0, 2, 6, 7} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 6} = {0, 2, 6, 8} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 6} = {0, 2, 6, 9} by decide)) hS)

theorem c172 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {0, 2, 6} → False := by
  intro a156 n12
  exact n12 (h.down {0, 2, 4, 6} {0, 2, 6} a156 (by decide) (by decide))

theorem c174 (h : TenSystem T Q) :
    Q {0, 2, 5, 6} → ¬ T {0, 2, 6} → False := by
  intro a160 n12
  exact n12 (h.down {0, 2, 5, 6} {0, 2, 6} a160 (by decide) (by decide))

theorem c176 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ T {0, 2, 6} → False := by
  intro a164 n12
  exact n12 (h.down {0, 2, 6, 7} {0, 2, 6} a164 (by decide) (by decide))

theorem c178 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → ¬ T {0, 2, 6} → False := by
  intro a165 n12
  exact n12 (h.down {0, 2, 6, 8} {0, 2, 6} a165 (by decide) (by decide))

theorem c180 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {0, 2, 6} → False := by
  intro a166 n12
  exact n12 (h.down {0, 2, 6, 9} {0, 2, 6} a166 (by decide) (by decide))

theorem c182 (h : TenSystem T Q) :
    T {0, 2, 7} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 7, 9} → False := by
  intro a13 n125 n152 n157 n161 n164 n167 n168
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 2, 7} a13
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n125 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n152 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n164 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n167 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 7} = {0, 2, 7, 8} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 7} = {0, 2, 7, 9} by decide)) hS)

theorem c184 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 7, 9} → False := by
  intro a125 n152 n157 n161 n164 n167 n168
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 7} {0, 2, 7} a125 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n152 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n164 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n167 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 7} = {0, 2, 7, 8} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 7} = {0, 2, 7, 9} by decide)) hS)

theorem c185 (h : TenSystem T Q) :
    Q {0, 2, 3, 7} → ¬ T {0, 2, 7} → False := by
  intro a152 n13
  exact n13 (h.down {0, 2, 3, 7} {0, 2, 7} a152 (by decide) (by decide))

theorem c187 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {0, 2, 7} → False := by
  intro a157 n13
  exact n13 (h.down {0, 2, 4, 7} {0, 2, 7} a157 (by decide) (by decide))

theorem c188 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 7, 9} → False := by
  intro a157 n125 n152 n161 n164 n167 n168
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 4, 7} {0, 2, 7} a157 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n125 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n152 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n161 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact n164 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n167 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 7} = {0, 2, 7, 8} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 7} = {0, 2, 7, 9} by decide)) hS)

theorem c189 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → ¬ T {0, 2, 7} → False := by
  intro a161 n13
  exact n13 (h.down {0, 2, 5, 7} {0, 2, 7} a161 (by decide) (by decide))

theorem c190 (h : TenSystem T Q) :
    Q {0, 2, 5, 7} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 6, 7} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 7, 9} → False := by
  intro a161 n125 n152 n157 n164 n167 n168
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 5, 7} {0, 2, 7} a161 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n125 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n152 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n164 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 7} = {0, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n167 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 7} = {0, 2, 7, 8} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 7} = {0, 2, 7, 9} by decide)) hS)

theorem c192 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ Q {0, 1, 2, 7} → ¬ Q {0, 2, 3, 7} → ¬ Q {0, 2, 4, 7} → ¬ Q {0, 2, 5, 7} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 7, 9} → False := by
  intro a164 n125 n152 n157 n161 n167 n168
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 6, 7} {0, 2, 7} a164 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n125 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n152 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 7} = {0, 2, 3, 7} by decide)) hS)
  · exact n157 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 7} = {0, 2, 4, 7} by decide)) hS)
  · exact n161 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 7} = {0, 2, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n167 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 7} = {0, 2, 7, 8} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 7} = {0, 2, 7, 9} by decide)) hS)

theorem c193 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → ¬ T {0, 2, 7} → False := by
  intro a167 n13
  exact n13 (h.down {0, 2, 7, 8} {0, 2, 7} a167 (by decide) (by decide))

theorem c197 (h : TenSystem T Q) :
    T {0, 2, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 8, 9} → False := by
  intro a14 n126 n153 n158 n162 n165 n167 n169
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 2, 8} a14
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n126 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 8} = {0, 2, 8, 9} by decide)) hS)

theorem c199 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 8, 9} → False := by
  intro a126 n153 n158 n162 n165 n167 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 8} {0, 2, 8} a126 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 8} = {0, 2, 8, 9} by decide)) hS)

theorem c200 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {0, 2, 8} → False := by
  intro a153 n14
  exact n14 (h.down {0, 2, 3, 8} {0, 2, 8} a153 (by decide) (by decide))

theorem c202 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → ¬ T {0, 2, 8} → False := by
  intro a158 n14
  exact n14 (h.down {0, 2, 4, 8} {0, 2, 8} a158 (by decide) (by decide))

theorem c203 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 8, 9} → False := by
  intro a158 n126 n153 n162 n165 n167 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 4, 8} {0, 2, 8} a158 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n126 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n162 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 8} = {0, 2, 8, 9} by decide)) hS)

theorem c204 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ T {0, 2, 8} → False := by
  intro a162 n14
  exact n14 (h.down {0, 2, 5, 8} {0, 2, 8} a162 (by decide) (by decide))

theorem c205 (h : TenSystem T Q) :
    Q {0, 2, 5, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 8, 9} → False := by
  intro a162 n126 n153 n158 n165 n167 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 5, 8} {0, 2, 8} a162 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n126 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n165 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 8} = {0, 2, 8, 9} by decide)) hS)

theorem c207 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 7, 8} → ¬ Q {0, 2, 8, 9} → False := by
  intro a165 n126 n153 n158 n162 n167 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 6, 8} {0, 2, 8} a165 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n126 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n167 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 8} = {0, 2, 8, 9} by decide)) hS)

theorem c208 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → ¬ T {0, 2, 8} → False := by
  intro a167 n14
  exact n14 (h.down {0, 2, 7, 8} {0, 2, 8} a167 (by decide) (by decide))

theorem c209 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 8, 9} → False := by
  intro a167 n126 n153 n158 n162 n165 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 7, 8} {0, 2, 8} a167 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n126 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (9 : Labels) {0, 2, 8} = {0, 2, 8, 9} by decide)) hS)

theorem c210 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ T {0, 2, 8} → False := by
  intro a169 n14
  exact n14 (h.down {0, 2, 8, 9} {0, 2, 8} a169 (by decide) (by decide))

theorem c211 (h : TenSystem T Q) :
    Q {0, 2, 8, 9} → ¬ Q {0, 1, 2, 8} → ¬ Q {0, 2, 3, 8} → ¬ Q {0, 2, 4, 8} → ¬ Q {0, 2, 5, 8} → ¬ Q {0, 2, 6, 8} → ¬ Q {0, 2, 7, 8} → False := by
  intro a169 n126 n153 n158 n162 n165 n167
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 8, 9} {0, 2, 8} a169 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n126 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n153 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 8} = {0, 2, 3, 8} by decide)) hS)
  · exact n158 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 8} = {0, 2, 4, 8} by decide)) hS)
  · exact n162 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 8} = {0, 2, 5, 8} by decide)) hS)
  · exact n165 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 8} = {0, 2, 6, 8} by decide)) hS)
  · exact n167 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 8} = {0, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c212 (h : TenSystem T Q) :
    T {0, 2, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → ¬ Q {0, 2, 8, 9} → False := by
  intro a15 n127 n154 n159 n163 n166 n168 n169
  obtain ⟨S, hS, hUS⟩ := h.pure {0, 2, 9} a15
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
  · exact n169 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c213 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {0, 2, 9} → False := by
  intro a127 n15
  exact n15 (h.down {0, 1, 2, 9} {0, 2, 9} a127 (by decide) (by decide))

theorem c214 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → ¬ Q {0, 2, 8, 9} → False := by
  intro a127 n154 n159 n163 n166 n168 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 9} {0, 2, 9} a127 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n154 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n159 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 9} = {0, 2, 4, 9} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 9} = {0, 2, 7, 9} by decide)) hS)
  · exact n169 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c215 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {0, 2, 9} → False := by
  intro a154 n15
  exact n15 (h.down {0, 2, 3, 9} {0, 2, 9} a154 (by decide) (by decide))

theorem c216 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 7, 9} → ¬ Q {0, 2, 8, 9} → False := by
  intro a154 n127 n159 n163 n166 n168 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 3, 9} {0, 2, 9} a154 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n127 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n159 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 9} = {0, 2, 4, 9} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact n168 (Eq.mp (congrArg Q (show insert (7 : Labels) {0, 2, 9} = {0, 2, 7, 9} by decide)) hS)
  · exact n169 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c217 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {0, 2, 9} → False := by
  intro a159 n15
  exact n15 (h.down {0, 2, 4, 9} {0, 2, 9} a159 (by decide) (by decide))

theorem c224 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {0, 2, 3, 9} → ¬ Q {0, 2, 4, 9} → ¬ Q {0, 2, 5, 9} → ¬ Q {0, 2, 6, 9} → ¬ Q {0, 2, 8, 9} → False := by
  intro a168 n127 n154 n159 n163 n166 n169
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 2, 7, 9} {0, 2, 9} a168 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {0, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hv (by decide)
  · exact n127 (Eq.mp (congrArg Q (show insert (1 : Labels) {0, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n154 (Eq.mp (congrArg Q (show insert (3 : Labels) {0, 2, 9} = {0, 2, 3, 9} by decide)) hS)
  · exact n159 (Eq.mp (congrArg Q (show insert (4 : Labels) {0, 2, 9} = {0, 2, 4, 9} by decide)) hS)
  · exact n163 (Eq.mp (congrArg Q (show insert (5 : Labels) {0, 2, 9} = {0, 2, 5, 9} by decide)) hS)
  · exact n166 (Eq.mp (congrArg Q (show insert (6 : Labels) {0, 2, 9} = {0, 2, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n169 (Eq.mp (congrArg Q (show insert (8 : Labels) {0, 2, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases033
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases033.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c7879 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 3, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a164 a49 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 7} {1, 9} {3, 5, 8} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c7910 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ T {1, 3, 9} → ¬ T {3, 5, 9} → ¬ T {3, 8, 9} → False := by
  intro a164 n49 n94 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 7} {3, 9} {1, 5, 8} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n94 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c7933 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 4, 9} → T {3, 4, 9} → T {4, 8, 9} → False := by
  intro a164 a54 a90 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 7} {4, 9} {1, 3, 8} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c7945 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {3, 5, 8} → T {4, 5, 8} → T {5, 8, 9} → False := by
  intro a164 a93 a103 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 7} {5, 8} {3, 4, 9} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c7954 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ T {1, 8, 9} → ¬ T {3, 8, 9} → ¬ T {4, 8, 9} → False := by
  intro a164 n64 n100 n110
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 7} {8, 9} {1, 3, 4} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n110 (Eq.mp (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) ht)

theorem c7955 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → T {1, 8, 9} → T {3, 8, 9} → T {4, 8, 9} → False := by
  intro a164 a64 a100 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 7} {8, 9} {1, 3, 4} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)

theorem c7956 (h : TenSystem T Q) :
    Q {0, 2, 6, 7} → ¬ T {1, 8, 9} → ¬ T {3, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a164 n64 n100 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 7} {8, 9} {1, 3, 5} a164 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)

theorem c7964 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → ¬ T {1, 3, 5} → ¬ T {4, 7, 9} → False := by
  intro a165 n45 n109
  have hc := h.complementary {0, 2, 6, 8} {1, 3, 5} a165 (by decide) (by decide)
  have he : ( {0, 2, 6, 8} : Finset Labels)ᶜ \ {1, 3, 5} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n45 (hc.mpr n109)

theorem c7968 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → ¬ T {1, 3, 9} → ¬ T {4, 5, 7} → False := by
  intro a165 n49 n102
  have hc := h.complementary {0, 2, 6, 8} {1, 3, 9} a165 (by decide) (by decide)
  have he : ( {0, 2, 6, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n102)

theorem c7969 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 3, 9} → T {4, 5, 7} → False := by
  intro a165 a49 a102
  have hc := h.complementary {0, 2, 6, 8} {1, 3, 9} a165 (by decide) (by decide)
  have he : ( {0, 2, 6, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a49 a102

theorem c7979 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 5, 9} → T {3, 4, 7} → False := by
  intro a165 a58 a88
  have hc := h.complementary {0, 2, 6, 8} {1, 5, 9} a165 (by decide) (by decide)
  have he : ( {0, 2, 6, 8} : Finset Labels)ᶜ \ {1, 5, 9} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a58 a88

theorem c8057 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 4, 5} → T {3, 4, 5} → T {4, 5, 9} → False := by
  intro a165 a50 a86 a104
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 8} {4, 5} {1, 3, 9} a165 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) a104)

theorem c8065 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 4, 7} → T {3, 4, 7} → T {4, 7, 9} → False := by
  intro a165 a52 a88 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 8} {4, 7} {1, 3, 9} a165 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c8073 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 4, 9} → T {3, 4, 9} → T {4, 7, 9} → False := by
  intro a165 a54 a90 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 8} {4, 9} {1, 3, 7} a165 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c8089 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 5, 9} → T {3, 5, 9} → T {5, 7, 9} → False := by
  intro a165 a58 a94 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 8} {5, 9} {1, 3, 7} a165 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)

theorem c8095 (h : TenSystem T Q) :
    Q {0, 2, 6, 8} → T {1, 7, 9} → T {3, 7, 9} → T {4, 7, 9} → False := by
  intro a165 a63 a99 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 8} {7, 9} {1, 3, 4} a165 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) a99)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)

theorem c8103 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {1, 3, 4} → T {5, 7, 8} → False := by
  intro a166 a44 a114
  have hc := h.complementary {0, 2, 6, 9} {1, 3, 4} a166 (by decide) (by decide)
  have he : ( {0, 2, 6, 9} : Finset Labels)ᶜ \ {1, 3, 4} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a44 a114

theorem c8111 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {1, 4, 5} → T {3, 7, 8} → False := by
  intro a166 a50 a98
  have hc := h.complementary {0, 2, 6, 9} {1, 4, 5} a166 (by decide) (by decide)
  have he : ( {0, 2, 6, 9} : Finset Labels)ᶜ \ {1, 4, 5} = {3, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a50 a98

theorem c8113 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {1, 4, 7} → T {3, 5, 8} → False := by
  intro a166 a52 a93
  have hc := h.complementary {0, 2, 6, 9} {1, 4, 7} a166 (by decide) (by decide)
  have he : ( {0, 2, 6, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a52 a93

theorem c8119 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {1, 5, 8} → T {3, 4, 7} → False := by
  intro a166 a57 a88
  have hc := h.complementary {0, 2, 6, 9} {1, 5, 8} a166 (by decide) (by decide)
  have he : ( {0, 2, 6, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a57 a88

theorem c8177 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {3, 4, 5} → T {3, 5, 7} → T {3, 5, 8} → False := by
  intro a166 a86 a92 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 9} {3, 5} {4, 7, 8} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 5} = {3, 5, 7} by decide)) a92)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) a93)

theorem c8205 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {1, 4, 7} → T {3, 4, 7} → T {4, 7, 8} → False := by
  intro a166 a52 a88 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 9} {4, 7} {1, 3, 8} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)

theorem c8207 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {1, 4, 7} → T {4, 5, 7} → T {4, 7, 8} → False := by
  intro a166 a52 a102 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 9} {4, 7} {1, 5, 8} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)

theorem c8228 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a166 n57 n93 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 9} {5, 8} {1, 3, 7} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c8230 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {1, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a166 n57 n103 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 9} {5, 8} {1, 4, 7} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c8232 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a166 n93 n103 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 9} {5, 8} {3, 4, 7} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c8233 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → T {3, 5, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  intro a166 a93 a103 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 6, 9} {5, 8} {3, 4, 7} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c8236 (h : TenSystem T Q) :
    Q {0, 2, 6, 9} → ¬ T {1, 7, 8} → ¬ T {3, 7, 8} → ¬ T {5, 7, 8} → False := by
  intro a166 n62 n98 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 6, 9} {7, 8} {1, 3, 5} a166 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n62 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 8} = {1, 7, 8} by decide)) ht)
  · exact n98 (Eq.mp (congrArg T (show insert (3 : Labels) {7, 8} = {3, 7, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) ht)

theorem c8248 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → ¬ T {1, 3, 9} → ¬ T {4, 5, 6} → False := by
  intro a167 n49 n101
  have hc := h.complementary {0, 2, 7, 8} {1, 3, 9} a167 (by decide) (by decide)
  have he : ( {0, 2, 7, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n101)

theorem c8267 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → T {1, 3, 4} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a167 a44 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 8} {1, 3} {4, 6, 9} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c8275 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → T {1, 3, 4} → T {1, 4, 6} → T {1, 4, 9} → False := by
  intro a167 a44 a51 a54
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 8} {1, 4} {3, 6, 9} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 4} = {1, 4, 9} by decide)) a54)

theorem c8289 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → T {1, 3, 6} → T {1, 4, 6} → T {1, 6, 9} → False := by
  intro a167 a46 a51 a61
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 8} {1, 6} {3, 4, 9} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 6} = {1, 6, 9} by decide)) a61)

theorem c8335 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → T {1, 4, 5} → T {3, 4, 5} → T {4, 5, 6} → False := by
  intro a167 a50 a86 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 8} {4, 5} {1, 3, 6} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c8342 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → ¬ T {1, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 5, 6} → False := by
  intro a167 n51 n87 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 7, 8} {4, 6} {1, 3, 5} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)

theorem c8345 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → T {1, 4, 6} → T {3, 4, 6} → T {4, 6, 9} → False := by
  intro a167 a51 a87 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 8} {4, 6} {1, 3, 9} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c8351 (h : TenSystem T Q) :
    Q {0, 2, 7, 8} → T {1, 4, 9} → T {3, 4, 9} → T {4, 5, 9} → False := by
  intro a167 a54 a90 a104
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 8} {4, 9} {1, 3, 5} a167 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)

theorem c8386 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → ¬ T {1, 3, 6} → ¬ T {4, 5, 8} → False := by
  intro a168 n46 n103
  have hc := h.complementary {0, 2, 7, 9} {1, 3, 6} a168 (by decide) (by decide)
  have he : ( {0, 2, 7, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n46 (hc.mpr n103)

theorem c8393 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {1, 4, 6} → T {3, 5, 8} → False := by
  intro a168 a51 a93
  have hc := h.complementary {0, 2, 7, 9} {1, 4, 6} a168 (by decide) (by decide)
  have he : ( {0, 2, 7, 9} : Finset Labels)ᶜ \ {1, 4, 6} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a51 a93

theorem c8403 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {1, 3, 4} → T {1, 3, 5} → T {1, 3, 6} → False := by
  intro a168 a44 a45 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 9} {1, 3} {4, 5, 6} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c8475 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {1, 4, 5} → T {3, 4, 5} → T {4, 5, 6} → False := by
  intro a168 a50 a86 a101
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 9} {4, 5} {1, 3, 6} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)

theorem c8482 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → ¬ T {1, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 5, 6} → False := by
  intro a168 n51 n87 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 7, 9} {4, 6} {1, 3, 5} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)

theorem c8485 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {1, 4, 6} → T {3, 4, 6} → T {4, 6, 8} → False := by
  intro a168 a51 a87 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 9} {4, 6} {1, 3, 8} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c8487 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {1, 4, 6} → T {4, 5, 6} → T {4, 6, 8} → False := by
  intro a168 a51 a101 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 9} {4, 6} {1, 5, 8} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c8508 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a168 n57 n93 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 7, 9} {5, 8} {1, 3, 6} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c8509 (h : TenSystem T Q) :
    Q {0, 2, 7, 9} → T {1, 5, 8} → T {3, 5, 8} → T {5, 6, 8} → False := by
  intro a168 a57 a93 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 7, 9} {5, 8} {1, 3, 6} a168 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases024
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases024.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c2153 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a123 a88 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 5} {4, 7} {3, 6, 9} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c2176 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a123 n95 n105 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 5} {6, 7} {3, 4, 9} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c2207 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {3, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a123 a99 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 5} {7, 9} {3, 4, 6} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) a99)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c2221 (h : TenSystem T Q) :
    Q {0, 1, 2, 5} → T {4, 8, 9} → T {6, 8, 9} → T {7, 8, 9} → False := by
  intro a123 a110 a119 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 5} {8, 9} {4, 6, 7} a123 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) a119)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {8, 9} = {7, 8, 9} by decide)) a120)

theorem c2224 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ T {3, 4, 7} → ¬ T {5, 8, 9} → False := by
  intro a124 n88 n116
  have hc := h.complementary {0, 1, 2, 6} {3, 4, 7} a124 (by decide) (by decide)
  have he : ( {0, 1, 2, 6} : Finset Labels)ᶜ \ {3, 4, 7} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n88 (hc.mpr n116)

theorem c2232 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ T {3, 5, 8} → ¬ T {4, 7, 9} → False := by
  intro a124 n93 n109
  have hc := h.complementary {0, 1, 2, 6} {3, 5, 8} a124 (by decide) (by decide)
  have he : ( {0, 1, 2, 6} : Finset Labels)ᶜ \ {3, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n93 (hc.mpr n109)

theorem c2233 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → T {3, 5, 8} → T {4, 7, 9} → False := by
  intro a124 a93 a109
  have hc := h.complementary {0, 1, 2, 6} {3, 5, 8} a124 (by decide) (by decide)
  have he : ( {0, 1, 2, 6} : Finset Labels)ᶜ \ {3, 5, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a93 a109

theorem c2235 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → T {3, 5, 9} → T {4, 7, 8} → False := by
  intro a124 a94 a108
  have hc := h.complementary {0, 1, 2, 6} {3, 5, 9} a124 (by decide) (by decide)
  have he : ( {0, 1, 2, 6} : Finset Labels)ᶜ \ {3, 5, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a94 a108

theorem c2239 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → T {3, 7, 9} → T {4, 5, 8} → False := by
  intro a124 a99 a103
  have hc := h.complementary {0, 1, 2, 6} {3, 7, 9} a124 (by decide) (by decide)
  have he : ( {0, 1, 2, 6} : Finset Labels)ᶜ \ {3, 7, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a99 a103

theorem c2241 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → T {3, 8, 9} → T {4, 5, 7} → False := by
  intro a124 a100 a102
  have hc := h.complementary {0, 1, 2, 6} {3, 8, 9} a124 (by decide) (by decide)
  have he : ( {0, 1, 2, 6} : Finset Labels)ᶜ \ {3, 8, 9} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a100 a102

theorem c2247 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → T {3, 4, 5} → T {3, 4, 8} → T {3, 4, 9} → False := by
  intro a124 a86 a89 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 6} {3, 4} {5, 8, 9} a124 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c2255 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → T {3, 4, 5} → T {3, 5, 8} → T {3, 5, 9} → False := by
  intro a124 a86 a93 a94
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 6} {3, 5} {4, 8, 9} a124 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 5} = {3, 5, 9} by decide)) a94)

theorem c2270 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ T {3, 4, 8} → ¬ T {3, 7, 8} → ¬ T {3, 8, 9} → False := by
  intro a124 n89 n98 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 6} {3, 8} {4, 7, 9} a124 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n89 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 8} = {3, 4, 8} by decide)) ht)
  · exact n98 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 8} = {3, 7, 8} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 8} = {3, 8, 9} by decide)) ht)

theorem c2324 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ T {3, 5, 8} → ¬ T {4, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a124 n93 n103 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 6} {5, 8} {3, 4, 9} a124 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n103 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c2363 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 4, 5} → T {6, 8, 9} → False := by
  intro a125 a86 a119
  have hc := h.complementary {0, 1, 2, 7} {3, 4, 5} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 4, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a86 a119

theorem c2365 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 4, 6} → T {5, 8, 9} → False := by
  intro a125 a87 a116
  have hc := h.complementary {0, 1, 2, 7} {3, 4, 6} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 4, 6} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a87 a116

theorem c2367 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 4, 8} → T {5, 6, 9} → False := by
  intro a125 a89 a113
  have hc := h.complementary {0, 1, 2, 7} {3, 4, 8} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 4, 8} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a89 a113

theorem c2368 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → ¬ T {3, 4, 9} → ¬ T {5, 6, 8} → False := by
  intro a125 n90 n112
  have hc := h.complementary {0, 1, 2, 7} {3, 4, 9} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 4, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n90 (hc.mpr n112)

theorem c2369 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 4, 9} → T {5, 6, 8} → False := by
  intro a125 a90 a112
  have hc := h.complementary {0, 1, 2, 7} {3, 4, 9} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 4, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a90 a112

theorem c2371 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 5, 6} → T {4, 8, 9} → False := by
  intro a125 a91 a110
  have hc := h.complementary {0, 1, 2, 7} {3, 5, 6} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 5, 6} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a91 a110

theorem c2372 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → ¬ T {3, 5, 8} → ¬ T {4, 6, 9} → False := by
  intro a125 n93 n107
  have hc := h.complementary {0, 1, 2, 7} {3, 5, 8} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 5, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n93 (hc.mpr n107)

theorem c2373 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 5, 8} → T {4, 6, 9} → False := by
  intro a125 a93 a107
  have hc := h.complementary {0, 1, 2, 7} {3, 5, 8} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 5, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a93 a107

theorem c2378 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → ¬ T {3, 6, 9} → ¬ T {4, 5, 8} → False := by
  intro a125 n97 n103
  have hc := h.complementary {0, 1, 2, 7} {3, 6, 9} a125 (by decide) (by decide)
  have he : ( {0, 1, 2, 7} : Finset Labels)ᶜ \ {3, 6, 9} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n97 (hc.mpr n103)

theorem c2441 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 4, 8} → T {4, 5, 8} → T {4, 8, 9} → False := by
  intro a125 a89 a103 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 7} {4, 8} {3, 5, 9} a125 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 8} = {3, 4, 8} by decide)) a89)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 8} = {4, 8, 9} by decide)) a110)

theorem c2449 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 4, 9} → T {4, 5, 9} → T {4, 8, 9} → False := by
  intro a125 a90 a104 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 7} {4, 9} {3, 5, 8} a125 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 9} = {4, 5, 9} by decide)) a104)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c2463 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → T {3, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a125 a93 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 7} {5, 8} {3, 4, 6} a125 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c2505 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 6} → T {5, 7, 9} → False := by
  intro a126 a87 a115
  have hc := h.complementary {0, 1, 2, 8} {3, 4, 6} a126 (by decide) (by decide)
  have he : ( {0, 1, 2, 8} : Finset Labels)ᶜ \ {3, 4, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a87 a115

theorem c2506 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → ¬ T {3, 4, 7} → ¬ T {5, 6, 9} → False := by
  intro a126 n88 n113
  have hc := h.complementary {0, 1, 2, 8} {3, 4, 7} a126 (by decide) (by decide)
  have he : ( {0, 1, 2, 8} : Finset Labels)ᶜ \ {3, 4, 7} = {5, 6, 9} := by decide
  rw [he] at hc
  exact n88 (hc.mpr n113)

theorem c2509 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 9} → T {5, 6, 7} → False := by
  intro a126 a90 a111
  have hc := h.complementary {0, 1, 2, 8} {3, 4, 9} a126 (by decide) (by decide)
  have he : ( {0, 1, 2, 8} : Finset Labels)ᶜ \ {3, 4, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a90 a111

theorem c2515 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 5, 9} → T {4, 6, 7} → False := by
  intro a126 a94 a105
  have hc := h.complementary {0, 1, 2, 8} {3, 5, 9} a126 (by decide) (by decide)
  have he : ( {0, 1, 2, 8} : Finset Labels)ᶜ \ {3, 5, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a94 a105

theorem c2517 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 6, 7} → T {4, 5, 9} → False := by
  intro a126 a95 a104
  have hc := h.complementary {0, 1, 2, 8} {3, 6, 7} a126 (by decide) (by decide)
  have he : ( {0, 1, 2, 8} : Finset Labels)ᶜ \ {3, 6, 7} = {4, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a95 a104

theorem c2525 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 5} → T {3, 4, 6} → T {3, 4, 9} → False := by
  intro a126 a86 a87 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {3, 4} {5, 6, 9} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c2533 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 5} → T {3, 5, 6} → T {3, 5, 9} → False := by
  intro a126 a86 a91 a94
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {3, 5} {4, 6, 9} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 5} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 5} = {3, 5, 9} by decide)) a94)

theorem c2543 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 6} → T {3, 6, 7} → T {3, 6, 9} → False := by
  intro a126 a87 a95 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {3, 6} {4, 7, 9} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 6} = {3, 6, 9} by decide)) a97)

theorem c2555 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 9} → T {3, 5, 9} → T {3, 6, 9} → False := by
  intro a126 a90 a94 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {3, 9} {4, 5, 6} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)

theorem c2563 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 5} → T {4, 5, 6} → T {4, 5, 7} → False := by
  intro a126 a86 a101 a102
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {4, 5} {3, 6, 7} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 5} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 5} = {4, 5, 7} by decide)) a102)

theorem c2583 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a126 a88 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {4, 7} {3, 6, 9} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c2620 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a126 n95 n105 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 2, 8} {6, 7} {3, 4, 9} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c2623 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → T {3, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a126 a95 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 2, 8} {6, 7} {3, 5, 9} a126 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c2643 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 5} → T {6, 7, 8} → False := by
  intro a127 a86 a117
  have hc := h.complementary {0, 1, 2, 9} {3, 4, 5} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 4, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a86 a117

theorem c2644 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {3, 4, 6} → ¬ T {5, 7, 8} → False := by
  intro a127 n87 n114
  have hc := h.complementary {0, 1, 2, 9} {3, 4, 6} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n87 (hc.mpr n114)

theorem c2645 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 6} → T {5, 7, 8} → False := by
  intro a127 a87 a114
  have hc := h.complementary {0, 1, 2, 9} {3, 4, 6} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a87 a114

theorem c2646 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {3, 4, 7} → ¬ T {5, 6, 8} → False := by
  intro a127 n88 n112
  have hc := h.complementary {0, 1, 2, 9} {3, 4, 7} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 4, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n88 (hc.mpr n112)

theorem c2647 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 4, 7} → T {5, 6, 8} → False := by
  intro a127 a88 a112
  have hc := h.complementary {0, 1, 2, 9} {3, 4, 7} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 4, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a88 a112

theorem c2653 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 5, 7} → T {4, 6, 8} → False := by
  intro a127 a92 a106
  have hc := h.complementary {0, 1, 2, 9} {3, 5, 7} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 5, 7} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a92 a106

theorem c2654 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {3, 5, 8} → ¬ T {4, 6, 7} → False := by
  intro a127 n93 n105
  have hc := h.complementary {0, 1, 2, 9} {3, 5, 8} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 5, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n93 (hc.mpr n105)

theorem c2655 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → T {3, 5, 8} → T {4, 6, 7} → False := by
  intro a127 a93 a105
  have hc := h.complementary {0, 1, 2, 9} {3, 5, 8} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 5, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a93 a105

theorem c2656 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {3, 6, 7} → ¬ T {4, 5, 8} → False := by
  intro a127 n95 n103
  have hc := h.complementary {0, 1, 2, 9} {3, 6, 7} a127 (by decide) (by decide)
  have he : ( {0, 1, 2, 9} : Finset Labels)ᶜ \ {3, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n95 (hc.mpr n103)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases031
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases031.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c6849 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 3, 9} → T {5, 6, 8} → False := by
  intro a157 a49 a112
  have hc := h.complementary {0, 2, 4, 7} {1, 3, 9} a157 (by decide) (by decide)
  have he : ( {0, 2, 4, 7} : Finset Labels)ᶜ \ {1, 3, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a49 a112

theorem c6850 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 5, 6} → ¬ T {3, 8, 9} → False := by
  intro a157 n55 n100
  have hc := h.complementary {0, 2, 4, 7} {1, 5, 6} a157 (by decide) (by decide)
  have he : ( {0, 2, 4, 7} : Finset Labels)ᶜ \ {1, 5, 6} = {3, 8, 9} := by decide
  rw [he] at hc
  exact n55 (hc.mpr n100)

theorem c6852 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 5, 8} → ¬ T {3, 6, 9} → False := by
  intro a157 n57 n97
  have hc := h.complementary {0, 2, 4, 7} {1, 5, 8} a157 (by decide) (by decide)
  have he : ( {0, 2, 4, 7} : Finset Labels)ᶜ \ {1, 5, 8} = {3, 6, 9} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n97)

theorem c6865 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 3, 5} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a157 a45 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {1, 3} {5, 6, 9} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c6897 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 3, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a157 a49 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {1, 9} {3, 5, 8} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c6902 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 3, 5} → ¬ T {3, 5, 6} → ¬ T {3, 5, 8} → False := by
  intro a157 n45 n91 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 7} {3, 5} {1, 6, 8} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n45 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 5} = {1, 3, 5} by decide)) ht)
  · exact n91 (Eq.mp (congrArg T (show insert (6 : Labels) {3, 5} = {3, 5, 6} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) ht)

theorem c6909 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {3, 5, 6} → T {3, 5, 8} → T {3, 5, 9} → False := by
  intro a157 a91 a93 a94
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {3, 5} {6, 8, 9} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 5} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 5} = {3, 5, 9} by decide)) a94)

theorem c6929 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 3, 9} → T {3, 5, 9} → T {3, 8, 9} → False := by
  intro a157 a49 a94 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {3, 9} {1, 5, 8} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) a100)

theorem c6935 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 5, 6} → T {3, 5, 6} → T {5, 6, 8} → False := by
  intro a157 a55 a91 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {5, 6} {1, 3, 8} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) a112)

theorem c6942 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a157 n57 n93 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 7} {5, 8} {1, 3, 6} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c6947 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 5, 8} → T {5, 6, 8} → T {5, 8, 9} → False := by
  intro a157 a57 a112 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {5, 8} {1, 6, 9} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) a116)

theorem c6974 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 8, 9} → ¬ T {3, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a157 n64 n100 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 7} {8, 9} {1, 3, 5} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)

theorem c6975 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 8, 9} → T {3, 8, 9} → T {5, 8, 9} → False := by
  intro a157 a64 a100 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 7} {8, 9} {1, 3, 5} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)

theorem c6976 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 8, 9} → ¬ T {3, 8, 9} → ¬ T {6, 8, 9} → False := by
  intro a157 n64 n100 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 7} {8, 9} {1, 3, 6} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)

theorem c6980 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {3, 8, 9} → ¬ T {5, 8, 9} → ¬ T {6, 8, 9} → False := by
  intro a157 n100 n116 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 7} {8, 9} {3, 5, 6} a157 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n100 (Eq.mp (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (6 : Labels) {8, 9} = {6, 8, 9} by decide)) ht)

theorem c6985 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 3, 6} → T {5, 7, 9} → False := by
  intro a158 a46 a115
  have hc := h.complementary {0, 2, 4, 8} {1, 3, 6} a158 (by decide) (by decide)
  have he : ( {0, 2, 4, 8} : Finset Labels)ᶜ \ {1, 3, 6} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a46 a115

theorem c6988 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → ¬ T {1, 3, 9} → ¬ T {5, 6, 7} → False := by
  intro a158 n49 n111
  have hc := h.complementary {0, 2, 4, 8} {1, 3, 9} a158 (by decide) (by decide)
  have he : ( {0, 2, 4, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n111)

theorem c6989 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 3, 9} → T {5, 6, 7} → False := by
  intro a158 a49 a111
  have hc := h.complementary {0, 2, 4, 8} {1, 3, 9} a158 (by decide) (by decide)
  have he : ( {0, 2, 4, 8} : Finset Labels)ᶜ \ {1, 3, 9} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a49 a111

theorem c7009 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 3, 6} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a158 a46 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {1, 3} {6, 7, 9} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c7075 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 5, 6} → T {3, 5, 6} → T {5, 6, 7} → False := by
  intro a158 a55 a91 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {5, 6} {1, 3, 7} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)

theorem c7081 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {3, 5, 6} → T {5, 6, 7} → T {5, 6, 9} → False := by
  intro a158 a91 a111 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {5, 6} {3, 7, 9} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c7082 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → ¬ T {1, 5, 7} → ¬ T {3, 5, 7} → ¬ T {5, 6, 7} → False := by
  intro a158 n56 n92 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 8} {5, 7} {1, 3, 6} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n56 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 7} = {1, 5, 7} by decide)) ht)
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) ht)

theorem c7089 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {3, 5, 7} → T {5, 6, 7} → T {5, 7, 9} → False := by
  intro a158 a92 a111 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {5, 7} {3, 6, 9} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) a92)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) a115)

theorem c7091 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 5, 9} → T {3, 5, 9} → T {5, 6, 9} → False := by
  intro a158 a58 a94 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {5, 9} {1, 3, 6} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 9} = {5, 6, 9} by decide)) a113)

theorem c7093 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 5, 9} → T {3, 5, 9} → T {5, 7, 9} → False := by
  intro a158 a58 a94 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {5, 9} {1, 3, 7} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 9} = {3, 5, 9} by decide)) a94)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 9} = {5, 7, 9} by decide)) a115)

theorem c7098 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → ¬ T {1, 6, 7} → ¬ T {3, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a158 n59 n95 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 8} {6, 7} {1, 3, 5} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)

theorem c7101 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 6, 7} → T {3, 6, 7} → T {6, 7, 9} → False := by
  intro a158 a59 a95 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {6, 7} {1, 3, 9} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c7109 (h : TenSystem T Q) :
    Q {0, 2, 4, 8} → T {1, 6, 9} → T {3, 6, 9} → T {6, 7, 9} → False := by
  intro a158 a61 a97 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 8} {6, 9} {1, 3, 7} a158 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c7122 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 3, 5} → ¬ T {6, 7, 8} → False := by
  intro a159 n45 n117
  have hc := h.complementary {0, 2, 4, 9} {1, 3, 5} a159 (by decide) (by decide)
  have he : ( {0, 2, 4, 9} : Finset Labels)ᶜ \ {1, 3, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n45 (hc.mpr n117)

theorem c7123 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 3, 5} → T {6, 7, 8} → False := by
  intro a159 a45 a117
  have hc := h.complementary {0, 2, 4, 9} {1, 3, 5} a159 (by decide) (by decide)
  have he : ( {0, 2, 4, 9} : Finset Labels)ᶜ \ {1, 3, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a45 a117

theorem c7125 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 3, 6} → T {5, 7, 8} → False := by
  intro a159 a46 a114
  have hc := h.complementary {0, 2, 4, 9} {1, 3, 6} a159 (by decide) (by decide)
  have he : ( {0, 2, 4, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a46 a114

theorem c7126 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 3, 7} → ¬ T {5, 6, 8} → False := by
  intro a159 n47 n112
  have hc := h.complementary {0, 2, 4, 9} {1, 3, 7} a159 (by decide) (by decide)
  have he : ( {0, 2, 4, 9} : Finset Labels)ᶜ \ {1, 3, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n47 (hc.mpr n112)

theorem c7131 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 5, 6} → T {3, 7, 8} → False := by
  intro a159 a55 a98
  have hc := h.complementary {0, 2, 4, 9} {1, 5, 6} a159 (by decide) (by decide)
  have he : ( {0, 2, 4, 9} : Finset Labels)ᶜ \ {1, 5, 6} = {3, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a55 a98

theorem c7132 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 5, 7} → ¬ T {3, 6, 8} → False := by
  intro a159 n56 n96
  have hc := h.complementary {0, 2, 4, 9} {1, 5, 7} a159 (by decide) (by decide)
  have he : ( {0, 2, 4, 9} : Finset Labels)ᶜ \ {1, 5, 7} = {3, 6, 8} := by decide
  rw [he] at hc
  exact n56 (hc.mpr n96)

theorem c7151 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 3, 5} → T {1, 5, 6} → T {1, 5, 7} → False := by
  intro a159 a45 a55 a56
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {1, 5} {3, 6, 7} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 5} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 5} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)

theorem c7155 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 3, 5} → T {1, 5, 7} → T {1, 5, 8} → False := by
  intro a159 a45 a56 a57
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {1, 5} {3, 7, 8} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 5} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 5} = {1, 5, 8} by decide)) a57)

theorem c7197 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {3, 5, 6} → T {3, 6, 7} → T {3, 6, 8} → False := by
  intro a159 a91 a95 a96
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {3, 6} {5, 7, 8} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 6} = {3, 6, 8} by decide)) a96)

theorem c7215 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 5, 6} → T {3, 5, 6} → T {5, 6, 7} → False := by
  intro a159 a55 a91 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {5, 6} {1, 3, 7} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)

theorem c7231 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 5, 8} → T {3, 5, 8} → T {5, 6, 8} → False := by
  intro a159 a57 a93 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {5, 8} {1, 3, 6} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c7234 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a159 n57 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 9} {5, 8} {1, 6, 7} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c7237 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {3, 5, 8} → T {5, 6, 8} → T {5, 7, 8} → False := by
  intro a159 a93 a112 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {5, 8} {3, 6, 7} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c7238 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 6, 7} → ¬ T {3, 6, 7} → ¬ T {5, 6, 7} → False := by
  intro a159 n59 n95 n111
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 9} {6, 7} {1, 3, 5} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)

theorem c7241 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → T {1, 6, 7} → T {3, 6, 7} → T {6, 7, 8} → False := by
  intro a159 a59 a95 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 9} {6, 7} {1, 3, 8} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)

theorem c7242 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 6, 7} → ¬ T {5, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a159 n59 n111 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 9} {6, 7} {1, 5, 8} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c7248 (h : TenSystem T Q) :
    Q {0, 2, 4, 9} → ¬ T {1, 6, 8} → ¬ T {3, 6, 8} → ¬ T {6, 7, 8} → False := by
  intro a159 n60 n96 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 9} {6, 8} {1, 3, 7} a159 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n60 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 8} = {1, 6, 8} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases073
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases073.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c28527 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 4, 7} → T {1, 4, 7} → T {2, 4, 7} → False := by
  intro a311 a24 a52 a73
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {4, 7} {0, 1, 2} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)

theorem c28528 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {1, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a311 n24 n52 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {4, 7} {0, 1, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c28530 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {0, 4, 7} → ¬ T {2, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a311 n24 n73 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 5, 8, 9} {4, 7} {0, 2, 6} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n73 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c28535 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → T {0, 6, 7} → T {1, 6, 7} → T {2, 6, 7} → False := by
  intro a311 a31 a59 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 5, 8, 9} {6, 7} {0, 1, 2} a311 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)

theorem c28543 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 1, 2} → T {4, 5, 9} → False := by
  intro a312 a1 a104
  have hc := h.complementary {3, 6, 7, 8} {0, 1, 2} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a104

theorem c28544 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 1, 4} → ¬ T {2, 5, 9} → False := by
  intro a312 n3 n79
  have hc := h.complementary {3, 6, 7, 8} {0, 1, 4} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 5, 9} := by decide
  rw [he] at hc
  exact n3 (hc.mpr n79)

theorem c28550 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 2, 4} → ¬ T {1, 5, 9} → False := by
  intro a312 n10 n58
  have hc := h.complementary {3, 6, 7, 8} {0, 2, 4} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 5, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n58)

theorem c28555 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 2, 9} → T {1, 4, 5} → False := by
  intro a312 a15 a50
  have hc := h.complementary {3, 6, 7, 8} {0, 2, 9} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {1, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a15 a50

theorem c28558 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 4, 9} → ¬ T {1, 2, 5} → False := by
  intro a312 n26 n39
  have hc := h.complementary {3, 6, 7, 8} {0, 4, 9} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 4, 9} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n26 (hc.mpr n39)

theorem c28560 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 5, 9} → ¬ T {1, 2, 4} → False := by
  intro a312 n30 n38
  have hc := h.complementary {3, 6, 7, 8} {0, 5, 9} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 5, 9} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n30 (hc.mpr n38)

theorem c28561 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 5, 9} → T {1, 2, 4} → False := by
  intro a312 a30 a38
  have hc := h.complementary {3, 6, 7, 8} {0, 5, 9} a312 (by decide) (by decide)
  have he : ( {3, 6, 7, 8} : Finset Labels)ᶜ \ {0, 5, 9} = {1, 2, 4} := by decide
  rw [he] at hc
  exact hc.mp a30 a38

theorem c28603 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 5} → False := by
  intro a312 a1 a38 a39
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 8} {1, 2} {0, 4, 5} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)

theorem c28605 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a312 a1 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 8} {1, 2} {0, 4, 9} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c28607 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 9} → False := by
  intro a312 a1 a39 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 8} {1, 2} {0, 5, 9} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c28618 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 1, 5} → ¬ T {1, 2, 5} → ¬ T {1, 4, 5} → False := by
  intro a312 n4 n39 n50
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 8} {1, 5} {0, 2, 4} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n4 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) ht)
  · exact n39 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) ht)
  · exact n50 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) ht)

theorem c28619 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 1, 5} → T {1, 2, 5} → T {1, 4, 5} → False := by
  intro a312 a4 a39 a50
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 8} {1, 5} {0, 2, 4} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)

theorem c28655 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 2, 9} → T {2, 4, 9} → T {2, 5, 9} → False := by
  intro a312 a15 a75 a79
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 8} {2, 9} {0, 4, 5} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) a79)

theorem c28662 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 9} → False := by
  intro a312 n22 n71 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 8} {4, 5} {0, 2, 9} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n22 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c28664 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {1, 4, 5} → ¬ T {2, 4, 5} → ¬ T {4, 5, 9} → False := by
  intro a312 n50 n71 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 8} {4, 5} {1, 2, 9} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n50 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) ht)
  · exact n71 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 5} = {2, 4, 5} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 5} = {4, 5, 9} by decide)) ht)

theorem c28667 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → T {0, 4, 9} → T {1, 4, 9} → T {2, 4, 9} → False := by
  intro a312 a26 a54 a75
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 8} {4, 9} {0, 1, 2} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)

theorem c28678 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {0, 5, 9} → ¬ T {2, 5, 9} → ¬ T {4, 5, 9} → False := by
  intro a312 n30 n79 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 8} {5, 9} {0, 2, 4} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n30 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 9} = {0, 5, 9} by decide)) ht)
  · exact n79 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 9} = {2, 5, 9} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) ht)

theorem c28680 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {1, 5, 9} → ¬ T {2, 5, 9} → ¬ T {4, 5, 9} → False := by
  intro a312 n58 n79 n104
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 8} {5, 9} {1, 2, 4} a312 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n58 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 9} = {1, 5, 9} by decide)) ht)
  · exact n79 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 9} = {2, 5, 9} by decide)) ht)
  · exact n104 (Eq.mp (congrArg T (show insert (4 : Labels) {5, 9} = {4, 5, 9} by decide)) ht)

theorem c28683 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {4, 5, 8} → False := by
  intro a313 a1 a103
  have hc := h.complementary {3, 6, 7, 9} {0, 1, 2} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {4, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a1 a103

theorem c28685 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 4} → T {2, 5, 8} → False := by
  intro a313 a3 a78
  have hc := h.complementary {3, 6, 7, 9} {0, 1, 4} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 4} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a3 a78

theorem c28686 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 1, 5} → ¬ T {2, 4, 8} → False := by
  intro a313 n4 n74
  have hc := h.complementary {3, 6, 7, 9} {0, 1, 5} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 5} = {2, 4, 8} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n74)

theorem c28688 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 1, 8} → ¬ T {2, 4, 5} → False := by
  intro a313 n7 n71
  have hc := h.complementary {3, 6, 7, 9} {0, 1, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 8} = {2, 4, 5} := by decide
  rw [he] at hc
  exact n7 (hc.mpr n71)

theorem c28689 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 8} → T {2, 4, 5} → False := by
  intro a313 a7 a71
  have hc := h.complementary {3, 6, 7, 9} {0, 1, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 1, 8} = {2, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a7 a71

theorem c28690 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 2, 4} → ¬ T {1, 5, 8} → False := by
  intro a313 n10 n57
  have hc := h.complementary {3, 6, 7, 9} {0, 2, 4} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 5, 8} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n57)

theorem c28691 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 2, 4} → T {1, 5, 8} → False := by
  intro a313 a10 a57
  have hc := h.complementary {3, 6, 7, 9} {0, 2, 4} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 2, 4} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a10 a57

theorem c28694 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 2, 8} → ¬ T {1, 4, 5} → False := by
  intro a313 n14 n50
  have hc := h.complementary {3, 6, 7, 9} {0, 2, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 4, 5} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n50)

theorem c28695 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 2, 8} → T {1, 4, 5} → False := by
  intro a313 a14 a50
  have hc := h.complementary {3, 6, 7, 9} {0, 2, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a14 a50

theorem c28696 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 4, 5} → ¬ T {1, 2, 8} → False := by
  intro a313 n22 n42
  have hc := h.complementary {3, 6, 7, 9} {0, 4, 5} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 2, 8} := by decide
  rw [he] at hc
  exact n22 (hc.mpr n42)

theorem c28697 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 4, 5} → T {1, 2, 8} → False := by
  intro a313 a22 a42
  have hc := h.complementary {3, 6, 7, 9} {0, 4, 5} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 4, 5} = {1, 2, 8} := by decide
  rw [he] at hc
  exact hc.mp a22 a42

theorem c28698 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 4, 8} → ¬ T {1, 2, 5} → False := by
  intro a313 n25 n39
  have hc := h.complementary {3, 6, 7, 9} {0, 4, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 4, 8} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n25 (hc.mpr n39)

theorem c28700 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 2, 4} → False := by
  intro a313 n29 n38
  have hc := h.complementary {3, 6, 7, 9} {0, 5, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 4} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n38)

theorem c28701 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 5, 8} → T {1, 2, 4} → False := by
  intro a313 a29 a38
  have hc := h.complementary {3, 6, 7, 9} {0, 5, 8} a313 (by decide) (by decide)
  have he : ( {3, 6, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 4} := by decide
  rw [he] at hc
  exact hc.mp a29 a38

theorem c28705 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {0, 1, 4} → T {0, 1, 8} → False := by
  intro a313 a1 a3 a7
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {0, 1} {2, 4, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 1} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)

theorem c28707 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {0, 1, 5} → T {0, 1, 8} → False := by
  intro a313 a1 a4 a7
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {0, 1} {2, 5, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)

theorem c28715 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 8} → False := by
  intro a313 a1 a11 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {0, 2} {1, 5, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c28738 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 1, 8} → ¬ T {0, 4, 8} → ¬ T {0, 5, 8} → False := by
  intro a313 n7 n25 n29
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {0, 8} {1, 4, 5} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n7 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 8} = {0, 1, 8} by decide)) ht)
  · exact n25 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) ht)
  · exact n29 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) ht)

theorem c28743 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 5} → False := by
  intro a313 a1 a38 a39
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {1, 2} {0, 4, 5} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)

theorem c28745 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {1, 2, 4} → T {1, 2, 8} → False := by
  intro a313 a1 a38 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {1, 2} {0, 4, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c28747 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 8} → False := by
  intro a313 a1 a39 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {1, 2} {0, 5, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c28748 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {1, 2, 4} → ¬ T {1, 2, 5} → ¬ T {1, 2, 8} → False := by
  intro a313 n38 n39 n42
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {1, 2} {4, 5, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) ht)
  · exact n39 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) ht)
  · exact n42 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) ht)

theorem c28753 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 4} → T {1, 2, 4} → T {1, 4, 8} → False := by
  intro a313 a3 a38 a53
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {1, 4} {0, 2, 8} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 4} = {0, 1, 4} by decide)) a3)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 4} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 4} = {1, 4, 8} by decide)) a53)

theorem c28759 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → T {0, 1, 5} → T {1, 2, 5} → T {1, 4, 5} → False := by
  intro a313 a4 a39 a50
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 6, 7, 9} {1, 5} {0, 2, 4} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 5} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)

theorem c28766 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {0, 1, 8} → ¬ T {1, 2, 8} → ¬ T {1, 4, 8} → False := by
  intro a313 n7 n42 n53
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 6, 7, 9} {1, 8} {0, 2, 4} a313 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n7 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 8} = {0, 1, 8} by decide)) ht)
  · exact n42 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 8} = {1, 2, 8} by decide)) ht)
  · exact n53 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 8} = {1, 4, 8} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases068
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases068.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c26723 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {6, 7, 8} → False := by
  intro a299 a1 a117
  have hc := h.complementary {3, 4, 5, 9} {0, 1, 2} a299 (by decide) (by decide)
  have he : ( {3, 4, 5, 9} : Finset Labels)ᶜ \ {0, 1, 2} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a1 a117

theorem c26731 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 2, 6} → T {1, 7, 8} → False := by
  intro a299 a12 a62
  have hc := h.complementary {3, 4, 5, 9} {0, 2, 6} a299 (by decide) (by decide)
  have he : ( {3, 4, 5, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a62

theorem c26736 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → ¬ T {0, 6, 7} → ¬ T {1, 2, 8} → False := by
  intro a299 n31 n42
  have hc := h.complementary {3, 4, 5, 9} {0, 6, 7} a299 (by decide) (by decide)
  have he : ( {3, 4, 5, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 2, 8} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n42)

theorem c26743 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {0, 1, 6} → T {0, 1, 7} → False := by
  intro a299 a1 a5 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {0, 1} {2, 6, 7} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c26751 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a299 a1 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {0, 2} {1, 6, 7} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c26755 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {0, 2, 7} → T {0, 2, 8} → False := by
  intro a299 a1 a13 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {0, 2} {1, 7, 8} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c26783 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 7} → False := by
  intro a299 a1 a40 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {1, 2} {0, 6, 7} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c26785 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 8} → False := by
  intro a299 a1 a40 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {1, 2} {0, 6, 8} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c26787 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 8} → False := by
  intro a299 a1 a41 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {1, 2} {0, 7, 8} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c26839 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → T {0, 6, 7} → T {1, 6, 7} → T {2, 6, 7} → False := by
  intro a299 a31 a59 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 9} {6, 7} {0, 1, 2} a299 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)

theorem c26863 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 2} → T {5, 8, 9} → False := by
  intro a300 a1 a116
  have hc := h.complementary {3, 4, 6, 7} {0, 1, 2} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 1, 2} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a116

theorem c26869 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 9} → T {2, 5, 8} → False := by
  intro a300 a8 a78
  have hc := h.complementary {3, 4, 6, 7} {0, 1, 9} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 1, 9} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a8 a78

theorem c26870 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 2, 5} → ¬ T {1, 8, 9} → False := by
  intro a300 n11 n64
  have hc := h.complementary {3, 4, 6, 7} {0, 2, 5} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 5} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n64)

theorem c26871 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 2, 5} → T {1, 8, 9} → False := by
  intro a300 a11 a64
  have hc := h.complementary {3, 4, 6, 7} {0, 2, 5} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 5} = {1, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a11 a64

theorem c26875 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 2, 9} → T {1, 5, 8} → False := by
  intro a300 a15 a57
  have hc := h.complementary {3, 4, 6, 7} {0, 2, 9} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a15 a57

theorem c26876 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {1, 2, 9} → False := by
  intro a300 n29 n43
  have hc := h.complementary {3, 4, 6, 7} {0, 5, 8} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 9} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n43)

theorem c26877 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 5, 8} → T {1, 2, 9} → False := by
  intro a300 a29 a43
  have hc := h.complementary {3, 4, 6, 7} {0, 5, 8} a300 (by decide) (by decide)
  have he : ( {3, 4, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 2, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a43

theorem c26891 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 8} → False := by
  intro a300 a1 a11 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {0, 2} {1, 5, 8} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c26893 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 9} → False := by
  intro a300 a1 a11 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {0, 2} {1, 5, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c26896 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 2, 5} → ¬ T {0, 2, 8} → ¬ T {0, 2, 9} → False := by
  intro a300 n11 n14 n15
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {0, 2} {5, 8, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n11 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) ht)
  · exact n14 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) ht)

theorem c26899 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 5} → T {0, 2, 5} → T {0, 5, 8} → False := by
  intro a300 a4 a11 a29
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {0, 5} {1, 2, 8} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 5} = {0, 5, 8} by decide)) a29)

theorem c26905 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 2, 5} → T {0, 5, 8} → T {0, 5, 9} → False := by
  intro a300 a11 a29 a30
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {0, 5} {2, 8, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 5} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 5} = {0, 5, 9} by decide)) a30)

theorem c26913 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 2, 8} → T {0, 5, 8} → T {0, 8, 9} → False := by
  intro a300 a14 a29 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {0, 8} {2, 5, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 8} = {0, 2, 8} by decide)) a14)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 8} = {0, 8, 9} by decide)) a36)

theorem c26914 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 1, 9} → ¬ T {0, 2, 9} → ¬ T {0, 5, 9} → False := by
  intro a300 n8 n15 n30
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {0, 9} {1, 2, 5} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) ht)
  · exact n30 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 9} = {0, 5, 9} by decide)) ht)

theorem c26916 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 1, 9} → ¬ T {0, 2, 9} → ¬ T {0, 8, 9} → False := by
  intro a300 n8 n15 n36
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {0, 9} {1, 2, 8} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) ht)
  · exact n15 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) ht)
  · exact n36 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) ht)

theorem c26925 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 9} → False := by
  intro a300 a1 a39 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {1, 2} {0, 5, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c26927 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 1, 2} → T {1, 2, 8} → T {1, 2, 9} → False := by
  intro a300 a1 a42 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {1, 2} {0, 8, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c26948 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 1, 9} → ¬ T {1, 2, 9} → ¬ T {1, 8, 9} → False := by
  intro a300 n8 n43 n64
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {1, 9} {0, 2, 8} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n64 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) ht)

theorem c26952 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {1, 2, 9} → ¬ T {1, 5, 9} → ¬ T {1, 8, 9} → False := by
  intro a300 n43 n58 n64
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {1, 9} {2, 5, 8} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n58 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) ht)
  · exact n64 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) ht)

theorem c26979 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → T {0, 5, 8} → T {1, 5, 8} → T {2, 5, 8} → False := by
  intro a300 a29 a57 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 7} {5, 8} {0, 1, 2} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)

theorem c26980 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a300 n29 n57 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {5, 8} {0, 1, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c26982 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a300 n29 n78 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {5, 8} {0, 2, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c26984 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {1, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a300 n57 n78 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {5, 8} {1, 2, 9} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c26996 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {0, 8, 9} → ¬ T {1, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a300 n36 n64 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {8, 9} {0, 1, 5} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n36 (Eq.mp (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) ht)
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)

theorem c27000 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {1, 8, 9} → ¬ T {2, 8, 9} → ¬ T {5, 8, 9} → False := by
  intro a300 n64 n85 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 7} {8, 9} {1, 2, 5} a300 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n64 (Eq.mp (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) ht)
  · exact n85 (Eq.mp (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) ht)

theorem c27012 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ T {0, 2, 7} → ¬ T {1, 5, 9} → False := by
  intro a301 n13 n58
  have hc := h.complementary {3, 4, 6, 8} {0, 2, 7} a301 (by decide) (by decide)
  have he : ( {3, 4, 6, 8} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 5, 9} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n58)

theorem c27013 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 2, 7} → T {1, 5, 9} → False := by
  intro a301 a13 a58
  have hc := h.complementary {3, 4, 6, 8} {0, 2, 7} a301 (by decide) (by decide)
  have he : ( {3, 4, 6, 8} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a13 a58

theorem c27017 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 5, 7} → T {1, 2, 9} → False := by
  intro a301 a28 a43
  have hc := h.complementary {3, 4, 6, 8} {0, 5, 7} a301 (by decide) (by decide)
  have he : ( {3, 4, 6, 8} : Finset Labels)ᶜ \ {0, 5, 7} = {1, 2, 9} := by decide
  rw [he] at hc
  exact hc.mp a28 a43

theorem c27020 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ T {0, 7, 9} → ¬ T {1, 2, 5} → False := by
  intro a301 n35 n39
  have hc := h.complementary {3, 4, 6, 8} {0, 7, 9} a301 (by decide) (by decide)
  have he : ( {3, 4, 6, 8} : Finset Labels)ᶜ \ {0, 7, 9} = {1, 2, 5} := by decide
  rw [he] at hc
  exact n35 (hc.mpr n39)

theorem c27025 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 1, 2} → T {0, 1, 5} → T {0, 1, 9} → False := by
  intro a301 a1 a4 a8
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {0, 1} {2, 5, 9} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 1} = {0, 1, 9} by decide)) a8)

theorem c27031 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 1, 2} → T {0, 2, 5} → T {0, 2, 7} → False := by
  intro a301 a1 a11 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {0, 2} {1, 5, 7} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c27063 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 7} → False := by
  intro a301 a1 a39 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {1, 2} {0, 5, 7} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c27065 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 1, 2} → T {1, 2, 5} → T {1, 2, 9} → False := by
  intro a301 a1 a39 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {1, 2} {0, 5, 9} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c27067 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a301 a1 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 6, 8} {1, 2} {0, 7, 9} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c27102 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ T {0, 2, 7} → ¬ T {1, 2, 7} → ¬ T {2, 5, 7} → False := by
  intro a301 n13 n41 n77
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 6, 8} {2, 7} {0, 1, 5} a301 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) ht)
  · exact n77 (Eq.mp (congrArg T (show insert (5 : Labels) {2, 7} = {2, 5, 7} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases018
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases018.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1565 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a245 n105
  exact n105 (h.down {1, 4, 6, 7} {4, 6, 7} a245 (by decide) (by decide))

theorem c1566 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 7, 9} → False := by
  intro a245 n189 n280 n300 n316 n322 n323
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 6, 7} {4, 6, 7} a245 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n189 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n280 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact n300 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 7} = {4, 6, 7, 8} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 7} = {4, 6, 7, 9} by decide)) hS)

theorem c1567 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a280 n105
  exact n105 (h.down {2, 4, 6, 7} {4, 6, 7} a280 (by decide) (by decide))

theorem c1568 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 7, 9} → False := by
  intro a280 n189 n245 n300 n316 n322 n323
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 6, 7} {4, 6, 7} a280 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n189 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact n245 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 7} = {4, 6, 7, 8} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 7} = {4, 6, 7, 9} by decide)) hS)

theorem c1569 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a300 n105
  exact n105 (h.down {3, 4, 6, 7} {4, 6, 7} a300 (by decide) (by decide))

theorem c1570 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ Q {0, 4, 6, 7} → ¬ Q {1, 4, 6, 7} → ¬ Q {2, 4, 6, 7} → ¬ Q {4, 5, 6, 7} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 7, 9} → False := by
  intro a300 n189 n245 n280 n316 n322 n323
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 7} {4, 6, 7} a300 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n189 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 7} = {0, 4, 6, 7} by decide)) hS)
  · exact n245 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 7} = {1, 4, 6, 7} by decide)) hS)
  · exact n280 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 7} = {2, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n316 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 7} = {4, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 7} = {4, 6, 7, 8} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 7} = {4, 6, 7, 9} by decide)) hS)

theorem c1577 (h : TenSystem T Q) :
    T {4, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {1, 4, 6, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 8, 9} → False := by
  intro a106 n190 n246 n281 n301 n317 n322 n324
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 6, 8} a106
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n190 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 8} = {1, 4, 6, 8} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 8} = {4, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n324 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 8} = {4, 6, 8, 9} by decide)) hS)

theorem c1578 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ T {4, 6, 8} → False := by
  intro a190 n106
  exact n106 (h.down {0, 4, 6, 8} {4, 6, 8} a190 (by decide) (by decide))

theorem c1579 (h : TenSystem T Q) :
    Q {0, 4, 6, 8} → ¬ Q {1, 4, 6, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 8, 9} → False := by
  intro a190 n246 n281 n301 n317 n322 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 8} {4, 6, 8} a190 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n246 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 8} = {1, 4, 6, 8} by decide)) hS)
  · exact n281 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 8} = {4, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n324 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 8} = {4, 6, 8, 9} by decide)) hS)

theorem c1580 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ T {4, 6, 8} → False := by
  intro a246 n106
  exact n106 (h.down {1, 4, 6, 8} {4, 6, 8} a246 (by decide) (by decide))

theorem c1581 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {2, 4, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 8, 9} → False := by
  intro a246 n190 n281 n301 n317 n322 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 6, 8} {4, 6, 8} a246 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n190 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n281 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 8} = {2, 4, 6, 8} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 8} = {4, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n324 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 8} = {4, 6, 8, 9} by decide)) hS)

theorem c1582 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ T {4, 6, 8} → False := by
  intro a281 n106
  exact n106 (h.down {2, 4, 6, 8} {4, 6, 8} a281 (by decide) (by decide))

theorem c1583 (h : TenSystem T Q) :
    Q {2, 4, 6, 8} → ¬ Q {0, 4, 6, 8} → ¬ Q {1, 4, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {4, 5, 6, 8} → ¬ Q {4, 6, 7, 8} → ¬ Q {4, 6, 8, 9} → False := by
  intro a281 n190 n246 n301 n317 n322 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 6, 8} {4, 6, 8} a281 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n190 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 8} = {0, 4, 6, 8} by decide)) hS)
  · exact n246 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 8} = {1, 4, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n301 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n317 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 8} = {4, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n322 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 8} = {4, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n324 (Eq.mp (congrArg Q (show insert (9 : Labels) {4, 6, 8} = {4, 6, 8, 9} by decide)) hS)

theorem c1584 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ T {4, 6, 8} → False := by
  intro a301 n106
  exact n106 (h.down {3, 4, 6, 8} {4, 6, 8} a301 (by decide) (by decide))

theorem c1592 (h : TenSystem T Q) :
    T {4, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 6, 8, 9} → False := by
  intro a107 n191 n247 n282 n302 n318 n323 n324
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 6, 9} a107
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n191 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 9} = {0, 4, 6, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 9} = {2, 4, 6, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n323 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1593 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → ¬ T {4, 6, 9} → False := by
  intro a191 n107
  exact n107 (h.down {0, 4, 6, 9} {4, 6, 9} a191 (by decide) (by decide))

theorem c1594 (h : TenSystem T Q) :
    Q {0, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 6, 8, 9} → False := by
  intro a191 n247 n282 n302 n318 n323 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 6, 9} {4, 6, 9} a191 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n247 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 9} = {2, 4, 6, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n323 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1596 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 6, 8, 9} → False := by
  intro a247 n191 n282 n302 n318 n323 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 6, 9} {4, 6, 9} a247 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n191 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 9} = {0, 4, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n282 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 9} = {2, 4, 6, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n323 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1597 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ T {4, 6, 9} → False := by
  intro a282 n107
  exact n107 (h.down {2, 4, 6, 9} {4, 6, 9} a282 (by decide) (by decide))

theorem c1598 (h : TenSystem T Q) :
    Q {2, 4, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 6, 8, 9} → False := by
  intro a282 n191 n247 n302 n318 n323 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 6, 9} {4, 6, 9} a282 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n191 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 9} = {0, 4, 6, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n323 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1599 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {4, 6, 9} → False := by
  intro a302 n107
  exact n107 (h.down {3, 4, 6, 9} {4, 6, 9} a302 (by decide) (by decide))

theorem c1600 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ Q {0, 4, 6, 9} → ¬ Q {1, 4, 6, 9} → ¬ Q {2, 4, 6, 9} → ¬ Q {4, 5, 6, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 6, 8, 9} → False := by
  intro a302 n191 n247 n282 n318 n323 n324
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 9} {4, 6, 9} a302 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n191 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 6, 9} = {0, 4, 6, 9} by decide)) hS)
  · exact n247 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 6, 9} = {1, 4, 6, 9} by decide)) hS)
  · exact n282 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 6, 9} = {2, 4, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n318 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 6, 9} = {4, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n323 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 6, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 6, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1608 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → ¬ T {4, 7, 8} → False := by
  intro a192 n108
  exact n108 (h.down {0, 4, 7, 8} {4, 7, 8} a192 (by decide) (by decide))

theorem c1612 (h : TenSystem T Q) :
    Q {2, 4, 7, 8} → ¬ T {4, 7, 8} → False := by
  intro a283 n108
  exact n108 (h.down {2, 4, 7, 8} {4, 7, 8} a283 (by decide) (by decide))

theorem c1614 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → ¬ T {4, 7, 8} → False := by
  intro a303 n108
  exact n108 (h.down {3, 4, 7, 8} {4, 7, 8} a303 (by decide) (by decide))

theorem c1622 (h : TenSystem T Q) :
    T {4, 7, 9} → ¬ Q {0, 4, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a109 n193 n249 n284 n304 n320 n323 n325
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 7, 9} a109
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n193 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 7, 9} = {0, 4, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 7, 9} = {2, 4, 7, 9} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n320 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n325 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 7, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1623 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {4, 7, 9} → False := by
  intro a193 n109
  exact n109 (h.down {0, 4, 7, 9} {4, 7, 9} a193 (by decide) (by decide))

theorem c1624 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a193 n249 n284 n304 n320 n323 n325
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 7, 9} {4, 7, 9} a193 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n249 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 7, 9} = {2, 4, 7, 9} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n320 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n325 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 7, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1625 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {4, 7, 9} → False := by
  intro a249 n109
  exact n109 (h.down {1, 4, 7, 9} {4, 7, 9} a249 (by decide) (by decide))

theorem c1626 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ Q {0, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a249 n193 n284 n304 n320 n323 n325
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 4, 7, 9} {4, 7, 9} a249 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n193 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 7, 9} = {0, 4, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n284 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 7, 9} = {2, 4, 7, 9} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n320 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n325 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 7, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1627 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {4, 7, 9} → False := by
  intro a284 n109
  exact n109 (h.down {2, 4, 7, 9} {4, 7, 9} a284 (by decide) (by decide))

theorem c1628 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ Q {0, 4, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a284 n193 n249 n304 n320 n323 n325
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 7, 9} {4, 7, 9} a284 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n193 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 7, 9} = {0, 4, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n320 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n325 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 7, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1629 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {4, 7, 9} → False := by
  intro a304 n109
  exact n109 (h.down {3, 4, 7, 9} {4, 7, 9} a304 (by decide) (by decide))

theorem c1630 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ Q {0, 4, 7, 9} → ¬ Q {1, 4, 7, 9} → ¬ Q {2, 4, 7, 9} → ¬ Q {4, 5, 7, 9} → ¬ Q {4, 6, 7, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a304 n193 n249 n284 n320 n323 n325
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 7, 9} {4, 7, 9} a304 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n193 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 7, 9} = {0, 4, 7, 9} by decide)) hS)
  · exact n249 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 7, 9} = {1, 4, 7, 9} by decide)) hS)
  · exact n284 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 7, 9} = {2, 4, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n320 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 7, 9} = {4, 5, 7, 9} by decide)) hS)
  · exact n323 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 7, 9} = {4, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n325 (Eq.mp (congrArg Q (show insert (8 : Labels) {4, 7, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1637 (h : TenSystem T Q) :
    T {4, 8, 9} → ¬ Q {0, 4, 8, 9} → ¬ Q {1, 4, 8, 9} → ¬ Q {2, 4, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a110 n194 n250 n285 n305 n321 n324 n325
  obtain ⟨S, hS, hUS⟩ := h.pure {4, 8, 9} a110
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n194 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 8, 9} = {0, 4, 8, 9} by decide)) hS)
  · exact n250 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 8, 9} = {1, 4, 8, 9} by decide)) hS)
  · exact n285 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 8, 9} = {2, 4, 8, 9} by decide)) hS)
  · exact n305 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n325 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1638 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ T {4, 8, 9} → False := by
  intro a194 n110
  exact n110 (h.down {0, 4, 8, 9} {4, 8, 9} a194 (by decide) (by decide))

theorem c1639 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ Q {1, 4, 8, 9} → ¬ Q {2, 4, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a194 n250 n285 n305 n321 n324 n325
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 4, 8, 9} {4, 8, 9} a194 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n250 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 8, 9} = {1, 4, 8, 9} by decide)) hS)
  · exact n285 (Eq.mp (congrArg Q (show insert (2 : Labels) {4, 8, 9} = {2, 4, 8, 9} by decide)) hS)
  · exact n305 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n325 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1643 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → ¬ Q {0, 4, 8, 9} → ¬ Q {1, 4, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {4, 5, 8, 9} → ¬ Q {4, 6, 8, 9} → ¬ Q {4, 7, 8, 9} → False := by
  intro a285 n194 n250 n305 n321 n324 n325
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 8, 9} {4, 8, 9} a285 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {4, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n194 (Eq.mp (congrArg Q (show insert (0 : Labels) {4, 8, 9} = {0, 4, 8, 9} by decide)) hS)
  · exact n250 (Eq.mp (congrArg Q (show insert (1 : Labels) {4, 8, 9} = {1, 4, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (3 : Labels) {4, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n321 (Eq.mp (congrArg Q (show insert (5 : Labels) {4, 8, 9} = {4, 5, 8, 9} by decide)) hS)
  · exact n324 (Eq.mp (congrArg Q (show insert (6 : Labels) {4, 8, 9} = {4, 6, 8, 9} by decide)) hS)
  · exact n325 (Eq.mp (congrArg Q (show insert (7 : Labels) {4, 8, 9} = {4, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases035
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases035.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c9181 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {2, 5, 6} → T {5, 6, 7} → T {5, 6, 9} → False := by
  intro a173 a76 a111 a113
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {5, 6} {2, 7, 9} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 6} = {5, 6, 9} by decide)) a113)

theorem c9189 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {2, 5, 7} → T {5, 6, 7} → T {5, 7, 9} → False := by
  intro a173 a77 a111 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {5, 7} {2, 6, 9} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 7} = {2, 5, 7} by decide)) a77)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) a115)

theorem c9203 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {1, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a173 a59 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {6, 7} {1, 5, 9} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c9205 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {2, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a173 a80 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {6, 7} {2, 5, 9} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c9215 (h : TenSystem T Q) :
    Q {0, 3, 4, 8} → T {1, 7, 9} → T {2, 7, 9} → T {5, 7, 9} → False := by
  intro a173 a63 a84 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 8} {7, 9} {1, 2, 5} a173 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 9} = {5, 7, 9} by decide)) a115)

theorem c9222 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 2, 5} → ¬ T {6, 7, 8} → False := by
  intro a174 n39 n117
  have hc := h.complementary {0, 3, 4, 9} {1, 2, 5} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 2, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact n39 (hc.mpr n117)

theorem c9223 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {1, 2, 5} → T {6, 7, 8} → False := by
  intro a174 a39 a117
  have hc := h.complementary {0, 3, 4, 9} {1, 2, 5} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 2, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a39 a117

theorem c9224 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 2, 6} → ¬ T {5, 7, 8} → False := by
  intro a174 n40 n114
  have hc := h.complementary {0, 3, 4, 9} {1, 2, 6} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n114)

theorem c9226 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 2, 7} → ¬ T {5, 6, 8} → False := by
  intro a174 n41 n112
  have hc := h.complementary {0, 3, 4, 9} {1, 2, 7} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 2, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n112)

theorem c9228 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 2, 8} → ¬ T {5, 6, 7} → False := by
  intro a174 n42 n111
  have hc := h.complementary {0, 3, 4, 9} {1, 2, 8} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 2, 8} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n111)

theorem c9235 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {1, 5, 8} → T {2, 6, 7} → False := by
  intro a174 a57 a80
  have hc := h.complementary {0, 3, 4, 9} {1, 5, 8} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a57 a80

theorem c9237 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {1, 6, 7} → T {2, 5, 8} → False := by
  intro a174 a59 a78
  have hc := h.complementary {0, 3, 4, 9} {1, 6, 7} a174 (by decide) (by decide)
  have he : ( {0, 3, 4, 9} : Finset Labels)ᶜ \ {1, 6, 7} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a59 a78

theorem c9273 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {1, 5, 7} → T {1, 6, 7} → T {1, 7, 8} → False := by
  intro a174 a56 a59 a62
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 9} {1, 7} {5, 6, 8} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 7} = {1, 7, 8} by decide)) a62)

theorem c9291 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {1, 2, 6} → T {2, 5, 6} → T {2, 6, 7} → False := by
  intro a174 a40 a76 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 9} {2, 6} {1, 5, 7} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

theorem c9318 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 5, 6} → ¬ T {5, 6, 7} → ¬ T {5, 6, 8} → False := by
  intro a174 n55 n111 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 4, 9} {5, 6} {1, 7, 8} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n55 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c9320 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {2, 5, 6} → ¬ T {5, 6, 7} → ¬ T {5, 6, 8} → False := by
  intro a174 n76 n111 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 4, 9} {5, 6} {2, 7, 8} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n76 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c9330 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a174 n57 n78 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 4, 9} {5, 8} {1, 2, 6} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c9333 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {1, 5, 8} → T {2, 5, 8} → T {5, 7, 8} → False := by
  intro a174 a57 a78 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 9} {5, 8} {1, 2, 7} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c9342 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → ¬ T {1, 6, 7} → ¬ T {5, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a174 n59 n111 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 4, 9} {6, 7} {1, 5, 8} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c9361 (h : TenSystem T Q) :
    Q {0, 3, 4, 9} → T {2, 7, 8} → T {5, 7, 8} → T {6, 7, 8} → False := by
  intro a174 a83 a114 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 4, 9} {7, 8} {2, 5, 6} a174 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 8} = {2, 7, 8} by decide)) a83)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) a114)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) a117)

theorem c9362 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → ¬ T {1, 2, 4} → ¬ T {7, 8, 9} → False := by
  intro a175 n38 n120
  have hc := h.complementary {0, 3, 5, 6} {1, 2, 4} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 2, 4} = {7, 8, 9} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n120)

theorem c9363 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → T {1, 2, 4} → T {7, 8, 9} → False := by
  intro a175 a38 a120
  have hc := h.complementary {0, 3, 5, 6} {1, 2, 4} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 2, 4} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a38 a120

theorem c9364 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → ¬ T {1, 2, 7} → ¬ T {4, 8, 9} → False := by
  intro a175 n41 n110
  have hc := h.complementary {0, 3, 5, 6} {1, 2, 7} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n110)

theorem c9365 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → T {1, 2, 7} → T {4, 8, 9} → False := by
  intro a175 a41 a110
  have hc := h.complementary {0, 3, 5, 6} {1, 2, 7} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a41 a110

theorem c9366 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → ¬ T {1, 2, 8} → ¬ T {4, 7, 9} → False := by
  intro a175 n42 n109
  have hc := h.complementary {0, 3, 5, 6} {1, 2, 8} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 2, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n109)

theorem c9373 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → T {1, 4, 8} → T {2, 7, 9} → False := by
  intro a175 a53 a84
  have hc := h.complementary {0, 3, 5, 6} {1, 4, 8} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 4, 8} = {2, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a53 a84

theorem c9379 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → T {1, 7, 9} → T {2, 4, 8} → False := by
  intro a175 a63 a74
  have hc := h.complementary {0, 3, 5, 6} {1, 7, 9} a175 (by decide) (by decide)
  have he : ( {0, 3, 5, 6} : Finset Labels)ᶜ \ {1, 7, 9} = {2, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a63 a74

theorem c9477 (h : TenSystem T Q) :
    Q {0, 3, 5, 6} → T {2, 4, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a175 a75 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 6} {4, 9} {2, 7, 8} a175 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c9503 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → T {1, 2, 4} → T {6, 8, 9} → False := by
  intro a176 a38 a119
  have hc := h.complementary {0, 3, 5, 7} {1, 2, 4} a176 (by decide) (by decide)
  have he : ( {0, 3, 5, 7} : Finset Labels)ᶜ \ {1, 2, 4} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a38 a119

theorem c9506 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → ¬ T {1, 2, 8} → ¬ T {4, 6, 9} → False := by
  intro a176 n42 n107
  have hc := h.complementary {0, 3, 5, 7} {1, 2, 8} a176 (by decide) (by decide)
  have he : ( {0, 3, 5, 7} : Finset Labels)ᶜ \ {1, 2, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n42 (hc.mpr n107)

theorem c9508 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → ¬ T {1, 2, 9} → ¬ T {4, 6, 8} → False := by
  intro a176 n43 n106
  have hc := h.complementary {0, 3, 5, 7} {1, 2, 9} a176 (by decide) (by decide)
  have he : ( {0, 3, 5, 7} : Finset Labels)ᶜ \ {1, 2, 9} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n43 (hc.mpr n106)

theorem c9517 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → T {1, 6, 8} → T {2, 4, 9} → False := by
  intro a176 a60 a75
  have hc := h.complementary {0, 3, 5, 7} {1, 6, 8} a176 (by decide) (by decide)
  have he : ( {0, 3, 5, 7} : Finset Labels)ᶜ \ {1, 6, 8} = {2, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a60 a75

theorem c9521 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → T {1, 8, 9} → T {2, 4, 6} → False := by
  intro a176 a64 a72
  have hc := h.complementary {0, 3, 5, 7} {1, 8, 9} a176 (by decide) (by decide)
  have he : ( {0, 3, 5, 7} : Finset Labels)ᶜ \ {1, 8, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a64 a72

theorem c9524 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → ¬ T {1, 2, 4} → ¬ T {1, 2, 6} → ¬ T {1, 2, 9} → False := by
  intro a176 n38 n40 n43
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 5, 7} {1, 2} {4, 6, 9} a176 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n38 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) ht)
  · exact n40 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) ht)

theorem c9573 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → T {1, 2, 6} → T {2, 4, 6} → T {2, 6, 9} → False := by
  intro a176 a40 a72 a82
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 7} {2, 6} {1, 4, 9} a176 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) a82)

theorem c9615 (h : TenSystem T Q) :
    Q {0, 3, 5, 7} → T {1, 4, 9} → T {4, 6, 9} → T {4, 8, 9} → False := by
  intro a176 a54 a107 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 7} {4, 9} {1, 6, 8} a176 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c9642 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 4} → ¬ T {6, 7, 9} → False := by
  intro a177 n38 n118
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 4} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 4} = {6, 7, 9} := by decide
  rw [he] at hc
  exact n38 (hc.mpr n118)

theorem c9644 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 6} → ¬ T {4, 7, 9} → False := by
  intro a177 n40 n109
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 6} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n109)

theorem c9645 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 2, 6} → T {4, 7, 9} → False := by
  intro a177 a40 a109
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 6} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a40 a109

theorem c9646 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 7} → ¬ T {4, 6, 9} → False := by
  intro a177 n41 n107
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 7} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n107)

theorem c9647 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 2, 7} → T {4, 6, 9} → False := by
  intro a177 a41 a107
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 7} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a41 a107

theorem c9648 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 9} → ¬ T {4, 6, 7} → False := by
  intro a177 n43 n105
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 9} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n43 (hc.mpr n105)

theorem c9649 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 2, 9} → T {4, 6, 7} → False := by
  intro a177 a43 a105
  have hc := h.complementary {0, 3, 5, 8} {1, 2, 9} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 2, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a43 a105

theorem c9651 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 4, 6} → T {2, 7, 9} → False := by
  intro a177 a51 a84
  have hc := h.complementary {0, 3, 5, 8} {1, 4, 6} a177 (by decide) (by decide)
  have he : ( {0, 3, 5, 8} : Finset Labels)ᶜ \ {1, 4, 6} = {2, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a51 a84

theorem c9665 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 2, 4} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a177 a38 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {1, 2} {4, 6, 9} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c9710 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 6} → ¬ T {2, 4, 6} → ¬ T {2, 6, 7} → False := by
  intro a177 n40 n72 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 5, 8} {2, 6} {1, 4, 7} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n40 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)

theorem c9730 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {1, 2, 9} → ¬ T {2, 6, 9} → ¬ T {2, 7, 9} → False := by
  intro a177 n43 n82 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 3, 5, 8} {2, 9} {1, 6, 7} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n43 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) ht)

theorem c9735 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → T {1, 4, 6} → T {2, 4, 6} → T {4, 6, 7} → False := by
  intro a177 a51 a72 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 3, 5, 8} {4, 6} {1, 2, 7} a177 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases040
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases040.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c11875 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → T {1, 6, 9} → T {2, 6, 9} → T {3, 6, 9} → False := by
  intro a192 a61 a82 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 8} {6, 9} {1, 2, 3} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 9} = {3, 6, 9} by decide)) a97)

theorem c11880 (h : TenSystem T Q) :
    Q {0, 4, 7, 8} → ¬ T {2, 6, 9} → ¬ T {3, 6, 9} → ¬ T {5, 6, 9} → False := by
  intro a192 n82 n97 n113
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 8} {6, 9} {2, 3, 5} a192 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n82 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) ht)
  · exact n97 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 9} = {3, 6, 9} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) ht)

theorem c11883 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 2, 3} → T {5, 6, 8} → False := by
  intro a193 a37 a112
  have hc := h.complementary {0, 4, 7, 9} {1, 2, 3} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a37 a112

theorem c11886 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 2, 6} → ¬ T {3, 5, 8} → False := by
  intro a193 n40 n93
  have hc := h.complementary {0, 4, 7, 9} {1, 2, 6} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n93)

theorem c11890 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 3, 5} → ¬ T {2, 6, 8} → False := by
  intro a193 n45 n81
  have hc := h.complementary {0, 4, 7, 9} {1, 3, 5} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 3, 5} = {2, 6, 8} := by decide
  rw [he] at hc
  exact n45 (hc.mpr n81)

theorem c11892 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 3, 6} → ¬ T {2, 5, 8} → False := by
  intro a193 n46 n78
  have hc := h.complementary {0, 4, 7, 9} {1, 3, 6} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {2, 5, 8} := by decide
  rw [he] at hc
  exact n46 (hc.mpr n78)

theorem c11893 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 3, 6} → T {2, 5, 8} → False := by
  intro a193 a46 a78
  have hc := h.complementary {0, 4, 7, 9} {1, 3, 6} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a46 a78

theorem c11894 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 3, 8} → ¬ T {2, 5, 6} → False := by
  intro a193 n48 n76
  have hc := h.complementary {0, 4, 7, 9} {1, 3, 8} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 3, 8} = {2, 5, 6} := by decide
  rw [he] at hc
  exact n48 (hc.mpr n76)

theorem c11898 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 5, 8} → ¬ T {2, 3, 6} → False := by
  intro a193 n57 n67
  have hc := h.complementary {0, 4, 7, 9} {1, 5, 8} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 6} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n67)

theorem c11899 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 5, 8} → T {2, 3, 6} → False := by
  intro a193 a57 a67
  have hc := h.complementary {0, 4, 7, 9} {1, 5, 8} a193 (by decide) (by decide)
  have he : ( {0, 4, 7, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {2, 3, 6} := by decide
  rw [he] at hc
  exact hc.mp a57 a67

theorem c11903 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 2, 3} → T {1, 2, 5} → T {1, 2, 6} → False := by
  intro a193 a37 a39 a40
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 9} {1, 2} {3, 5, 6} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 2} = {1, 2, 5} by decide)) a39)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)

theorem c11911 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 6} → False := by
  intro a193 a37 a45 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 9} {1, 3} {2, 5, 6} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c11915 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 8} → False := by
  intro a193 a37 a46 a48
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 9} {1, 3} {2, 6, 8} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)

theorem c11930 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 2, 6} → ¬ T {1, 5, 6} → ¬ T {1, 6, 8} → False := by
  intro a193 n40 n55 n60
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 9} {1, 6} {2, 5, 8} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n40 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 6} = {1, 2, 6} by decide)) ht)
  · exact n55 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 6} = {1, 5, 6} by decide)) ht)
  · exact n60 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 6} = {1, 6, 8} by decide)) ht)

theorem c11932 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 3, 6} → ¬ T {1, 5, 6} → ¬ T {1, 6, 8} → False := by
  intro a193 n46 n55 n60
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 9} {1, 6} {3, 5, 8} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) ht)
  · exact n55 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 6} = {1, 5, 6} by decide)) ht)
  · exact n60 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 6} = {1, 6, 8} by decide)) ht)

theorem c11933 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 3, 6} → T {1, 5, 6} → T {1, 6, 8} → False := by
  intro a193 a46 a55 a60
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 9} {1, 6} {3, 5, 8} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 6} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 6} = {1, 6, 8} by decide)) a60)

theorem c11963 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 2, 6} → T {2, 5, 6} → T {2, 6, 8} → False := by
  intro a193 a40 a76 a81
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 9} {2, 6} {1, 5, 8} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 6} = {2, 6, 8} by decide)) a81)

theorem c11982 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 5, 6} → False := by
  intro a193 n46 n67 n91
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 9} {3, 6} {1, 2, 5} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n91 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 6} = {3, 5, 6} by decide)) ht)

theorem c11984 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 3, 6} → ¬ T {2, 3, 6} → ¬ T {3, 6, 8} → False := by
  intro a193 n46 n67 n96
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 9} {3, 6} {1, 2, 8} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 6} = {2, 3, 6} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 6} = {3, 6, 8} by decide)) ht)

theorem c12007 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → T {1, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a193 a57 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 7, 9} {5, 8} {1, 2, 3} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c12010 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a193 n57 n93 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 9} {5, 8} {1, 3, 6} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c12012 (h : TenSystem T Q) :
    Q {0, 4, 7, 9} → ¬ T {2, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a193 n78 n93 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 7, 9} {5, 8} {2, 3, 6} a193 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c12023 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 2, 3} → T {5, 6, 7} → False := by
  intro a194 a37 a111
  have hc := h.complementary {0, 4, 8, 9} {1, 2, 3} a194 (by decide) (by decide)
  have he : ( {0, 4, 8, 9} : Finset Labels)ᶜ \ {1, 2, 3} = {5, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a37 a111

theorem c12026 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ T {1, 2, 6} → ¬ T {3, 5, 7} → False := by
  intro a194 n40 n92
  have hc := h.complementary {0, 4, 8, 9} {1, 2, 6} a194 (by decide) (by decide)
  have he : ( {0, 4, 8, 9} : Finset Labels)ᶜ \ {1, 2, 6} = {3, 5, 7} := by decide
  rw [he] at hc
  exact n40 (hc.mpr n92)

theorem c12031 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 3, 5} → T {2, 6, 7} → False := by
  intro a194 a45 a80
  have hc := h.complementary {0, 4, 8, 9} {1, 3, 5} a194 (by decide) (by decide)
  have he : ( {0, 4, 8, 9} : Finset Labels)ᶜ \ {1, 3, 5} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a45 a80

theorem c12033 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 3, 6} → T {2, 5, 7} → False := by
  intro a194 a46 a77
  have hc := h.complementary {0, 4, 8, 9} {1, 3, 6} a194 (by decide) (by decide)
  have he : ( {0, 4, 8, 9} : Finset Labels)ᶜ \ {1, 3, 6} = {2, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a46 a77

theorem c12035 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 3, 7} → T {2, 5, 6} → False := by
  intro a194 a47 a76
  have hc := h.complementary {0, 4, 8, 9} {1, 3, 7} a194 (by decide) (by decide)
  have he : ( {0, 4, 8, 9} : Finset Labels)ᶜ \ {1, 3, 7} = {2, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a47 a76

theorem c12051 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 6} → False := by
  intro a194 a37 a45 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 8, 9} {1, 3} {2, 5, 6} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c12053 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 2, 3} → T {1, 3, 5} → T {1, 3, 7} → False := by
  intro a194 a37 a45 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 8, 9} {1, 3} {2, 5, 7} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c12055 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 2, 3} → T {1, 3, 6} → T {1, 3, 7} → False := by
  intro a194 a37 a46 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 8, 9} {1, 3} {2, 6, 7} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c12092 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ T {1, 2, 5} → ¬ T {2, 3, 5} → ¬ T {2, 5, 7} → False := by
  intro a194 n39 n66 n77
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 8, 9} {2, 5} {1, 3, 7} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n39 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 5} = {1, 2, 5} by decide)) ht)
  · exact n66 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 5} = {2, 3, 5} by decide)) ht)
  · exact n77 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 5} = {2, 5, 7} by decide)) ht)

theorem c12103 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 2, 6} → T {2, 5, 6} → T {2, 6, 7} → False := by
  intro a194 a40 a76 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 8, 9} {2, 6} {1, 5, 7} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 6} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

theorem c12108 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → ¬ T {1, 2, 7} → ¬ T {2, 3, 7} → ¬ T {2, 6, 7} → False := by
  intro a194 n41 n68 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 4, 8, 9} {2, 7} {1, 3, 6} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n41 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) ht)

theorem c12139 (h : TenSystem T Q) :
    Q {0, 4, 8, 9} → T {1, 5, 6} → T {2, 5, 6} → T {3, 5, 6} → False := by
  intro a194 a55 a76 a91
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 4, 8, 9} {5, 6} {1, 2, 3} a194 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 6} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) a91)

theorem c12163 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → T {1, 2, 3} → T {4, 8, 9} → False := by
  intro a195 a37 a110
  have hc := h.complementary {0, 5, 6, 7} {1, 2, 3} a195 (by decide) (by decide)
  have he : ( {0, 5, 6, 7} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a110

theorem c12185 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → T {1, 2, 3} → T {1, 2, 4} → T {1, 2, 9} → False := by
  intro a195 a37 a38 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 7} {1, 2} {3, 4, 9} a195 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 2} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 2} = {1, 2, 4} by decide)) a38)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c12193 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → T {1, 2, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a195 a37 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 7} {1, 3} {2, 4, 9} a195 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c12195 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → T {1, 2, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a195 a37 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 7} {1, 3} {2, 8, 9} a195 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 3} = {1, 2, 3} by decide)) a37)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c12217 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → T {1, 2, 9} → T {1, 3, 9} → T {1, 8, 9} → False := by
  intro a195 a43 a49 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 7} {1, 9} {2, 3, 8} a195 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c12249 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → T {1, 2, 9} → T {2, 3, 9} → T {2, 8, 9} → False := by
  intro a195 a43 a70 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 5, 6, 7} {2, 9} {1, 3, 8} a195 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c12270 (h : TenSystem T Q) :
    Q {0, 5, 6, 7} → ¬ T {1, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 4, 9} → False := by
  intro a195 n49 n70 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 5, 6, 7} {3, 9} {1, 2, 4} a195 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) ht)

theorem c12303 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 3} → T {4, 7, 9} → False := by
  intro a196 a37 a109
  have hc := h.complementary {0, 5, 6, 8} {1, 2, 3} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 2, 3} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a37 a109

theorem c12305 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 4} → T {3, 7, 9} → False := by
  intro a196 a38 a99
  have hc := h.complementary {0, 5, 6, 8} {1, 2, 4} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 2, 4} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a38 a99

theorem c12306 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 2, 7} → ¬ T {3, 4, 9} → False := by
  intro a196 n41 n90
  have hc := h.complementary {0, 5, 6, 8} {1, 2, 7} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 2, 7} = {3, 4, 9} := by decide
  rw [he] at hc
  exact n41 (hc.mpr n90)

theorem c12309 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → T {1, 2, 9} → T {3, 4, 7} → False := by
  intro a196 a43 a88
  have hc := h.complementary {0, 5, 6, 8} {1, 2, 9} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 2, 9} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a43 a88

theorem c12310 (h : TenSystem T Q) :
    Q {0, 5, 6, 8} → ¬ T {1, 3, 4} → ¬ T {2, 7, 9} → False := by
  intro a196 n44 n84
  have hc := h.complementary {0, 5, 6, 8} {1, 3, 4} a196 (by decide) (by decide)
  have he : ( {0, 5, 6, 8} : Finset Labels)ᶜ \ {1, 3, 4} = {2, 7, 9} := by decide
  rw [he] at hc
  exact n44 (hc.mpr n84)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases055
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases055.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c19282 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a245 n29 n93 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 7} {5, 8} {0, 3, 9} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

theorem c19303 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 2, 3} → T {5, 7, 9} → False := by
  intro a246 a9 a115
  have hc := h.complementary {1, 4, 6, 8} {0, 2, 3} a246 (by decide) (by decide)
  have he : ( {1, 4, 6, 8} : Finset Labels)ᶜ \ {0, 2, 3} = {5, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a115

theorem c19309 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 2, 9} → T {3, 5, 7} → False := by
  intro a246 a15 a92
  have hc := h.complementary {1, 4, 6, 8} {0, 2, 9} a246 (by decide) (by decide)
  have he : ( {1, 4, 6, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {3, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a15 a92

theorem c19316 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ T {0, 5, 7} → ¬ T {2, 3, 9} → False := by
  intro a246 n28 n70
  have hc := h.complementary {1, 4, 6, 8} {0, 5, 7} a246 (by decide) (by decide)
  have he : ( {1, 4, 6, 8} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n28 (hc.mpr n70)

theorem c19317 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 5, 7} → T {2, 3, 9} → False := by
  intro a246 a28 a70
  have hc := h.complementary {1, 4, 6, 8} {0, 5, 7} a246 (by decide) (by decide)
  have he : ( {1, 4, 6, 8} : Finset Labels)ᶜ \ {0, 5, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a28 a70

theorem c19320 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ T {0, 7, 9} → ¬ T {2, 3, 5} → False := by
  intro a246 n35 n66
  have hc := h.complementary {1, 4, 6, 8} {0, 7, 9} a246 (by decide) (by decide)
  have he : ( {1, 4, 6, 8} : Finset Labels)ᶜ \ {0, 7, 9} = {2, 3, 5} := by decide
  rw [he] at hc
  exact n35 (hc.mpr n66)

theorem c19323 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 2, 3} → T {0, 2, 5} → T {0, 2, 7} → False := by
  intro a246 a9 a11 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 8} {0, 2} {3, 5, 7} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c19325 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 2, 3} → T {0, 2, 5} → T {0, 2, 9} → False := by
  intro a246 a9 a11 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 8} {0, 2} {3, 5, 9} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c19357 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 2, 9} → T {0, 3, 9} → T {0, 7, 9} → False := by
  intro a246 a15 a21 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 8} {0, 9} {2, 3, 7} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c19365 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 2, 3} → T {2, 3, 5} → T {2, 3, 9} → False := by
  intro a246 a9 a66 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 8} {2, 3} {0, 5, 9} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 3} = {2, 3, 5} by decide)) a66)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c19413 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 3, 9} → T {2, 3, 9} → T {3, 7, 9} → False := by
  intro a246 a21 a70 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 8} {3, 9} {0, 2, 7} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c19422 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → ¬ T {0, 5, 7} → ¬ T {3, 5, 7} → ¬ T {5, 7, 9} → False := by
  intro a246 n28 n92 n115
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 8} {5, 7} {0, 3, 9} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n28 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 7} = {0, 5, 7} by decide)) ht)
  · exact n92 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 7} = {3, 5, 7} by decide)) ht)
  · exact n115 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) ht)

theorem c19435 (h : TenSystem T Q) :
    Q {1, 4, 6, 8} → T {0, 7, 9} → T {2, 7, 9} → T {3, 7, 9} → False := by
  intro a246 a35 a84 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 8} {7, 9} {0, 2, 3} a246 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) a99)

theorem c19449 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → T {0, 2, 8} → T {3, 5, 7} → False := by
  intro a247 a14 a92
  have hc := h.complementary {1, 4, 6, 9} {0, 2, 8} a247 (by decide) (by decide)
  have he : ( {1, 4, 6, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {3, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a14 a92

theorem c19459 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → T {0, 5, 8} → T {2, 3, 7} → False := by
  intro a247 a29 a68
  have hc := h.complementary {1, 4, 6, 9} {0, 5, 8} a247 (by decide) (by decide)
  have he : ( {1, 4, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a68

theorem c19463 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → T {0, 2, 3} → T {0, 2, 5} → T {0, 2, 7} → False := by
  intro a247 a9 a11 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 9} {0, 2} {3, 5, 7} a247 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c19475 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → T {0, 2, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a247 a9 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 9} {0, 3} {2, 7, 8} a247 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c19536 (h : TenSystem T Q) :
    Q {1, 4, 6, 9} → ¬ T {0, 3, 5} → ¬ T {2, 3, 5} → ¬ T {3, 5, 8} → False := by
  intro a247 n17 n66 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 9} {3, 5} {0, 2, 8} a247 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 5} = {0, 3, 5} by decide)) ht)
  · exact n66 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 5} = {2, 3, 5} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 5} = {3, 5, 8} by decide)) ht)

theorem c19583 (h : TenSystem T Q) :
    Q {1, 4, 7, 8} → T {0, 2, 3} → T {5, 6, 9} → False := by
  intro a248 a9 a113
  have hc := h.complementary {1, 4, 7, 8} {0, 2, 3} a248 (by decide) (by decide)
  have he : ( {1, 4, 7, 8} : Finset Labels)ᶜ \ {0, 2, 3} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a113

theorem c19584 (h : TenSystem T Q) :
    Q {1, 4, 7, 8} → ¬ T {0, 2, 5} → ¬ T {3, 6, 9} → False := by
  intro a248 n11 n97
  have hc := h.complementary {1, 4, 7, 8} {0, 2, 5} a248 (by decide) (by decide)
  have he : ( {1, 4, 7, 8} : Finset Labels)ᶜ \ {0, 2, 5} = {3, 6, 9} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n97)

theorem c19597 (h : TenSystem T Q) :
    Q {1, 4, 7, 8} → T {0, 5, 6} → T {2, 3, 9} → False := by
  intro a248 a27 a70
  have hc := h.complementary {1, 4, 7, 8} {0, 5, 6} a248 (by decide) (by decide)
  have he : ( {1, 4, 7, 8} : Finset Labels)ᶜ \ {0, 5, 6} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a27 a70

theorem c19723 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 2, 3} → T {5, 6, 8} → False := by
  intro a249 a9 a112
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 3} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a9 a112

theorem c19724 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 2, 5} → ¬ T {3, 6, 8} → False := by
  intro a249 n11 n96
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 5} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {3, 6, 8} := by decide
  rw [he] at hc
  exact n11 (hc.mpr n96)

theorem c19725 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 2, 5} → T {3, 6, 8} → False := by
  intro a249 a11 a96
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 5} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 5} = {3, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a11 a96

theorem c19726 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 2, 6} → ¬ T {3, 5, 8} → False := by
  intro a249 n12 n93
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 6} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n93)

theorem c19727 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 2, 6} → T {3, 5, 8} → False := by
  intro a249 a12 a93
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 6} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 6} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a12 a93

theorem c19728 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 2, 8} → ¬ T {3, 5, 6} → False := by
  intro a249 n14 n91
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 8} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {3, 5, 6} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n91)

theorem c19729 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 2, 8} → T {3, 5, 6} → False := by
  intro a249 a14 a91
  have hc := h.complementary {1, 4, 7, 9} {0, 2, 8} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 2, 8} = {3, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a14 a91

theorem c19731 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 3, 5} → T {2, 6, 8} → False := by
  intro a249 a17 a81
  have hc := h.complementary {1, 4, 7, 9} {0, 3, 5} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {2, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a17 a81

theorem c19732 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 3, 6} → ¬ T {2, 5, 8} → False := by
  intro a249 n18 n78
  have hc := h.complementary {1, 4, 7, 9} {0, 3, 6} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {2, 5, 8} := by decide
  rw [he] at hc
  exact n18 (hc.mpr n78)

theorem c19735 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 3, 8} → T {2, 5, 6} → False := by
  intro a249 a20 a76
  have hc := h.complementary {1, 4, 7, 9} {0, 3, 8} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {2, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a20 a76

theorem c19738 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {2, 3, 6} → False := by
  intro a249 n29 n67
  have hc := h.complementary {1, 4, 7, 9} {0, 5, 8} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 6} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n67)

theorem c19739 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 5, 8} → T {2, 3, 6} → False := by
  intro a249 a29 a67
  have hc := h.complementary {1, 4, 7, 9} {0, 5, 8} a249 (by decide) (by decide)
  have he : ( {1, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 6} := by decide
  rw [he] at hc
  exact hc.mp a29 a67

theorem c19753 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 2, 3} → T {0, 3, 5} → T {0, 3, 8} → False := by
  intro a249 a9 a17 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 7, 9} {0, 3} {2, 5, 8} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c19773 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 3, 6} → T {0, 5, 6} → T {0, 6, 8} → False := by
  intro a249 a18 a27 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 7, 9} {0, 6} {3, 5, 8} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) a32)

theorem c19783 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 2, 3} → T {2, 3, 5} → T {2, 3, 6} → False := by
  intro a249 a9 a66 a67
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 7, 9} {2, 3} {0, 5, 6} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 3} = {2, 3, 5} by decide)) a66)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)

theorem c19798 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 2, 6} → ¬ T {2, 3, 6} → ¬ T {2, 5, 6} → False := by
  intro a249 n12 n67 n76
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 7, 9} {2, 6} {0, 3, 5} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) ht)
  · exact n76 (Eq.mp (congrArg T (show insert (5 : Labels) {2, 6} = {2, 5, 6} by decide)) ht)

theorem c19800 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 2, 6} → ¬ T {2, 3, 6} → ¬ T {2, 6, 8} → False := by
  intro a249 n12 n67 n81
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 7, 9} {2, 6} {0, 3, 8} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n67 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) ht)
  · exact n81 (Eq.mp (congrArg T (show insert (8 : Labels) {2, 6} = {2, 6, 8} by decide)) ht)

theorem c19842 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 5, 6} → ¬ T {3, 5, 6} → ¬ T {5, 6, 8} → False := by
  intro a249 n27 n91 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 7, 9} {5, 6} {0, 3, 8} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n91 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c19847 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → T {0, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a249 a29 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 7, 9} {5, 8} {0, 2, 3} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c19848 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a249 n29 n78 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 7, 9} {5, 8} {0, 2, 6} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c19850 (h : TenSystem T Q) :
    Q {1, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a249 n29 n93 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 7, 9} {5, 8} {0, 3, 6} a249 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c19880 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → ¬ T {0, 6, 7} → ¬ T {2, 3, 5} → False := by
  intro a250 n31 n66
  have hc := h.complementary {1, 4, 8, 9} {0, 6, 7} a250 (by decide) (by decide)
  have he : ( {1, 4, 8, 9} : Finset Labels)ᶜ \ {0, 6, 7} = {2, 3, 5} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n66)

theorem c19887 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 3} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a250 a9 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {0, 2} {3, 6, 7} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c19899 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 5} → T {0, 3, 5} → T {0, 5, 6} → False := by
  intro a250 a11 a17 a27
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {0, 5} {2, 3, 6} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 5} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 5} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 5} = {0, 5, 6} by decide)) a27)

theorem c19919 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 7} → T {0, 5, 7} → T {0, 6, 7} → False := by
  intro a250 a13 a28 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {0, 7} {2, 5, 6} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 7} = {0, 5, 7} by decide)) a28)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 7} = {0, 6, 7} by decide)) a31)

theorem c19941 (h : TenSystem T Q) :
    Q {1, 4, 8, 9} → T {0, 2, 6} → T {2, 3, 6} → T {2, 6, 7} → False := by
  intro a250 a12 a67 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 8, 9} {2, 6} {0, 3, 7} a250 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases063
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases063.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c23516 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {0, 7, 8} → ¬ T {1, 3, 9} → False := by
  intro a276 n34 n49
  have hc := h.complementary {2, 4, 5, 6} {0, 7, 8} a276 (by decide) (by decide)
  have he : ( {2, 4, 5, 6} : Finset Labels)ᶜ \ {0, 7, 8} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n34 (hc.mpr n49)

theorem c23521 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 8, 9} → T {1, 3, 7} → False := by
  intro a276 a36 a47
  have hc := h.complementary {2, 4, 5, 6} {0, 8, 9} a276 (by decide) (by decide)
  have he : ( {2, 4, 5, 6} : Finset Labels)ᶜ \ {0, 8, 9} = {1, 3, 7} := by decide
  rw [he] at hc
  exact hc.mp a36 a47

theorem c23531 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 1, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a276 a2 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 6} {0, 3} {1, 7, 8} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c23555 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 1, 9} → T {0, 3, 9} → T {0, 7, 9} → False := by
  intro a276 a8 a21 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 6} {0, 9} {1, 3, 7} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c23556 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {0, 1, 9} → ¬ T {0, 3, 9} → ¬ T {0, 8, 9} → False := by
  intro a276 n8 n21 n36
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 5, 6} {0, 9} {1, 3, 8} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) ht)
  · exact n21 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) ht)
  · exact n36 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) ht)

theorem c23565 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 1, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a276 a2 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 6} {1, 3} {0, 7, 9} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c23567 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → T {0, 1, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a276 a2 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 6} {1, 3} {0, 8, 9} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c23596 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {0, 3, 7} → ¬ T {1, 3, 7} → ¬ T {3, 7, 9} → False := by
  intro a276 n19 n47 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 5, 6} {3, 7} {0, 1, 9} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n19 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 7} = {0, 3, 7} by decide)) ht)
  · exact n47 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 7} = {1, 3, 7} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) ht)

theorem c23620 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {0, 7, 8} → ¬ T {1, 7, 8} → ¬ T {7, 8, 9} → False := by
  intro a276 n34 n62 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 5, 6} {7, 8} {0, 1, 9} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n34 (Eq.mp (congrArg T (show insert (0 : Labels) {7, 8} = {0, 7, 8} by decide)) ht)
  · exact n62 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 8} = {1, 7, 8} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) ht)

theorem c23622 (h : TenSystem T Q) :
    Q {2, 4, 5, 6} → ¬ T {0, 7, 8} → ¬ T {3, 7, 8} → ¬ T {7, 8, 9} → False := by
  intro a276 n34 n98 n120
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 5, 6} {7, 8} {0, 3, 9} a276 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n34 (Eq.mp (congrArg T (show insert (0 : Labels) {7, 8} = {0, 7, 8} by decide)) ht)
  · exact n98 (Eq.mp (congrArg T (show insert (3 : Labels) {7, 8} = {3, 7, 8} by decide)) ht)
  · exact n120 (Eq.mp (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) ht)

theorem c23650 (h : TenSystem T Q) :
    Q {2, 4, 5, 7} → ¬ T {0, 3, 6} → ¬ T {1, 8, 9} → False := by
  intro a277 n18 n64
  have hc := h.complementary {2, 4, 5, 7} {0, 3, 6} a277 (by decide) (by decide)
  have he : ( {2, 4, 5, 7} : Finset Labels)ᶜ \ {0, 3, 6} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n18 (hc.mpr n64)

theorem c23673 (h : TenSystem T Q) :
    Q {2, 4, 5, 7} → T {0, 1, 3} → T {0, 3, 6} → T {0, 3, 9} → False := by
  intro a277 a2 a18 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 7} {0, 3} {1, 6, 9} a277 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c23694 (h : TenSystem T Q) :
    Q {2, 4, 5, 7} → ¬ T {0, 1, 9} → ¬ T {0, 3, 9} → ¬ T {0, 6, 9} → False := by
  intro a277 n8 n21 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 5, 7} {0, 9} {1, 3, 6} a277 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) ht)
  · exact n21 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) ht)

theorem c23705 (h : TenSystem T Q) :
    Q {2, 4, 5, 7} → T {0, 1, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a277 a2 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 7} {1, 3} {0, 6, 9} a277 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c23707 (h : TenSystem T Q) :
    Q {2, 4, 5, 7} → T {0, 1, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a277 a2 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 7} {1, 3} {0, 8, 9} a277 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c23796 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → ¬ T {0, 6, 7} → ¬ T {1, 3, 9} → False := by
  intro a278 n31 n49
  have hc := h.complementary {2, 4, 5, 8} {0, 6, 7} a278 (by decide) (by decide)
  have he : ( {2, 4, 5, 8} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n49)

theorem c23813 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → T {0, 1, 3} → T {0, 3, 6} → T {0, 3, 9} → False := by
  intro a278 a2 a18 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 8} {0, 3} {1, 6, 9} a278 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c23815 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → T {0, 1, 3} → T {0, 3, 7} → T {0, 3, 9} → False := by
  intro a278 a2 a19 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 8} {0, 3} {1, 7, 9} a278 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c23820 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → ¬ T {0, 1, 6} → ¬ T {0, 3, 6} → ¬ T {0, 6, 9} → False := by
  intro a278 n5 n18 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 5, 8} {0, 6} {1, 3, 9} a278 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 6} = {0, 6, 9} by decide)) ht)

theorem c23845 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → T {0, 1, 3} → T {1, 3, 6} → T {1, 3, 9} → False := by
  intro a278 a2 a46 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 8} {1, 3} {0, 6, 9} a278 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c23847 (h : TenSystem T Q) :
    Q {2, 4, 5, 8} → T {0, 1, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a278 a2 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 8} {1, 3} {0, 7, 9} a278 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c23923 (h : TenSystem T Q) :
    Q {2, 4, 5, 9} → T {0, 1, 3} → T {6, 7, 8} → False := by
  intro a279 a2 a117
  have hc := h.complementary {2, 4, 5, 9} {0, 1, 3} a279 (by decide) (by decide)
  have he : ( {2, 4, 5, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a2 a117

theorem c23955 (h : TenSystem T Q) :
    Q {2, 4, 5, 9} → T {0, 1, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a279 a2 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 9} {0, 3} {1, 7, 8} a279 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c23983 (h : TenSystem T Q) :
    Q {2, 4, 5, 9} → T {0, 1, 3} → T {1, 3, 6} → T {1, 3, 7} → False := by
  intro a279 a2 a46 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 9} {1, 3} {0, 6, 7} a279 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c24039 (h : TenSystem T Q) :
    Q {2, 4, 5, 9} → T {0, 6, 7} → T {1, 6, 7} → T {3, 6, 7} → False := by
  intro a279 a31 a59 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 5, 9} {6, 7} {0, 1, 3} a279 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)

theorem c24063 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {5, 8, 9} → False := by
  intro a280 a2 a116
  have hc := h.complementary {2, 4, 6, 7} {0, 1, 3} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 1, 3} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a2 a116

theorem c24064 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 1, 5} → ¬ T {3, 8, 9} → False := by
  intro a280 n4 n100
  have hc := h.complementary {2, 4, 6, 7} {0, 1, 5} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 1, 5} = {3, 8, 9} := by decide
  rw [he] at hc
  exact n4 (hc.mpr n100)

theorem c24068 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 1, 9} → ¬ T {3, 5, 8} → False := by
  intro a280 n8 n93
  have hc := h.complementary {2, 4, 6, 7} {0, 1, 9} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 1, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n93)

theorem c24069 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 9} → T {3, 5, 8} → False := by
  intro a280 a8 a93
  have hc := h.complementary {2, 4, 6, 7} {0, 1, 9} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 1, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a8 a93

theorem c24070 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 5} → ¬ T {1, 8, 9} → False := by
  intro a280 n17 n64
  have hc := h.complementary {2, 4, 6, 7} {0, 3, 5} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 5} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n17 (hc.mpr n64)

theorem c24071 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 3, 5} → T {1, 8, 9} → False := by
  intro a280 a17 a64
  have hc := h.complementary {2, 4, 6, 7} {0, 3, 5} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 5} = {1, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a17 a64

theorem c24072 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 8} → ¬ T {1, 5, 9} → False := by
  intro a280 n20 n58
  have hc := h.complementary {2, 4, 6, 7} {0, 3, 8} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 8} = {1, 5, 9} := by decide
  rw [he] at hc
  exact n20 (hc.mpr n58)

theorem c24073 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 3, 8} → T {1, 5, 9} → False := by
  intro a280 a20 a58
  have hc := h.complementary {2, 4, 6, 7} {0, 3, 8} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 8} = {1, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a20 a58

theorem c24074 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 9} → ¬ T {1, 5, 8} → False := by
  intro a280 n21 n57
  have hc := h.complementary {2, 4, 6, 7} {0, 3, 9} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 9} = {1, 5, 8} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n57)

theorem c24075 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 3, 9} → T {1, 5, 8} → False := by
  intro a280 a21 a57
  have hc := h.complementary {2, 4, 6, 7} {0, 3, 9} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 9} = {1, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a21 a57

theorem c24076 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {1, 3, 9} → False := by
  intro a280 n29 n49
  have hc := h.complementary {2, 4, 6, 7} {0, 5, 8} a280 (by decide) (by decide)
  have he : ( {2, 4, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n49)

theorem c24085 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {0, 1, 5} → T {0, 1, 9} → False := by
  intro a280 a2 a4 a8
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {0, 1} {3, 5, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 1} = {0, 1, 9} by decide)) a8)

theorem c24087 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {0, 1, 8} → T {0, 1, 9} → False := by
  intro a280 a2 a7 a8
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {0, 1} {3, 8, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 1} = {0, 1, 9} by decide)) a8)

theorem c24091 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {0, 3, 5} → T {0, 3, 8} → False := by
  intro a280 a2 a17 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {0, 3} {1, 5, 8} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c24093 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {0, 3, 5} → T {0, 3, 9} → False := by
  intro a280 a2 a17 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {0, 3} {1, 5, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c24095 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {0, 3, 8} → T {0, 3, 9} → False := by
  intro a280 a2 a20 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {0, 3} {1, 8, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c24096 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 3, 5} → ¬ T {0, 3, 8} → ¬ T {0, 3, 9} → False := by
  intro a280 n17 n20 n21
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {0, 3} {5, 8, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) ht)
  · exact n20 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) ht)
  · exact n21 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) ht)

theorem c24125 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 9} → False := by
  intro a280 a2 a45 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {1, 3} {0, 5, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24127 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a280 a2 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {1, 3} {0, 8, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24135 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → T {0, 1, 5} → T {1, 5, 8} → T {1, 5, 9} → False := by
  intro a280 a4 a57 a58
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 6, 7} {1, 5} {0, 8, 9} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 5} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 5} = {1, 5, 9} by decide)) a58)

theorem c24146 (h : TenSystem T Q) :
    Q {2, 4, 6, 7} → ¬ T {0, 1, 9} → ¬ T {1, 3, 9} → ¬ T {1, 5, 9} → False := by
  intro a280 n8 n49 n58
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 6, 7} {1, 9} {0, 3, 5} a280 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n58 (Eq.mp (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases007
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases007.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c585 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ T {1, 2, 5} → False := by
  intro a219 n39
  exact n39 (h.down {1, 2, 5, 9} {1, 2, 5} a219 (by decide) (by decide))

theorem c587 (h : TenSystem T Q) :
    T {1, 2, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 6, 9} → False := by
  intro a40 n124 n207 n212 n216 n220 n221 n222
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 2, 6} a40
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n124 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 6} = {1, 2, 6, 7} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 6} = {1, 2, 6, 8} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 6} = {1, 2, 6, 9} by decide)) hS)

theorem c588 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ T {1, 2, 6} → False := by
  intro a124 n40
  exact n40 (h.down {0, 1, 2, 6} {1, 2, 6} a124 (by decide) (by decide))

theorem c589 (h : TenSystem T Q) :
    Q {0, 1, 2, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 6, 9} → False := by
  intro a124 n207 n212 n216 n220 n221 n222
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 6} {1, 2, 6} a124 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 6} = {1, 2, 6, 7} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 6} = {1, 2, 6, 8} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 6} = {1, 2, 6, 9} by decide)) hS)

theorem c590 (h : TenSystem T Q) :
    Q {1, 2, 3, 6} → ¬ T {1, 2, 6} → False := by
  intro a207 n40
  exact n40 (h.down {1, 2, 3, 6} {1, 2, 6} a207 (by decide) (by decide))

theorem c592 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → ¬ T {1, 2, 6} → False := by
  intro a212 n40
  exact n40 (h.down {1, 2, 4, 6} {1, 2, 6} a212 (by decide) (by decide))

theorem c593 (h : TenSystem T Q) :
    Q {1, 2, 4, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 6, 9} → False := by
  intro a212 n124 n207 n216 n220 n221 n222
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 4, 6} {1, 2, 6} a212 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n124 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n216 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 6} = {1, 2, 6, 7} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 6} = {1, 2, 6, 8} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 6} = {1, 2, 6, 9} by decide)) hS)

theorem c594 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → ¬ T {1, 2, 6} → False := by
  intro a216 n40
  exact n40 (h.down {1, 2, 5, 6} {1, 2, 6} a216 (by decide) (by decide))

theorem c595 (h : TenSystem T Q) :
    Q {1, 2, 5, 6} → ¬ Q {0, 1, 2, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 6, 9} → False := by
  intro a216 n124 n207 n212 n220 n221 n222
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 5, 6} {1, 2, 6} a216 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n124 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 6} = {1, 2, 6, 7} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 6} = {1, 2, 6, 8} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 6} = {1, 2, 6, 9} by decide)) hS)

theorem c596 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → ¬ T {1, 2, 6} → False := by
  intro a220 n40
  exact n40 (h.down {1, 2, 6, 7} {1, 2, 6} a220 (by decide) (by decide))

theorem c599 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → ¬ Q {0, 1, 2, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 6, 9} → False := by
  intro a221 n124 n207 n212 n216 n220 n222
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 6, 8} {1, 2, 6} a221 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n124 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 6} = {1, 2, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n222 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 6} = {1, 2, 6, 9} by decide)) hS)

theorem c600 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ T {1, 2, 6} → False := by
  intro a222 n40
  exact n40 (h.down {1, 2, 6, 9} {1, 2, 6} a222 (by decide) (by decide))

theorem c601 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ Q {0, 1, 2, 6} → ¬ Q {1, 2, 3, 6} → ¬ Q {1, 2, 4, 6} → ¬ Q {1, 2, 5, 6} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 6, 8} → False := by
  intro a222 n124 n207 n212 n216 n220 n221
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 6, 9} {1, 2, 6} a222 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n124 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 6} = {0, 1, 2, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n207 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 6} = {1, 2, 3, 6} by decide)) hS)
  · exact n212 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 6} = {1, 2, 4, 6} by decide)) hS)
  · exact n216 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 6} = {1, 2, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n220 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 6} = {1, 2, 6, 7} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 6} = {1, 2, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c602 (h : TenSystem T Q) :
    T {1, 2, 7} → ¬ Q {0, 1, 2, 7} → ¬ Q {1, 2, 3, 7} → ¬ Q {1, 2, 4, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 7, 8} → ¬ Q {1, 2, 7, 9} → False := by
  intro a41 n125 n208 n213 n217 n220 n223 n224
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 2, 7} a41
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n125 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n208 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 7} = {1, 2, 3, 7} by decide)) hS)
  · exact n213 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 7} = {1, 2, 4, 7} by decide)) hS)
  · exact n217 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n220 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n223 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 7} = {1, 2, 7, 8} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 7} = {1, 2, 7, 9} by decide)) hS)

theorem c603 (h : TenSystem T Q) :
    Q {0, 1, 2, 7} → ¬ T {1, 2, 7} → False := by
  intro a125 n41
  exact n41 (h.down {0, 1, 2, 7} {1, 2, 7} a125 (by decide) (by decide))

theorem c605 (h : TenSystem T Q) :
    Q {1, 2, 3, 7} → ¬ T {1, 2, 7} → False := by
  intro a208 n41
  exact n41 (h.down {1, 2, 3, 7} {1, 2, 7} a208 (by decide) (by decide))

theorem c607 (h : TenSystem T Q) :
    Q {1, 2, 4, 7} → ¬ T {1, 2, 7} → False := by
  intro a213 n41
  exact n41 (h.down {1, 2, 4, 7} {1, 2, 7} a213 (by decide) (by decide))

theorem c609 (h : TenSystem T Q) :
    Q {1, 2, 5, 7} → ¬ T {1, 2, 7} → False := by
  intro a217 n41
  exact n41 (h.down {1, 2, 5, 7} {1, 2, 7} a217 (by decide) (by decide))

theorem c611 (h : TenSystem T Q) :
    Q {1, 2, 6, 7} → ¬ T {1, 2, 7} → False := by
  intro a220 n41
  exact n41 (h.down {1, 2, 6, 7} {1, 2, 7} a220 (by decide) (by decide))

theorem c615 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ T {1, 2, 7} → False := by
  intro a224 n41
  exact n41 (h.down {1, 2, 7, 9} {1, 2, 7} a224 (by decide) (by decide))

theorem c616 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ Q {0, 1, 2, 7} → ¬ Q {1, 2, 3, 7} → ¬ Q {1, 2, 4, 7} → ¬ Q {1, 2, 5, 7} → ¬ Q {1, 2, 6, 7} → ¬ Q {1, 2, 7, 8} → False := by
  intro a224 n125 n208 n213 n217 n220 n223
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 7, 9} {1, 2, 7} a224 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n125 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 7} = {0, 1, 2, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n208 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 7} = {1, 2, 3, 7} by decide)) hS)
  · exact n213 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 7} = {1, 2, 4, 7} by decide)) hS)
  · exact n217 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 7} = {1, 2, 5, 7} by decide)) hS)
  · exact n220 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 7} = {1, 2, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n223 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 7} = {1, 2, 7, 8} by decide)) hS)
  · exact hne (by decide)

theorem c617 (h : TenSystem T Q) :
    T {1, 2, 8} → ¬ Q {0, 1, 2, 8} → ¬ Q {1, 2, 3, 8} → ¬ Q {1, 2, 4, 8} → ¬ Q {1, 2, 5, 8} → ¬ Q {1, 2, 6, 8} → ¬ Q {1, 2, 7, 8} → ¬ Q {1, 2, 8, 9} → False := by
  intro a42 n126 n209 n214 n218 n221 n223 n225
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 2, 8} a42
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n126 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 8} = {0, 1, 2, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n209 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 8} = {1, 2, 3, 8} by decide)) hS)
  · exact n214 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 8} = {1, 2, 4, 8} by decide)) hS)
  · exact n218 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 8} = {1, 2, 5, 8} by decide)) hS)
  · exact n221 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 8} = {1, 2, 6, 8} by decide)) hS)
  · exact n223 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 8} = {1, 2, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n225 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 2, 8} = {1, 2, 8, 9} by decide)) hS)

theorem c618 (h : TenSystem T Q) :
    Q {0, 1, 2, 8} → ¬ T {1, 2, 8} → False := by
  intro a126 n42
  exact n42 (h.down {0, 1, 2, 8} {1, 2, 8} a126 (by decide) (by decide))

theorem c620 (h : TenSystem T Q) :
    Q {1, 2, 3, 8} → ¬ T {1, 2, 8} → False := by
  intro a209 n42
  exact n42 (h.down {1, 2, 3, 8} {1, 2, 8} a209 (by decide) (by decide))

theorem c626 (h : TenSystem T Q) :
    Q {1, 2, 6, 8} → ¬ T {1, 2, 8} → False := by
  intro a221 n42
  exact n42 (h.down {1, 2, 6, 8} {1, 2, 8} a221 (by decide) (by decide))

theorem c630 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {1, 2, 8} → False := by
  intro a225 n42
  exact n42 (h.down {1, 2, 8, 9} {1, 2, 8} a225 (by decide) (by decide))

theorem c632 (h : TenSystem T Q) :
    T {1, 2, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 8, 9} → False := by
  intro a43 n127 n210 n215 n219 n222 n224 n225
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 2, 9} a43
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n127 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c633 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ T {1, 2, 9} → False := by
  intro a127 n43
  exact n43 (h.down {0, 1, 2, 9} {1, 2, 9} a127 (by decide) (by decide))

theorem c634 (h : TenSystem T Q) :
    Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 8, 9} → False := by
  intro a127 n210 n215 n219 n222 n224 n225
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 1, 2, 9} {1, 2, 9} a127 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c635 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ T {1, 2, 9} → False := by
  intro a210 n43
  exact n43 (h.down {1, 2, 3, 9} {1, 2, 9} a210 (by decide) (by decide))

theorem c636 (h : TenSystem T Q) :
    Q {1, 2, 3, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 8, 9} → False := by
  intro a210 n127 n215 n219 n222 n224 n225
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 3, 9} {1, 2, 9} a210 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n127 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n215 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c637 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → ¬ T {1, 2, 9} → False := by
  intro a215 n43
  exact n43 (h.down {1, 2, 4, 9} {1, 2, 9} a215 (by decide) (by decide))

theorem c638 (h : TenSystem T Q) :
    Q {1, 2, 4, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 8, 9} → False := by
  intro a215 n127 n210 n219 n222 n224 n225
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 4, 9} {1, 2, 9} a215 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n127 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n219 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c640 (h : TenSystem T Q) :
    Q {1, 2, 5, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 7, 9} → ¬ Q {1, 2, 8, 9} → False := by
  intro a219 n127 n210 n215 n222 n224 n225
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 5, 9} {1, 2, 9} a219 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n127 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c641 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ T {1, 2, 9} → False := by
  intro a222 n43
  exact n43 (h.down {1, 2, 6, 9} {1, 2, 9} a222 (by decide) (by decide))

theorem c643 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ T {1, 2, 9} → False := by
  intro a224 n43
  exact n43 (h.down {1, 2, 7, 9} {1, 2, 9} a224 (by decide) (by decide))

theorem c644 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 8, 9} → False := by
  intro a224 n127 n210 n215 n219 n222 n225
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 7, 9} {1, 2, 9} a224 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n127 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n225 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 2, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c646 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ Q {0, 1, 2, 9} → ¬ Q {1, 2, 3, 9} → ¬ Q {1, 2, 4, 9} → ¬ Q {1, 2, 5, 9} → ¬ Q {1, 2, 6, 9} → ¬ Q {1, 2, 7, 9} → False := by
  intro a225 n127 n210 n215 n219 n222 n224
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 8, 9} {1, 2, 9} a225 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 2, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n127 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 2, 9} = {0, 1, 2, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n210 (Eq.mp (congrArg Q (show insert (3 : Labels) {1, 2, 9} = {1, 2, 3, 9} by decide)) hS)
  · exact n215 (Eq.mp (congrArg Q (show insert (4 : Labels) {1, 2, 9} = {1, 2, 4, 9} by decide)) hS)
  · exact n219 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 2, 9} = {1, 2, 5, 9} by decide)) hS)
  · exact n222 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 2, 9} = {1, 2, 6, 9} by decide)) hS)
  · exact n224 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 2, 9} = {1, 2, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c647 (h : TenSystem T Q) :
    T {1, 3, 4} → ¬ Q {0, 1, 3, 4} → ¬ Q {1, 2, 3, 4} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 4, 8} → ¬ Q {1, 3, 4, 9} → False := by
  intro a44 n128 n205 n226 n227 n228 n229 n230
  obtain ⟨S, hS, hUS⟩ := h.pure {1, 3, 4} a44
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
  · exact n230 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 4} = {1, 3, 4, 9} by decide)) hS)

theorem c648 (h : TenSystem T Q) :
    Q {0, 1, 3, 4} → ¬ T {1, 3, 4} → False := by
  intro a128 n44
  exact n44 (h.down {0, 1, 3, 4} {1, 3, 4} a128 (by decide) (by decide))

theorem c650 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ T {1, 3, 4} → False := by
  intro a205 n44
  exact n44 (h.down {1, 2, 3, 4} {1, 3, 4} a205 (by decide) (by decide))

theorem c651 (h : TenSystem T Q) :
    Q {1, 2, 3, 4} → ¬ Q {0, 1, 3, 4} → ¬ Q {1, 3, 4, 5} → ¬ Q {1, 3, 4, 6} → ¬ Q {1, 3, 4, 7} → ¬ Q {1, 3, 4, 8} → ¬ Q {1, 3, 4, 9} → False := by
  intro a205 n128 n226 n227 n228 n229 n230
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 2, 3, 4} {1, 3, 4} a205 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {1, 3, 4} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n128 (Eq.mp (congrArg Q (show insert (0 : Labels) {1, 3, 4} = {0, 1, 3, 4} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n226 (Eq.mp (congrArg Q (show insert (5 : Labels) {1, 3, 4} = {1, 3, 4, 5} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (6 : Labels) {1, 3, 4} = {1, 3, 4, 6} by decide)) hS)
  · exact n228 (Eq.mp (congrArg Q (show insert (7 : Labels) {1, 3, 4} = {1, 3, 4, 7} by decide)) hS)
  · exact n229 (Eq.mp (congrArg Q (show insert (8 : Labels) {1, 3, 4} = {1, 3, 4, 8} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (9 : Labels) {1, 3, 4} = {1, 3, 4, 9} by decide)) hS)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases014
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases014.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1270 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → ¬ Q {0, 2, 8, 9} → ¬ Q {1, 2, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {2, 5, 8, 9} → ¬ Q {2, 6, 8, 9} → ¬ Q {2, 7, 8, 9} → False := by
  intro a285 n169 n225 n275 n291 n294 n295
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 4, 8, 9} {2, 8, 9} a285 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {2, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n169 (Eq.mp (congrArg Q (show insert (0 : Labels) {2, 8, 9} = {0, 2, 8, 9} by decide)) hS)
  · exact n225 (Eq.mp (congrArg Q (show insert (1 : Labels) {2, 8, 9} = {1, 2, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n275 (Eq.mp (congrArg Q (show insert (3 : Labels) {2, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n291 (Eq.mp (congrArg Q (show insert (5 : Labels) {2, 8, 9} = {2, 5, 8, 9} by decide)) hS)
  · exact n294 (Eq.mp (congrArg Q (show insert (6 : Labels) {2, 8, 9} = {2, 6, 8, 9} by decide)) hS)
  · exact n295 (Eq.mp (congrArg Q (show insert (7 : Labels) {2, 8, 9} = {2, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1271 (h : TenSystem T Q) :
    Q {2, 5, 8, 9} → ¬ T {2, 8, 9} → False := by
  intro a291 n85
  exact n85 (h.down {2, 5, 8, 9} {2, 8, 9} a291 (by decide) (by decide))

theorem c1273 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → ¬ T {2, 8, 9} → False := by
  intro a294 n85
  exact n85 (h.down {2, 6, 8, 9} {2, 8, 9} a294 (by decide) (by decide))

theorem c1275 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → ¬ T {2, 8, 9} → False := by
  intro a295 n85
  exact n85 (h.down {2, 7, 8, 9} {2, 8, 9} a295 (by decide) (by decide))

theorem c1281 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → ¬ Q {0, 3, 4, 5} → ¬ Q {2, 3, 4, 5} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 4, 5, 9} → False := by
  intro a226 n170 n261 n296 n297 n298 n299
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 4, 5} {3, 4, 5} a226 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 5} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n170 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 5} = {0, 3, 4, 5} by decide)) hS)
  · exact hne (by decide)
  · exact n261 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 5} = {2, 3, 4, 5} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 5} = {3, 4, 5, 6} by decide)) hS)
  · exact n297 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 5} = {3, 4, 5, 7} by decide)) hS)
  · exact n298 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 5} = {3, 4, 5, 8} by decide)) hS)
  · exact n299 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 5} = {3, 4, 5, 9} by decide)) hS)

theorem c1284 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {3, 4, 5} → False := by
  intro a296 n86
  exact n86 (h.down {3, 4, 5, 6} {3, 4, 5} a296 (by decide) (by decide))

theorem c1286 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → ¬ T {3, 4, 5} → False := by
  intro a297 n86
  exact n86 (h.down {3, 4, 5, 7} {3, 4, 5} a297 (by decide) (by decide))

theorem c1288 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {3, 4, 5} → False := by
  intro a298 n86
  exact n86 (h.down {3, 4, 5, 8} {3, 4, 5} a298 (by decide) (by decide))

theorem c1292 (h : TenSystem T Q) :
    T {3, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 6, 9} → False := by
  intro a87 n171 n227 n262 n296 n300 n301 n302
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 4, 6} a87
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 6} = {3, 4, 6, 7} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 6} = {3, 4, 6, 8} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 6} = {3, 4, 6, 9} by decide)) hS)

theorem c1296 (h : TenSystem T Q) :
    Q {1, 3, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 6, 9} → False := by
  intro a227 n171 n262 n296 n300 n301 n302
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 4, 6} {3, 4, 6} a227 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact hne (by decide)
  · exact n262 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 6} = {3, 4, 6, 7} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 6} = {3, 4, 6, 8} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 6} = {3, 4, 6, 9} by decide)) hS)

theorem c1297 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ T {3, 4, 6} → False := by
  intro a262 n87
  exact n87 (h.down {2, 3, 4, 6} {3, 4, 6} a262 (by decide) (by decide))

theorem c1298 (h : TenSystem T Q) :
    Q {2, 3, 4, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 6, 9} → False := by
  intro a262 n171 n227 n296 n300 n301 n302
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 6} {3, 4, 6} a262 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 6} = {3, 4, 6, 7} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 6} = {3, 4, 6, 8} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 6} = {3, 4, 6, 9} by decide)) hS)

theorem c1299 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {3, 4, 6} → False := by
  intro a296 n87
  exact n87 (h.down {3, 4, 5, 6} {3, 4, 6} a296 (by decide) (by decide))

theorem c1300 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ Q {0, 3, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 6, 9} → False := by
  intro a296 n171 n227 n262 n300 n301 n302
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 5, 6} {3, 4, 6} a296 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 6} = {3, 4, 6, 7} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 6} = {3, 4, 6, 8} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 6} = {3, 4, 6, 9} by decide)) hS)

theorem c1301 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {3, 4, 6} → False := by
  intro a300 n87
  exact n87 (h.down {3, 4, 6, 7} {3, 4, 6} a300 (by decide) (by decide))

theorem c1302 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ Q {0, 3, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 6, 9} → False := by
  intro a300 n171 n227 n262 n296 n301 n302
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 7} {3, 4, 6} a300 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n301 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 6} = {3, 4, 6, 8} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 6} = {3, 4, 6, 9} by decide)) hS)

theorem c1304 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ Q {0, 3, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 6, 9} → False := by
  intro a301 n171 n227 n262 n296 n300 n302
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 8} {3, 4, 6} a301 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 6} = {3, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 6} = {3, 4, 6, 9} by decide)) hS)

theorem c1305 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {3, 4, 6} → False := by
  intro a302 n87
  exact n87 (h.down {3, 4, 6, 9} {3, 4, 6} a302 (by decide) (by decide))

theorem c1306 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ Q {0, 3, 4, 6} → ¬ Q {1, 3, 4, 6} → ¬ Q {2, 3, 4, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 6, 8} → False := by
  intro a302 n171 n227 n262 n296 n300 n301
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 9} {3, 4, 6} a302 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n171 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 6} = {0, 3, 4, 6} by decide)) hS)
  · exact n227 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 6} = {1, 3, 4, 6} by decide)) hS)
  · exact n262 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 6} = {2, 3, 4, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 6} = {3, 4, 6, 7} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 6} = {3, 4, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c1307 (h : TenSystem T Q) :
    T {3, 4, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 4, 7, 9} → False := by
  intro a88 n172 n228 n263 n297 n300 n303 n304
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 4, 7} a88
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n172 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n228 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n263 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n297 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact n300 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 7} = {3, 4, 7, 8} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 7} = {3, 4, 7, 9} by decide)) hS)

theorem c1309 (h : TenSystem T Q) :
    Q {0, 3, 4, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 4, 7, 9} → False := by
  intro a172 n228 n263 n297 n300 n303 n304
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 4, 7} {3, 4, 7} a172 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n228 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n263 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n297 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact n300 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 7} = {3, 4, 7, 8} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 7} = {3, 4, 7, 9} by decide)) hS)

theorem c1314 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → ¬ T {3, 4, 7} → False := by
  intro a297 n88
  exact n88 (h.down {3, 4, 5, 7} {3, 4, 7} a297 (by decide) (by decide))

theorem c1316 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {3, 4, 7} → False := by
  intro a300 n88
  exact n88 (h.down {3, 4, 6, 7} {3, 4, 7} a300 (by decide) (by decide))

theorem c1317 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ Q {0, 3, 4, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 4, 7, 9} → False := by
  intro a300 n172 n228 n263 n297 n303 n304
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 7} {3, 4, 7} a300 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n172 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n228 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n263 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n297 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 7} = {3, 4, 7, 8} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 7} = {3, 4, 7, 9} by decide)) hS)

theorem c1319 (h : TenSystem T Q) :
    Q {3, 4, 7, 8} → ¬ Q {0, 3, 4, 7} → ¬ Q {1, 3, 4, 7} → ¬ Q {2, 3, 4, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 4, 7, 9} → False := by
  intro a303 n172 n228 n263 n297 n300 n304
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 7, 8} {3, 4, 7} a303 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n172 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 7} = {0, 3, 4, 7} by decide)) hS)
  · exact n228 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 7} = {1, 3, 4, 7} by decide)) hS)
  · exact n263 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 7} = {2, 3, 4, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n297 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact n300 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 7} = {3, 4, 7, 9} by decide)) hS)

theorem c1320 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {3, 4, 7} → False := by
  intro a304 n88
  exact n88 (h.down {3, 4, 7, 9} {3, 4, 7} a304 (by decide) (by decide))

theorem c1322 (h : TenSystem T Q) :
    T {3, 4, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {1, 3, 4, 8} → ¬ Q {2, 3, 4, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 4, 8, 9} → False := by
  intro a89 n173 n229 n264 n298 n301 n303 n305
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 4, 8} a89
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n173 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact n229 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 8} = {1, 3, 4, 8} by decide)) hS)
  · exact n264 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 8} = {2, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact n301 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact n303 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 8} = {3, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 8} = {3, 4, 8, 9} by decide)) hS)

theorem c1329 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {3, 4, 8} → False := by
  intro a298 n89
  exact n89 (h.down {3, 4, 5, 8} {3, 4, 8} a298 (by decide) (by decide))

theorem c1332 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ Q {0, 3, 4, 8} → ¬ Q {1, 3, 4, 8} → ¬ Q {2, 3, 4, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 4, 8, 9} → False := by
  intro a301 n173 n229 n264 n298 n303 n305
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 8} {3, 4, 8} a301 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n173 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 8} = {0, 3, 4, 8} by decide)) hS)
  · exact n229 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 8} = {1, 3, 4, 8} by decide)) hS)
  · exact n264 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 8} = {2, 3, 4, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 8} = {3, 4, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 4, 8} = {3, 4, 8, 9} by decide)) hS)

theorem c1335 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {3, 4, 8} → False := by
  intro a305 n89
  exact n89 (h.down {3, 4, 8, 9} {3, 4, 8} a305 (by decide) (by decide))

theorem c1337 (h : TenSystem T Q) :
    T {3, 4, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 4, 8, 9} → False := by
  intro a90 n174 n230 n265 n299 n302 n304 n305
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 4, 9} a90
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n174 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n305 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1340 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {3, 4, 9} → False := by
  intro a230 n90
  exact n90 (h.down {1, 3, 4, 9} {3, 4, 9} a230 (by decide) (by decide))

theorem c1341 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 4, 8, 9} → False := by
  intro a230 n174 n265 n299 n302 n304 n305
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 4, 9} {3, 4, 9} a230 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n174 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n265 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n305 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1343 (h : TenSystem T Q) :
    Q {2, 3, 4, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 4, 8, 9} → False := by
  intro a265 n174 n230 n299 n302 n304 n305
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 4, 9} {3, 4, 9} a265 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n174 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n304 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n305 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1346 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {3, 4, 9} → False := by
  intro a302 n90
  exact n90 (h.down {3, 4, 6, 9} {3, 4, 9} a302 (by decide) (by decide))

theorem c1347 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 4, 8, 9} → False := by
  intro a302 n174 n230 n265 n299 n304 n305
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 9} {3, 4, 9} a302 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n174 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 4, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n305 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1348 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {3, 4, 9} → False := by
  intro a304 n90
  exact n90 (h.down {3, 4, 7, 9} {3, 4, 9} a304 (by decide) (by decide))

theorem c1349 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ Q {0, 3, 4, 9} → ¬ Q {1, 3, 4, 9} → ¬ Q {2, 3, 4, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 4, 8, 9} → False := by
  intro a304 n174 n230 n265 n299 n302 n305
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 7, 9} {3, 4, 9} a304 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 4, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n174 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 4, 9} = {0, 3, 4, 9} by decide)) hS)
  · exact n230 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 4, 9} = {1, 3, 4, 9} by decide)) hS)
  · exact n265 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 4, 9} = {2, 3, 4, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 4, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact n302 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 4, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 4, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact hv (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases015
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases015.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1350 (h : TenSystem T Q) :
    Q {3, 4, 8, 9} → ¬ T {3, 4, 9} → False := by
  intro a305 n90
  exact n90 (h.down {3, 4, 8, 9} {3, 4, 9} a305 (by decide) (by decide))

theorem c1352 (h : TenSystem T Q) :
    T {3, 5, 6} → ¬ Q {0, 3, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 6, 9} → False := by
  intro a91 n175 n231 n266 n296 n306 n307 n308
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 5, 6} a91
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n175 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n266 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n306 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 6} = {3, 5, 6, 7} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 6} = {3, 5, 6, 8} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 6} = {3, 5, 6, 9} by decide)) hS)

theorem c1355 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → ¬ T {3, 5, 6} → False := by
  intro a231 n91
  exact n91 (h.down {1, 3, 5, 6} {3, 5, 6} a231 (by decide) (by decide))

theorem c1359 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {3, 5, 6} → False := by
  intro a296 n91
  exact n91 (h.down {3, 4, 5, 6} {3, 5, 6} a296 (by decide) (by decide))

theorem c1361 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {3, 5, 6} → False := by
  intro a306 n91
  exact n91 (h.down {3, 5, 6, 7} {3, 5, 6} a306 (by decide) (by decide))

theorem c1362 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ Q {0, 3, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 6, 9} → False := by
  intro a306 n175 n231 n266 n296 n307 n308
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 7} {3, 5, 6} a306 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n175 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n266 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 6} = {3, 5, 6, 8} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 6} = {3, 5, 6, 9} by decide)) hS)

theorem c1366 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → ¬ Q {0, 3, 5, 6} → ¬ Q {1, 3, 5, 6} → ¬ Q {2, 3, 5, 6} → ¬ Q {3, 4, 5, 6} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 5, 6, 8} → False := by
  intro a308 n175 n231 n266 n296 n306 n307
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 9} {3, 5, 6} a308 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 6} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n175 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 6} = {0, 3, 5, 6} by decide)) hS)
  · exact n231 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 6} = {1, 3, 5, 6} by decide)) hS)
  · exact n266 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 6} = {2, 3, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact n296 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 6} = {3, 4, 5, 6} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n306 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 6} = {3, 5, 6, 7} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 6} = {3, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)

theorem c1367 (h : TenSystem T Q) :
    T {3, 5, 7} → ¬ Q {0, 3, 5, 7} → ¬ Q {1, 3, 5, 7} → ¬ Q {2, 3, 5, 7} → ¬ Q {3, 4, 5, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 7, 9} → False := by
  intro a92 n176 n232 n267 n297 n306 n309 n310
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 5, 7} a92
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n176 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 7} = {0, 3, 5, 7} by decide)) hS)
  · exact n232 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 7} = {1, 3, 5, 7} by decide)) hS)
  · exact n267 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 7} = {2, 3, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n297 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 7} = {3, 4, 5, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n306 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 7} = {3, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n309 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 7} = {3, 5, 7, 8} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 7} = {3, 5, 7, 9} by decide)) hS)

theorem c1376 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ T {3, 5, 7} → False := by
  intro a306 n92
  exact n92 (h.down {3, 5, 6, 7} {3, 5, 7} a306 (by decide) (by decide))

theorem c1382 (h : TenSystem T Q) :
    T {3, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a93 n177 n233 n268 n298 n307 n309 n311
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 5, 8} a93
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1383 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ T {3, 5, 8} → False := by
  intro a177 n93
  exact n93 (h.down {0, 3, 5, 8} {3, 5, 8} a177 (by decide) (by decide))

theorem c1384 (h : TenSystem T Q) :
    Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a177 n233 n268 n298 n307 n309 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 5, 8} {3, 5, 8} a177 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1386 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a233 n177 n268 n298 n307 n309 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {1, 3, 5, 8} {3, 5, 8} a233 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1388 (h : TenSystem T Q) :
    Q {2, 3, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a268 n177 n233 n298 n307 n309 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 5, 8} {3, 5, 8} a268 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1389 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {3, 5, 8} → False := by
  intro a298 n93
  exact n93 (h.down {3, 4, 5, 8} {3, 5, 8} a298 (by decide) (by decide))

theorem c1390 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a298 n177 n233 n268 n307 n309 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 5, 8} {3, 5, 8} a298 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1391 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ T {3, 5, 8} → False := by
  intro a307 n93
  exact n93 (h.down {3, 5, 6, 8} {3, 5, 8} a307 (by decide) (by decide))

theorem c1392 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a307 n177 n233 n268 n298 n309 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 8} {3, 5, 8} a307 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1393 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ T {3, 5, 8} → False := by
  intro a309 n93
  exact n93 (h.down {3, 5, 7, 8} {3, 5, 8} a309 (by decide) (by decide))

theorem c1394 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 8, 9} → False := by
  intro a309 n177 n233 n268 n298 n307 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 7, 8} {3, 5, 8} a309 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n311 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 5, 8} = {3, 5, 8, 9} by decide)) hS)

theorem c1395 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {3, 5, 8} → False := by
  intro a311 n93
  exact n93 (h.down {3, 5, 8, 9} {3, 5, 8} a311 (by decide) (by decide))

theorem c1396 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 8} → ¬ Q {1, 3, 5, 8} → ¬ Q {2, 3, 5, 8} → ¬ Q {3, 4, 5, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 5, 7, 8} → False := by
  intro a311 n177 n233 n268 n298 n307 n309
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 8, 9} {3, 5, 8} a311 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n177 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 8} = {0, 3, 5, 8} by decide)) hS)
  · exact n233 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 8} = {1, 3, 5, 8} by decide)) hS)
  · exact n268 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 8} = {2, 3, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n298 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 8} = {3, 4, 5, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c1397 (h : TenSystem T Q) :
    T {3, 5, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 5, 8, 9} → False := by
  intro a94 n178 n234 n269 n299 n308 n310 n311
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 5, 9} a94
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n178 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n308 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1399 (h : TenSystem T Q) :
    Q {0, 3, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 5, 8, 9} → False := by
  intro a178 n234 n269 n299 n308 n310 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 5, 9} {3, 5, 9} a178 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n234 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n308 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1400 (h : TenSystem T Q) :
    Q {1, 3, 5, 9} → ¬ T {3, 5, 9} → False := by
  intro a234 n94
  exact n94 (h.down {1, 3, 5, 9} {3, 5, 9} a234 (by decide) (by decide))

theorem c1405 (h : TenSystem T Q) :
    Q {3, 4, 5, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 5, 8, 9} → False := by
  intro a299 n178 n234 n269 n308 n310 n311
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 5, 9} {3, 5, 9} a299 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n178 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n308 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 5, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1410 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ T {3, 5, 9} → False := by
  intro a311 n94
  exact n94 (h.down {3, 5, 8, 9} {3, 5, 9} a311 (by decide) (by decide))

theorem c1411 (h : TenSystem T Q) :
    Q {3, 5, 8, 9} → ¬ Q {0, 3, 5, 9} → ¬ Q {1, 3, 5, 9} → ¬ Q {2, 3, 5, 9} → ¬ Q {3, 4, 5, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 5, 7, 9} → False := by
  intro a311 n178 n234 n269 n299 n308 n310
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 8, 9} {3, 5, 9} a311 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 5, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n178 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 5, 9} = {0, 3, 5, 9} by decide)) hS)
  · exact n234 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 5, 9} = {1, 3, 5, 9} by decide)) hS)
  · exact n269 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 5, 9} = {2, 3, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n299 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 5, 9} = {3, 4, 5, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n308 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 5, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 5, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c1412 (h : TenSystem T Q) :
    T {3, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 6, 7, 9} → False := by
  intro a95 n179 n235 n270 n300 n306 n312 n313
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 6, 7} a95
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n179 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n270 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact n306 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 7} = {3, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 7} = {3, 6, 7, 8} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 7} = {3, 6, 7, 9} by decide)) hS)

theorem c1413 (h : TenSystem T Q) :
    Q {0, 3, 6, 7} → ¬ T {3, 6, 7} → False := by
  intro a179 n95
  exact n95 (h.down {0, 3, 6, 7} {3, 6, 7} a179 (by decide) (by decide))

theorem c1419 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ T {3, 6, 7} → False := by
  intro a300 n95
  exact n95 (h.down {3, 4, 6, 7} {3, 6, 7} a300 (by decide) (by decide))

theorem c1420 (h : TenSystem T Q) :
    Q {3, 4, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 6, 7, 9} → False := by
  intro a300 n179 n235 n270 n306 n312 n313
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 7} {3, 6, 7} a300 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n179 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n270 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n306 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 7} = {3, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 7} = {3, 6, 7, 8} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 7} = {3, 6, 7, 9} by decide)) hS)

theorem c1422 (h : TenSystem T Q) :
    Q {3, 5, 6, 7} → ¬ Q {0, 3, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 6, 7, 9} → False := by
  intro a306 n179 n235 n270 n300 n312 n313
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 7} {3, 6, 7} a306 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n179 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n270 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 7} = {3, 6, 7, 8} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 7} = {3, 6, 7, 9} by decide)) hS)

theorem c1424 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ Q {0, 3, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 6, 7, 9} → False := by
  intro a312 n179 n235 n270 n300 n306 n313
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 8} {3, 6, 7} a312 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n179 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n270 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact n306 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 7} = {3, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 7} = {3, 6, 7, 9} by decide)) hS)

theorem c1425 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {3, 6, 7} → False := by
  intro a313 n95
  exact n95 (h.down {3, 6, 7, 9} {3, 6, 7} a313 (by decide) (by decide))

theorem c1426 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ Q {0, 3, 6, 7} → ¬ Q {1, 3, 6, 7} → ¬ Q {2, 3, 6, 7} → ¬ Q {3, 4, 6, 7} → ¬ Q {3, 5, 6, 7} → ¬ Q {3, 6, 7, 8} → False := by
  intro a313 n179 n235 n270 n300 n306 n312
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 9} {3, 6, 7} a313 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 7} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n179 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 7} = {0, 3, 6, 7} by decide)) hS)
  · exact n235 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 7} = {1, 3, 6, 7} by decide)) hS)
  · exact n270 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 7} = {2, 3, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact n300 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 7} = {3, 4, 6, 7} by decide)) hS)
  · exact n306 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 7} = {3, 5, 6, 7} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 7} = {3, 6, 7, 8} by decide)) hS)
  · exact hne (by decide)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases016
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases016.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c1427 (h : TenSystem T Q) :
    T {3, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 6, 8, 9} → False := by
  intro a96 n180 n236 n271 n301 n307 n312 n314
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 6, 8} a96
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n180 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n301 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 8} = {3, 6, 8, 9} by decide)) hS)

theorem c1428 (h : TenSystem T Q) :
    Q {0, 3, 6, 8} → ¬ T {3, 6, 8} → False := by
  intro a180 n96
  exact n96 (h.down {0, 3, 6, 8} {3, 6, 8} a180 (by decide) (by decide))

theorem c1434 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ T {3, 6, 8} → False := by
  intro a301 n96
  exact n96 (h.down {3, 4, 6, 8} {3, 6, 8} a301 (by decide) (by decide))

theorem c1435 (h : TenSystem T Q) :
    Q {3, 4, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 6, 8, 9} → False := by
  intro a301 n180 n236 n271 n307 n312 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 8} {3, 6, 8} a301 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n180 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n307 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 8} = {3, 6, 8, 9} by decide)) hS)

theorem c1437 (h : TenSystem T Q) :
    Q {3, 5, 6, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 6, 8, 9} → False := by
  intro a307 n180 n236 n271 n301 n312 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 8} {3, 6, 8} a307 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n180 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n301 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 8} = {3, 6, 8, 9} by decide)) hS)

theorem c1438 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {3, 6, 8} → False := by
  intro a312 n96
  exact n96 (h.down {3, 6, 7, 8} {3, 6, 8} a312 (by decide) (by decide))

theorem c1439 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ Q {0, 3, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 6, 8, 9} → False := by
  intro a312 n180 n236 n271 n301 n307 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 8} {3, 6, 8} a312 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n180 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n301 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 6, 8} = {3, 6, 8, 9} by decide)) hS)

theorem c1440 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ T {3, 6, 8} → False := by
  intro a314 n96
  exact n96 (h.down {3, 6, 8, 9} {3, 6, 8} a314 (by decide) (by decide))

theorem c1441 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ Q {0, 3, 6, 8} → ¬ Q {1, 3, 6, 8} → ¬ Q {2, 3, 6, 8} → ¬ Q {3, 4, 6, 8} → ¬ Q {3, 5, 6, 8} → ¬ Q {3, 6, 7, 8} → False := by
  intro a314 n180 n236 n271 n301 n307 n312
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 8, 9} {3, 6, 8} a314 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n180 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 8} = {0, 3, 6, 8} by decide)) hS)
  · exact n236 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 8} = {1, 3, 6, 8} by decide)) hS)
  · exact n271 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 8} = {2, 3, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n301 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 8} = {3, 4, 6, 8} by decide)) hS)
  · exact n307 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 8} = {3, 5, 6, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)

theorem c1442 (h : TenSystem T Q) :
    T {3, 6, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 6, 8, 9} → False := by
  intro a97 n181 n237 n272 n302 n308 n313 n314
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 6, 9} a97
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n181 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1444 (h : TenSystem T Q) :
    Q {0, 3, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 6, 8, 9} → False := by
  intro a181 n237 n272 n302 n308 n313 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {0, 3, 6, 9} {3, 6, 9} a181 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact hne (by decide)
  · exact n237 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1445 (h : TenSystem T Q) :
    Q {1, 3, 6, 9} → ¬ T {3, 6, 9} → False := by
  intro a237 n97
  exact n97 (h.down {1, 3, 6, 9} {3, 6, 9} a237 (by decide) (by decide))

theorem c1449 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ T {3, 6, 9} → False := by
  intro a302 n97
  exact n97 (h.down {3, 4, 6, 9} {3, 6, 9} a302 (by decide) (by decide))

theorem c1450 (h : TenSystem T Q) :
    Q {3, 4, 6, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 6, 8, 9} → False := by
  intro a302 n181 n237 n272 n308 n313 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 6, 9} {3, 6, 9} a302 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n181 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n308 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1452 (h : TenSystem T Q) :
    Q {3, 5, 6, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 6, 8, 9} → False := by
  intro a308 n181 n237 n272 n302 n313 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 6, 9} {3, 6, 9} a308 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n181 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1453 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ T {3, 6, 9} → False := by
  intro a313 n97
  exact n97 (h.down {3, 6, 7, 9} {3, 6, 9} a313 (by decide) (by decide))

theorem c1454 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 6, 8, 9} → False := by
  intro a313 n181 n237 n272 n302 n308 n314
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 9} {3, 6, 9} a313 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n181 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n314 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 6, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1456 (h : TenSystem T Q) :
    Q {3, 6, 8, 9} → ¬ Q {0, 3, 6, 9} → ¬ Q {1, 3, 6, 9} → ¬ Q {2, 3, 6, 9} → ¬ Q {3, 4, 6, 9} → ¬ Q {3, 5, 6, 9} → ¬ Q {3, 6, 7, 9} → False := by
  intro a314 n181 n237 n272 n302 n308 n313
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 8, 9} {3, 6, 9} a314 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 6, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n181 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 6, 9} = {0, 3, 6, 9} by decide)) hS)
  · exact n237 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 6, 9} = {1, 3, 6, 9} by decide)) hS)
  · exact n272 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 6, 9} = {2, 3, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n302 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 6, 9} = {3, 4, 6, 9} by decide)) hS)
  · exact n308 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 6, 9} = {3, 5, 6, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 6, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c1457 (h : TenSystem T Q) :
    T {3, 7, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {2, 3, 7, 8} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 7, 8, 9} → False := by
  intro a98 n182 n238 n273 n303 n309 n312 n315
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 7, 8} a98
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n182 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact n273 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 8} = {2, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 8} = {3, 4, 7, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact n312 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 7, 8} = {3, 7, 8, 9} by decide)) hS)

theorem c1467 (h : TenSystem T Q) :
    Q {3, 5, 7, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {2, 3, 7, 8} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 6, 7, 8} → ¬ Q {3, 7, 8, 9} → False := by
  intro a309 n182 n238 n273 n303 n312 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 7, 8} {3, 7, 8} a309 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n182 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact n273 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 8} = {2, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 8} = {3, 4, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact n312 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 8} = {3, 6, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 7, 8} = {3, 7, 8, 9} by decide)) hS)

theorem c1468 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ T {3, 7, 8} → False := by
  intro a312 n98
  exact n98 (h.down {3, 6, 7, 8} {3, 7, 8} a312 (by decide) (by decide))

theorem c1469 (h : TenSystem T Q) :
    Q {3, 6, 7, 8} → ¬ Q {0, 3, 7, 8} → ¬ Q {1, 3, 7, 8} → ¬ Q {2, 3, 7, 8} → ¬ Q {3, 4, 7, 8} → ¬ Q {3, 5, 7, 8} → ¬ Q {3, 7, 8, 9} → False := by
  intro a312 n182 n238 n273 n303 n309 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 8} {3, 7, 8} a312 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 8} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n182 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 8} = {0, 3, 7, 8} by decide)) hS)
  · exact n238 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 8} = {1, 3, 7, 8} by decide)) hS)
  · exact n273 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 8} = {2, 3, 7, 8} by decide)) hS)
  · exact hv (by decide)
  · exact n303 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 8} = {3, 4, 7, 8} by decide)) hS)
  · exact n309 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 8} = {3, 5, 7, 8} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (9 : Labels) {3, 7, 8} = {3, 7, 8, 9} by decide)) hS)

theorem c1472 (h : TenSystem T Q) :
    T {3, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a99 n183 n239 n274 n304 n310 n313 n315
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 7, 9} a99
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n183 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 7, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1475 (h : TenSystem T Q) :
    Q {1, 3, 7, 9} → ¬ T {3, 7, 9} → False := by
  intro a239 n99
  exact n99 (h.down {1, 3, 7, 9} {3, 7, 9} a239 (by decide) (by decide))

theorem c1478 (h : TenSystem T Q) :
    Q {2, 3, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a274 n183 n239 n304 n310 n313 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {2, 3, 7, 9} {3, 7, 9} a274 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n183 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 7, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1479 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ T {3, 7, 9} → False := by
  intro a304 n99
  exact n99 (h.down {3, 4, 7, 9} {3, 7, 9} a304 (by decide) (by decide))

theorem c1480 (h : TenSystem T Q) :
    Q {3, 4, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a304 n183 n239 n274 n310 n313 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 4, 7, 9} {3, 7, 9} a304 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n183 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact n310 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 7, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1481 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → ¬ T {3, 7, 9} → False := by
  intro a310 n99
  exact n99 (h.down {3, 5, 7, 9} {3, 7, 9} a310 (by decide) (by decide))

theorem c1482 (h : TenSystem T Q) :
    Q {3, 5, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 6, 7, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a310 n183 n239 n274 n304 n313 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 5, 7, 9} {3, 7, 9} a310 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n183 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact n313 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 7, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1484 (h : TenSystem T Q) :
    Q {3, 6, 7, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a313 n183 n239 n274 n304 n310 n315
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 6, 7, 9} {3, 7, 9} a313 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n183 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact hne (by decide)
  · exact hv (by decide)
  · exact n315 (Eq.mp (congrArg Q (show insert (8 : Labels) {3, 7, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)

theorem c1485 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ T {3, 7, 9} → False := by
  intro a315 n99
  exact n99 (h.down {3, 7, 8, 9} {3, 7, 9} a315 (by decide) (by decide))

theorem c1486 (h : TenSystem T Q) :
    Q {3, 7, 8, 9} → ¬ Q {0, 3, 7, 9} → ¬ Q {1, 3, 7, 9} → ¬ Q {2, 3, 7, 9} → ¬ Q {3, 4, 7, 9} → ¬ Q {3, 5, 7, 9} → ¬ Q {3, 6, 7, 9} → False := by
  intro a315 n183 n239 n274 n304 n310 n313
  obtain ⟨S, hS, hUS, hne⟩ := h.no_boundary {3, 7, 8, 9} {3, 7, 9} a315 (by decide) (by decide)
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 7, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n183 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 7, 9} = {0, 3, 7, 9} by decide)) hS)
  · exact n239 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 7, 9} = {1, 3, 7, 9} by decide)) hS)
  · exact n274 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 7, 9} = {2, 3, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n304 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 7, 9} = {3, 4, 7, 9} by decide)) hS)
  · exact n310 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 7, 9} = {3, 5, 7, 9} by decide)) hS)
  · exact n313 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 7, 9} = {3, 6, 7, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hne (by decide)
  · exact hv (by decide)

theorem c1487 (h : TenSystem T Q) :
    T {3, 8, 9} → ¬ Q {0, 3, 8, 9} → ¬ Q {1, 3, 8, 9} → ¬ Q {2, 3, 8, 9} → ¬ Q {3, 4, 8, 9} → ¬ Q {3, 5, 8, 9} → ¬ Q {3, 6, 8, 9} → ¬ Q {3, 7, 8, 9} → False := by
  intro a100 n184 n240 n275 n305 n311 n314 n315
  obtain ⟨S, hS, hUS⟩ := h.pure {3, 8, 9} a100
  obtain ⟨v, hv, rfl⟩ := tetra_extension hUS (h.tetra_card S hS) (show ( {3, 8, 9} : Finset Labels).card = 3 by decide)
  fin_cases v
  · exact n184 (Eq.mp (congrArg Q (show insert (0 : Labels) {3, 8, 9} = {0, 3, 8, 9} by decide)) hS)
  · exact n240 (Eq.mp (congrArg Q (show insert (1 : Labels) {3, 8, 9} = {1, 3, 8, 9} by decide)) hS)
  · exact n275 (Eq.mp (congrArg Q (show insert (2 : Labels) {3, 8, 9} = {2, 3, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact n305 (Eq.mp (congrArg Q (show insert (4 : Labels) {3, 8, 9} = {3, 4, 8, 9} by decide)) hS)
  · exact n311 (Eq.mp (congrArg Q (show insert (5 : Labels) {3, 8, 9} = {3, 5, 8, 9} by decide)) hS)
  · exact n314 (Eq.mp (congrArg Q (show insert (6 : Labels) {3, 8, 9} = {3, 6, 8, 9} by decide)) hS)
  · exact n315 (Eq.mp (congrArg Q (show insert (7 : Labels) {3, 8, 9} = {3, 7, 8, 9} by decide)) hS)
  · exact hv (by decide)
  · exact hv (by decide)

theorem c1490 (h : TenSystem T Q) :
    Q {1, 3, 8, 9} → ¬ T {3, 8, 9} → False := by
  intro a240 n100
  exact n100 (h.down {1, 3, 8, 9} {3, 8, 9} a240 (by decide) (by decide))

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases027
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases027.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c4147 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → T {2, 5, 7} → T {5, 6, 7} → T {5, 7, 9} → False := by
  intro a137 a77 a111 a115
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 8} {5, 7} {2, 6, 9} a137 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 7} = {2, 5, 7} by decide)) a77)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {5, 7} = {5, 7, 9} by decide)) a115)

theorem c4163 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → T {2, 6, 7} → T {5, 6, 7} → T {6, 7, 9} → False := by
  intro a137 a80 a111 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 8} {6, 7} {2, 5, 9} a137 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c4164 (h : TenSystem T Q) :
    Q {0, 1, 4, 8} → ¬ T {3, 6, 7} → ¬ T {5, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a137 n95 n111 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 4, 8} {6, 7} {3, 5, 9} a137 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n111 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c4191 (h : TenSystem T Q) :
    Q {0, 1, 4, 9} → T {2, 5, 6} → T {3, 7, 8} → False := by
  intro a138 a76 a98
  have hc := h.complementary {0, 1, 4, 9} {2, 5, 6} a138 (by decide) (by decide)
  have he : ( {0, 1, 4, 9} : Finset Labels)ᶜ \ {2, 5, 6} = {3, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a76 a98

theorem c4195 (h : TenSystem T Q) :
    Q {0, 1, 4, 9} → T {2, 5, 8} → T {3, 6, 7} → False := by
  intro a138 a78 a95
  have hc := h.complementary {0, 1, 4, 9} {2, 5, 8} a138 (by decide) (by decide)
  have he : ( {0, 1, 4, 9} : Finset Labels)ᶜ \ {2, 5, 8} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a78 a95

theorem c4213 (h : TenSystem T Q) :
    Q {0, 1, 4, 9} → T {2, 3, 5} → T {2, 5, 6} → T {2, 5, 8} → False := by
  intro a138 a66 a76 a78
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 4, 9} {2, 5} {3, 6, 8} a138 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 5} = {2, 3, 5} by decide)) a66)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 5} = {2, 5, 6} by decide)) a76)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 5} = {2, 5, 8} by decide)) a78)

theorem c4326 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → ¬ T {2, 3, 8} → ¬ T {4, 7, 9} → False := by
  intro a139 n69 n109
  have hc := h.complementary {0, 1, 5, 6} {2, 3, 8} a139 (by decide) (by decide)
  have he : ( {0, 1, 5, 6} : Finset Labels)ᶜ \ {2, 3, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n69 (hc.mpr n109)

theorem c4328 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → ¬ T {2, 3, 9} → ¬ T {4, 7, 8} → False := by
  intro a139 n70 n108
  have hc := h.complementary {0, 1, 5, 6} {2, 3, 9} a139 (by decide) (by decide)
  have he : ( {0, 1, 5, 6} : Finset Labels)ᶜ \ {2, 3, 9} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n70 (hc.mpr n108)

theorem c4333 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → T {2, 4, 8} → T {3, 7, 9} → False := by
  intro a139 a74 a99
  have hc := h.complementary {0, 1, 5, 6} {2, 4, 8} a139 (by decide) (by decide)
  have he : ( {0, 1, 5, 6} : Finset Labels)ᶜ \ {2, 4, 8} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a74 a99

theorem c4389 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → T {3, 4, 7} → T {3, 4, 8} → T {3, 4, 9} → False := by
  intro a139 a88 a89 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 6} {3, 4} {7, 8, 9} a139 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c4455 (h : TenSystem T Q) :
    Q {0, 1, 5, 6} → T {2, 8, 9} → T {3, 8, 9} → T {4, 8, 9} → False := by
  intro a139 a85 a100 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 6} {8, 9} {2, 3, 4} a139 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) a85)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {8, 9} = {4, 8, 9} by decide)) a110)

theorem c4468 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → ¬ T {2, 3, 9} → ¬ T {4, 6, 8} → False := by
  intro a140 n70 n106
  have hc := h.complementary {0, 1, 5, 7} {2, 3, 9} a140 (by decide) (by decide)
  have he : ( {0, 1, 5, 7} : Finset Labels)ᶜ \ {2, 3, 9} = {4, 6, 8} := by decide
  rw [he] at hc
  exact n70 (hc.mpr n106)

theorem c4471 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → T {2, 4, 6} → T {3, 8, 9} → False := by
  intro a140 a72 a100
  have hc := h.complementary {0, 1, 5, 7} {2, 4, 6} a140 (by decide) (by decide)
  have he : ( {0, 1, 5, 7} : Finset Labels)ᶜ \ {2, 4, 6} = {3, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a72 a100

theorem c4479 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → T {2, 6, 9} → T {3, 4, 8} → False := by
  intro a140 a82 a89
  have hc := h.complementary {0, 1, 5, 7} {2, 6, 9} a140 (by decide) (by decide)
  have he : ( {0, 1, 5, 7} : Finset Labels)ᶜ \ {2, 6, 9} = {3, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a82 a89

theorem c4481 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → T {2, 8, 9} → T {3, 4, 6} → False := by
  intro a140 a85 a87
  have hc := h.complementary {0, 1, 5, 7} {2, 8, 9} a140 (by decide) (by decide)
  have he : ( {0, 1, 5, 7} : Finset Labels)ᶜ \ {2, 8, 9} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a85 a87

theorem c4521 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → T {2, 4, 9} → T {2, 6, 9} → T {2, 8, 9} → False := by
  intro a140 a75 a82 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 7} {2, 9} {4, 6, 8} a140 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) a82)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c4584 (h : TenSystem T Q) :
    Q {0, 1, 5, 7} → ¬ T {3, 6, 8} → ¬ T {4, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a140 n96 n106 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 7} {6, 8} {3, 4, 9} a140 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 8} = {4, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c4604 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {2, 3, 6} → ¬ T {4, 7, 9} → False := by
  intro a141 n67 n109
  have hc := h.complementary {0, 1, 5, 8} {2, 3, 6} a141 (by decide) (by decide)
  have he : ( {0, 1, 5, 8} : Finset Labels)ᶜ \ {2, 3, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n67 (hc.mpr n109)

theorem c4605 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 3, 6} → T {4, 7, 9} → False := by
  intro a141 a67 a109
  have hc := h.complementary {0, 1, 5, 8} {2, 3, 6} a141 (by decide) (by decide)
  have he : ( {0, 1, 5, 8} : Finset Labels)ᶜ \ {2, 3, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a67 a109

theorem c4607 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 3, 7} → T {4, 6, 9} → False := by
  intro a141 a68 a107
  have hc := h.complementary {0, 1, 5, 8} {2, 3, 7} a141 (by decide) (by decide)
  have he : ( {0, 1, 5, 8} : Finset Labels)ᶜ \ {2, 3, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a68 a107

theorem c4609 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 3, 9} → T {4, 6, 7} → False := by
  intro a141 a70 a105
  have hc := h.complementary {0, 1, 5, 8} {2, 3, 9} a141 (by decide) (by decide)
  have he : ( {0, 1, 5, 8} : Finset Labels)ᶜ \ {2, 3, 9} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a70 a105

theorem c4611 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 4, 6} → T {3, 7, 9} → False := by
  intro a141 a72 a99
  have hc := h.complementary {0, 1, 5, 8} {2, 4, 6} a141 (by decide) (by decide)
  have he : ( {0, 1, 5, 8} : Finset Labels)ᶜ \ {2, 4, 6} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a72 a99

theorem c4621 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 7, 9} → T {3, 4, 6} → False := by
  intro a141 a84 a87
  have hc := h.complementary {0, 1, 5, 8} {2, 7, 9} a141 (by decide) (by decide)
  have he : ( {0, 1, 5, 8} : Finset Labels)ᶜ \ {2, 7, 9} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a84 a87

theorem c4638 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {2, 3, 6} → ¬ T {2, 4, 6} → ¬ T {2, 6, 7} → False := by
  intro a141 n67 n72 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {2, 6} {3, 4, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n67 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)

theorem c4657 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 3, 9} → T {2, 4, 9} → T {2, 7, 9} → False := by
  intro a141 a70 a75 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {2, 9} {3, 4, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) a75)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c4682 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {2, 3, 7} → ¬ T {3, 6, 7} → ¬ T {3, 7, 9} → False := by
  intro a141 n68 n95 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {3, 7} {2, 6, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n68 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 7} = {2, 3, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) ht)

theorem c4685 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {3, 4, 7} → T {3, 6, 7} → T {3, 7, 9} → False := by
  intro a141 a88 a95 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {3, 7} {4, 6, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 7} = {3, 7, 9} by decide)) a99)

theorem c4689 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 3, 9} → T {3, 4, 9} → T {3, 7, 9} → False := by
  intro a141 a70 a90 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {3, 9} {2, 4, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c4694 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {2, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a141 n72 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {4, 6} {2, 3, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n72 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c4695 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 4, 6} → T {3, 4, 6} → T {4, 6, 7} → False := by
  intro a141 a72 a87 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {4, 6} {2, 3, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c4699 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a141 a72 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {4, 6} {2, 7, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c4700 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a141 n87 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {4, 6} {3, 7, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c4707 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a141 a73 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {4, 7} {2, 6, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c4708 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a141 n88 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {4, 7} {3, 6, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c4709 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {3, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a141 a88 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {4, 7} {3, 6, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c4717 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {3, 4, 9} → T {4, 6, 9} → T {4, 7, 9} → False := by
  intro a141 a90 a107 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {4, 9} {3, 6, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 9} = {3, 4, 9} by decide)) a90)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)

theorem c4719 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {2, 6, 7} → T {3, 6, 7} → T {4, 6, 7} → False := by
  intro a141 a80 a95 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {6, 7} {2, 3, 4} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)

theorem c4725 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {3, 6, 7} → T {4, 6, 7} → T {6, 7, 9} → False := by
  intro a141 a95 a105 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {6, 7} {3, 4, 9} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) a118)

theorem c4730 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {2, 6, 9} → ¬ T {4, 6, 9} → ¬ T {6, 7, 9} → False := by
  intro a141 n82 n107 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {6, 9} {2, 4, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n82 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 9} = {2, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) ht)

theorem c4733 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → T {3, 6, 9} → T {4, 6, 9} → T {6, 7, 9} → False := by
  intro a141 a97 a107 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 8} {6, 9} {3, 4, 7} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c4736 (h : TenSystem T Q) :
    Q {0, 1, 5, 8} → ¬ T {2, 7, 9} → ¬ T {3, 7, 9} → ¬ T {6, 7, 9} → False := by
  intro a141 n84 n99 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 1, 5, 8} {7, 9} {2, 3, 6} a141 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n84 (Eq.mp (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) ht)

theorem c4751 (h : TenSystem T Q) :
    Q {0, 1, 5, 9} → T {2, 4, 6} → T {3, 7, 8} → False := by
  intro a142 a72 a98
  have hc := h.complementary {0, 1, 5, 9} {2, 4, 6} a142 (by decide) (by decide)
  have he : ( {0, 1, 5, 9} : Finset Labels)ᶜ \ {2, 4, 6} = {3, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a72 a98

theorem c4865 (h : TenSystem T Q) :
    Q {0, 1, 5, 9} → T {3, 6, 7} → T {4, 6, 7} → T {6, 7, 8} → False := by
  intro a142 a95 a105 a117
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 1, 5, 9} {6, 7} {3, 4, 8} a142 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) a117)

theorem c4882 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → ¬ T {2, 3, 4} → ¬ T {5, 8, 9} → False := by
  intro a143 n65 n116
  have hc := h.complementary {0, 1, 6, 7} {2, 3, 4} a143 (by decide) (by decide)
  have he : ( {0, 1, 6, 7} : Finset Labels)ᶜ \ {2, 3, 4} = {5, 8, 9} := by decide
  rw [he] at hc
  exact n65 (hc.mpr n116)

theorem c4891 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → T {2, 4, 5} → T {3, 8, 9} → False := by
  intro a143 a71 a100
  have hc := h.complementary {0, 1, 6, 7} {2, 4, 5} a143 (by decide) (by decide)
  have he : ( {0, 1, 6, 7} : Finset Labels)ᶜ \ {2, 4, 5} = {3, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a71 a100

theorem c4895 (h : TenSystem T Q) :
    Q {0, 1, 6, 7} → T {2, 4, 9} → T {3, 5, 8} → False := by
  intro a143 a75 a93
  have hc := h.complementary {0, 1, 6, 7} {2, 4, 9} a143 (by decide) (by decide)
  have he : ( {0, 1, 6, 7} : Finset Labels)ᶜ \ {2, 4, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a75 a93

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases030
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases030.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c6355 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a153 a51 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 8} {4, 6} {1, 7, 9} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c6362 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → ¬ T {1, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a153 n52 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 8} {4, 7} {1, 6, 9} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c6363 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 4, 7} → T {4, 6, 7} → T {4, 7, 9} → False := by
  intro a153 a52 a105 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 8} {4, 7} {1, 6, 9} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c6409 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 6, 9} → T {4, 6, 9} → T {6, 7, 9} → False := by
  intro a153 a61 a107 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 8} {6, 9} {1, 4, 7} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) a107)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c6417 (h : TenSystem T Q) :
    Q {0, 2, 3, 8} → T {1, 7, 9} → T {4, 7, 9} → T {6, 7, 9} → False := by
  intro a153 a63 a109 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 8} {7, 9} {1, 4, 6} a153 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) a118)

theorem c6423 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 4, 5} → T {6, 7, 8} → False := by
  intro a154 a50 a117
  have hc := h.complementary {0, 2, 3, 9} {1, 4, 5} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 4, 5} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a50 a117

theorem c6424 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 4, 6} → ¬ T {5, 7, 8} → False := by
  intro a154 n51 n114
  have hc := h.complementary {0, 2, 3, 9} {1, 4, 6} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 4, 6} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n51 (hc.mpr n114)

theorem c6426 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 4, 7} → ¬ T {5, 6, 8} → False := by
  intro a154 n52 n112
  have hc := h.complementary {0, 2, 3, 9} {1, 4, 7} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n52 (hc.mpr n112)

theorem c6427 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 4, 7} → T {5, 6, 8} → False := by
  intro a154 a52 a112
  have hc := h.complementary {0, 2, 3, 9} {1, 4, 7} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 4, 7} = {5, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a52 a112

theorem c6428 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 4, 8} → ¬ T {5, 6, 7} → False := by
  intro a154 n53 n111
  have hc := h.complementary {0, 2, 3, 9} {1, 4, 8} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 4, 8} = {5, 6, 7} := by decide
  rw [he] at hc
  exact n53 (hc.mpr n111)

theorem c6430 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 5, 6} → ¬ T {4, 7, 8} → False := by
  intro a154 n55 n108
  have hc := h.complementary {0, 2, 3, 9} {1, 5, 6} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 5, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact n55 (hc.mpr n108)

theorem c6431 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 5, 6} → T {4, 7, 8} → False := by
  intro a154 a55 a108
  have hc := h.complementary {0, 2, 3, 9} {1, 5, 6} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 5, 6} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a55 a108

theorem c6434 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 5, 8} → ¬ T {4, 6, 7} → False := by
  intro a154 n57 n105
  have hc := h.complementary {0, 2, 3, 9} {1, 5, 8} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact n57 (hc.mpr n105)

theorem c6435 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 5, 8} → T {4, 6, 7} → False := by
  intro a154 a57 a105
  have hc := h.complementary {0, 2, 3, 9} {1, 5, 8} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 5, 8} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a57 a105

theorem c6436 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 6, 7} → ¬ T {4, 5, 8} → False := by
  intro a154 n59 n103
  have hc := h.complementary {0, 2, 3, 9} {1, 6, 7} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 6, 7} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n59 (hc.mpr n103)

theorem c6438 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 6, 8} → ¬ T {4, 5, 7} → False := by
  intro a154 n60 n102
  have hc := h.complementary {0, 2, 3, 9} {1, 6, 8} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 6, 8} = {4, 5, 7} := by decide
  rw [he] at hc
  exact n60 (hc.mpr n102)

theorem c6439 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 6, 8} → T {4, 5, 7} → False := by
  intro a154 a60 a102
  have hc := h.complementary {0, 2, 3, 9} {1, 6, 8} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 6, 8} = {4, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a60 a102

theorem c6441 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 7, 8} → T {4, 5, 6} → False := by
  intro a154 a62 a101
  have hc := h.complementary {0, 2, 3, 9} {1, 7, 8} a154 (by decide) (by decide)
  have he : ( {0, 2, 3, 9} : Finset Labels)ᶜ \ {1, 7, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a62 a101

theorem c6443 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 4, 5} → T {1, 4, 6} → T {1, 4, 7} → False := by
  intro a154 a50 a51 a52
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 9} {1, 4} {5, 6, 7} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 4} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 4} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 4} = {1, 4, 7} by decide)) a52)

theorem c6473 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 5, 7} → T {1, 6, 7} → T {1, 7, 8} → False := by
  intro a154 a56 a59 a62
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 9} {1, 7} {5, 6, 8} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 7} = {1, 5, 7} by decide)) a56)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 7} = {1, 7, 8} by decide)) a62)

theorem c6475 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 4, 8} → T {1, 5, 8} → T {1, 6, 8} → False := by
  intro a154 a53 a57 a60
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 9} {1, 8} {4, 5, 6} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 8} = {1, 4, 8} by decide)) a53)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 8} = {1, 6, 8} by decide)) a60)

theorem c6490 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 4, 6} → ¬ T {4, 5, 6} → ¬ T {4, 6, 7} → False := by
  intro a154 n51 n101 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 9} {4, 6} {1, 5, 7} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n51 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c6498 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 4, 7} → ¬ T {4, 5, 7} → ¬ T {4, 6, 7} → False := by
  intro a154 n52 n102 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 9} {4, 7} {1, 5, 6} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n102 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c6502 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 8} → False := by
  intro a154 n52 n105 n108
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 9} {4, 7} {1, 6, 8} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n52 (Eq.mp (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)

theorem c6531 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a154 a57 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 9} {5, 8} {1, 4, 6} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c6535 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → T {1, 5, 8} → T {5, 6, 8} → T {5, 7, 8} → False := by
  intro a154 a57 a112 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 3, 9} {5, 8} {1, 6, 7} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c6558 (h : TenSystem T Q) :
    Q {0, 2, 3, 9} → ¬ T {1, 7, 8} → ¬ T {5, 7, 8} → ¬ T {6, 7, 8} → False := by
  intro a154 n62 n114 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 3, 9} {7, 8} {1, 5, 6} a154 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n62 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 8} = {1, 7, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) ht)

theorem c6563 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → T {1, 3, 6} → T {7, 8, 9} → False := by
  intro a155 a46 a120
  have hc := h.complementary {0, 2, 4, 5} {1, 3, 6} a155 (by decide) (by decide)
  have he : ( {0, 2, 4, 5} : Finset Labels)ᶜ \ {1, 3, 6} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a46 a120

theorem c6625 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → T {1, 3, 6} → T {3, 6, 7} → T {3, 6, 9} → False := by
  intro a155 a46 a95 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 5} {3, 6} {1, 7, 9} a155 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 6} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 6} = {3, 6, 9} by decide)) a97)

theorem c6654 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → ¬ T {1, 6, 7} → ¬ T {3, 6, 7} → ¬ T {6, 7, 8} → False := by
  intro a155 n59 n95 n117
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 5} {6, 7} {1, 3, 8} a155 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n117 (Eq.mp (congrArg T (show insert (8 : Labels) {6, 7} = {6, 7, 8} by decide)) ht)

theorem c6669 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → T {3, 6, 8} → T {6, 7, 8} → T {6, 8, 9} → False := by
  intro a155 a96 a117 a119
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 5} {6, 8} {3, 7, 9} a155 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) a96)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) a119)

theorem c6671 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → T {1, 6, 9} → T {3, 6, 9} → T {6, 7, 9} → False := by
  intro a155 a61 a97 a118
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 5} {6, 9} {1, 3, 7} a155 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {6, 9} = {6, 7, 9} by decide)) a118)

theorem c6685 (h : TenSystem T Q) :
    Q {0, 2, 4, 5} → T {3, 7, 8} → T {6, 7, 8} → T {7, 8, 9} → False := by
  intro a155 a98 a117 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 5} {7, 8} {3, 6, 9} a155 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {7, 8} = {3, 7, 8} by decide)) a98)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {7, 8} = {6, 7, 8} by decide)) a117)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {7, 8} = {7, 8, 9} by decide)) a120)

theorem c6708 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {1, 3, 9} → ¬ T {5, 7, 8} → False := by
  intro a156 n49 n114
  have hc := h.complementary {0, 2, 4, 6} {1, 3, 9} a156 (by decide) (by decide)
  have he : ( {0, 2, 4, 6} : Finset Labels)ᶜ \ {1, 3, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n114)

theorem c6709 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → T {1, 3, 9} → T {5, 7, 8} → False := by
  intro a156 a49 a114
  have hc := h.complementary {0, 2, 4, 6} {1, 3, 9} a156 (by decide) (by decide)
  have he : ( {0, 2, 4, 6} : Finset Labels)ᶜ \ {1, 3, 9} = {5, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a49 a114

theorem c6721 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → T {1, 8, 9} → T {3, 5, 7} → False := by
  intro a156 a64 a92
  have hc := h.complementary {0, 2, 4, 6} {1, 8, 9} a156 (by decide) (by decide)
  have he : ( {0, 2, 4, 6} : Finset Labels)ᶜ \ {1, 8, 9} = {3, 5, 7} := by decide
  rw [he] at hc
  exact hc.mp a64 a92

theorem c6727 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → T {1, 3, 5} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a156 a45 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 6} {1, 3} {5, 8, 9} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c6757 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → T {1, 3, 9} → T {1, 5, 9} → T {1, 8, 9} → False := by
  intro a156 a49 a58 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 6} {1, 9} {3, 5, 8} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) a49)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 9} = {1, 5, 9} by decide)) a58)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c6786 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {1, 3, 9} → ¬ T {3, 5, 9} → ¬ T {3, 7, 9} → False := by
  intro a156 n49 n94 n99
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 6} {3, 9} {1, 5, 7} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n94 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 9} = {3, 5, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)

theorem c6790 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {1, 3, 9} → ¬ T {3, 7, 9} → ¬ T {3, 8, 9} → False := by
  intro a156 n49 n99 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 6} {3, 9} {1, 7, 8} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c6802 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {1, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 7, 8} → False := by
  intro a156 n57 n93 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 6} {5, 8} {1, 3, 7} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c6818 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → ¬ T {1, 7, 8} → ¬ T {3, 7, 8} → ¬ T {5, 7, 8} → False := by
  intro a156 n62 n98 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {0, 2, 4, 6} {7, 8} {1, 3, 5} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n62 (Eq.mp (congrArg T (show insert (1 : Labels) {7, 8} = {1, 7, 8} by decide)) ht)
  · exact n98 (Eq.mp (congrArg T (show insert (3 : Labels) {7, 8} = {3, 7, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (5 : Labels) {7, 8} = {5, 7, 8} by decide)) ht)

theorem c6835 (h : TenSystem T Q) :
    Q {0, 2, 4, 6} → T {1, 8, 9} → T {3, 8, 9} → T {5, 8, 9} → False := by
  intro a156 a64 a100 a116
  obtain ⟨w, hw, ht⟩ := three_neg h {0, 2, 4, 6} {8, 9} {1, 3, 5} a156 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {8, 9} = {1, 8, 9} by decide)) a64)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {8, 9} = {5, 8, 9} by decide)) a116)

theorem c6843 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 3, 5} → T {6, 8, 9} → False := by
  intro a157 a45 a119
  have hc := h.complementary {0, 2, 4, 7} {1, 3, 5} a157 (by decide) (by decide)
  have he : ( {0, 2, 4, 7} : Finset Labels)ᶜ \ {1, 3, 5} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a45 a119

theorem c6847 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → T {1, 3, 8} → T {5, 6, 9} → False := by
  intro a157 a48 a113
  have hc := h.complementary {0, 2, 4, 7} {1, 3, 8} a157 (by decide) (by decide)
  have he : ( {0, 2, 4, 7} : Finset Labels)ᶜ \ {1, 3, 8} = {5, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a48 a113

theorem c6848 (h : TenSystem T Q) :
    Q {0, 2, 4, 7} → ¬ T {1, 3, 9} → ¬ T {5, 6, 8} → False := by
  intro a157 n49 n112
  have hc := h.complementary {0, 2, 4, 7} {1, 3, 9} a157 (by decide) (by decide)
  have he : ( {0, 2, 4, 7} : Finset Labels)ᶜ \ {1, 3, 9} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n49 (hc.mpr n112)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases048
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases048.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c15953 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {0, 4, 7} → T {3, 5, 8} → False := by
  intro a222 a24 a93
  have hc := h.complementary {1, 2, 6, 9} {0, 4, 7} a222 (by decide) (by decide)
  have he : ( {1, 2, 6, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a24 a93

theorem c15959 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {0, 5, 8} → T {3, 4, 7} → False := by
  intro a222 a29 a88
  have hc := h.complementary {1, 2, 6, 9} {0, 5, 8} a222 (by decide) (by decide)
  have he : ( {1, 2, 6, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a29 a88

theorem c15986 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ T {0, 3, 7} → ¬ T {0, 4, 7} → ¬ T {0, 5, 7} → False := by
  intro a222 n19 n24 n28
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 9} {0, 7} {3, 4, 5} a222 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n19 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 7} = {0, 3, 7} by decide)) ht)
  · exact n24 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) ht)
  · exact n28 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 7} = {0, 5, 7} by decide)) ht)

theorem c15988 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ T {0, 3, 7} → ¬ T {0, 4, 7} → ¬ T {0, 7, 8} → False := by
  intro a222 n19 n24 n34
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 9} {0, 7} {3, 4, 8} a222 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n19 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 7} = {0, 3, 7} by decide)) ht)
  · exact n24 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) ht)
  · exact n34 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 7} = {0, 7, 8} by decide)) ht)

theorem c16009 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {3, 4, 5} → T {3, 4, 7} → T {3, 4, 8} → False := by
  intro a222 a86 a88 a89
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 9} {3, 4} {5, 7, 8} a222 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)

theorem c16026 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → ¬ T {0, 3, 8} → ¬ T {3, 4, 8} → ¬ T {3, 5, 8} → False := by
  intro a222 n20 n89 n93
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 6, 9} {3, 8} {0, 4, 5} a222 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n20 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 8} = {0, 3, 8} by decide)) ht)
  · exact n89 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 8} = {3, 4, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (5 : Labels) {3, 8} = {3, 5, 8} by decide)) ht)

theorem c16047 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {0, 4, 7} → T {4, 5, 7} → T {4, 7, 8} → False := by
  intro a222 a24 a102 a108
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 9} {4, 7} {0, 5, 8} a222 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 7} = {4, 5, 7} by decide)) a102)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)

theorem c16071 (h : TenSystem T Q) :
    Q {1, 2, 6, 9} → T {0, 5, 8} → T {4, 5, 8} → T {5, 7, 8} → False := by
  intro a222 a29 a103 a114
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 6, 9} {5, 8} {0, 4, 7} a222 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) a114)

theorem c16084 (h : TenSystem T Q) :
    Q {1, 2, 7, 8} → ¬ T {0, 3, 5} → ¬ T {4, 6, 9} → False := by
  intro a223 n17 n107
  have hc := h.complementary {1, 2, 7, 8} {0, 3, 5} a223 (by decide) (by decide)
  have he : ( {1, 2, 7, 8} : Finset Labels)ᶜ \ {0, 3, 5} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n17 (hc.mpr n107)

theorem c16097 (h : TenSystem T Q) :
    Q {1, 2, 7, 8} → T {0, 5, 6} → T {3, 4, 9} → False := by
  intro a223 a27 a90
  have hc := h.complementary {1, 2, 7, 8} {0, 5, 6} a223 (by decide) (by decide)
  have he : ( {1, 2, 7, 8} : Finset Labels)ᶜ \ {0, 5, 6} = {3, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a27 a90

theorem c16149 (h : TenSystem T Q) :
    Q {1, 2, 7, 8} → T {3, 4, 5} → T {3, 4, 6} → T {3, 4, 9} → False := by
  intro a223 a86 a87 a90
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 8} {3, 4} {5, 6, 9} a223 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {3, 4} = {3, 4, 9} by decide)) a90)

theorem c16184 (h : TenSystem T Q) :
    Q {1, 2, 7, 8} → ¬ T {0, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 9} → False := by
  intro a223 n23 n87 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 7, 8} {4, 6} {0, 3, 9} a223 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c16185 (h : TenSystem T Q) :
    Q {1, 2, 7, 8} → T {0, 4, 6} → T {3, 4, 6} → T {4, 6, 9} → False := by
  intro a223 a23 a87 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 8} {4, 6} {0, 3, 9} a223 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c16218 (h : TenSystem T Q) :
    Q {1, 2, 7, 8} → ¬ T {0, 6, 9} → ¬ T {4, 6, 9} → ¬ T {5, 6, 9} → False := by
  intro a223 n33 n107 n113
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 7, 8} {6, 9} {0, 4, 5} a223 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n33 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 9} = {0, 6, 9} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 9} = {4, 6, 9} by decide)) ht)
  · exact n113 (Eq.mp (congrArg T (show insert (5 : Labels) {6, 9} = {5, 6, 9} by decide)) ht)

theorem c16222 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ T {0, 3, 4} → ¬ T {5, 6, 8} → False := by
  intro a224 n16 n112
  have hc := h.complementary {1, 2, 7, 9} {0, 3, 4} a224 (by decide) (by decide)
  have he : ( {1, 2, 7, 9} : Finset Labels)ᶜ \ {0, 3, 4} = {5, 6, 8} := by decide
  rw [he] at hc
  exact n16 (hc.mpr n112)

theorem c16225 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 3, 5} → T {4, 6, 8} → False := by
  intro a224 a17 a106
  have hc := h.complementary {1, 2, 7, 9} {0, 3, 5} a224 (by decide) (by decide)
  have he : ( {1, 2, 7, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {4, 6, 8} := by decide
  rw [he] at hc
  exact hc.mp a17 a106

theorem c16226 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ T {0, 3, 6} → ¬ T {4, 5, 8} → False := by
  intro a224 n18 n103
  have hc := h.complementary {1, 2, 7, 9} {0, 3, 6} a224 (by decide) (by decide)
  have he : ( {1, 2, 7, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {4, 5, 8} := by decide
  rw [he] at hc
  exact n18 (hc.mpr n103)

theorem c16229 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 3, 8} → T {4, 5, 6} → False := by
  intro a224 a20 a101
  have hc := h.complementary {1, 2, 7, 9} {0, 3, 8} a224 (by decide) (by decide)
  have he : ( {1, 2, 7, 9} : Finset Labels)ᶜ \ {0, 3, 8} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a20 a101

theorem c16233 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 4, 6} → T {3, 5, 8} → False := by
  intro a224 a23 a93
  have hc := h.complementary {1, 2, 7, 9} {0, 4, 6} a224 (by decide) (by decide)
  have he : ( {1, 2, 7, 9} : Finset Labels)ᶜ \ {0, 4, 6} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a23 a93

theorem c16239 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 5, 8} → T {3, 4, 6} → False := by
  intro a224 a29 a87
  have hc := h.complementary {1, 2, 7, 9} {0, 5, 8} a224 (by decide) (by decide)
  have he : ( {1, 2, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a29 a87

theorem c16281 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 4, 8} → T {0, 5, 8} → T {0, 6, 8} → False := by
  intro a224 a25 a29 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 9} {0, 8} {4, 5, 6} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c16289 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {3, 4, 5} → T {3, 4, 6} → T {3, 4, 8} → False := by
  intro a224 a86 a87 a89
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 9} {3, 4} {5, 6, 8} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {3, 4} = {3, 4, 8} by decide)) a89)

theorem c16322 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ T {0, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 5, 6} → False := by
  intro a224 n23 n87 n101
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 7, 9} {4, 6} {0, 3, 5} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n101 (Eq.mp (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) ht)

theorem c16324 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → ¬ T {0, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 8} → False := by
  intro a224 n23 n87 n106
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 7, 9} {4, 6} {0, 3, 8} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n106 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) ht)

theorem c16327 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 4, 6} → T {4, 5, 6} → T {4, 6, 8} → False := by
  intro a224 a23 a101 a106
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 9} {4, 6} {0, 5, 8} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 6} = {4, 6, 8} by decide)) a106)

theorem c16349 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 5, 8} → T {3, 5, 8} → T {5, 6, 8} → False := by
  intro a224 a29 a93 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 9} {5, 8} {0, 3, 6} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c16351 (h : TenSystem T Q) :
    Q {1, 2, 7, 9} → T {0, 5, 8} → T {4, 5, 8} → T {5, 6, 8} → False := by
  intro a224 a29 a103 a112
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 7, 9} {5, 8} {0, 4, 6} a224 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 8} = {4, 5, 8} by decide)) a103)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) a112)

theorem c16365 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 3, 5} → T {4, 6, 7} → False := by
  intro a225 a17 a105
  have hc := h.complementary {1, 2, 8, 9} {0, 3, 5} a225 (by decide) (by decide)
  have he : ( {1, 2, 8, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {4, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a17 a105

theorem c16368 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 3, 7} → ¬ T {4, 5, 6} → False := by
  intro a225 n19 n101
  have hc := h.complementary {1, 2, 8, 9} {0, 3, 7} a225 (by decide) (by decide)
  have he : ( {1, 2, 8, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {4, 5, 6} := by decide
  rw [he] at hc
  exact n19 (hc.mpr n101)

theorem c16369 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 3, 7} → T {4, 5, 6} → False := by
  intro a225 a19 a101
  have hc := h.complementary {1, 2, 8, 9} {0, 3, 7} a225 (by decide) (by decide)
  have he : ( {1, 2, 8, 9} : Finset Labels)ᶜ \ {0, 3, 7} = {4, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a19 a101

theorem c16374 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 4, 7} → ¬ T {3, 5, 6} → False := by
  intro a225 n24 n91
  have hc := h.complementary {1, 2, 8, 9} {0, 4, 7} a225 (by decide) (by decide)
  have he : ( {1, 2, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {3, 5, 6} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n91)

theorem c16375 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 4, 7} → T {3, 5, 6} → False := by
  intro a225 a24 a91
  have hc := h.complementary {1, 2, 8, 9} {0, 4, 7} a225 (by decide) (by decide)
  have he : ( {1, 2, 8, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {3, 5, 6} := by decide
  rw [he] at hc
  exact hc.mp a24 a91

theorem c16376 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 5, 6} → ¬ T {3, 4, 7} → False := by
  intro a225 n27 n88
  have hc := h.complementary {1, 2, 8, 9} {0, 5, 6} a225 (by decide) (by decide)
  have he : ( {1, 2, 8, 9} : Finset Labels)ᶜ \ {0, 5, 6} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n27 (hc.mpr n88)

theorem c16384 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 3, 4} → ¬ T {0, 3, 5} → ¬ T {0, 3, 7} → False := by
  intro a225 n16 n17 n19
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 8, 9} {0, 3} {4, 5, 7} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n16 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) ht)
  · exact n17 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) ht)
  · exact n19 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) ht)

theorem c16388 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 3, 5} → ¬ T {0, 3, 6} → ¬ T {0, 3, 7} → False := by
  intro a225 n17 n18 n19
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 8, 9} {0, 3} {5, 6, 7} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n17 (Eq.mp (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) ht)
  · exact n18 (Eq.mp (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) ht)
  · exact n19 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) ht)

theorem c16417 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 3, 7} → T {0, 4, 7} → T {0, 6, 7} → False := by
  intro a225 a19 a24 a31
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 8, 9} {0, 7} {3, 4, 6} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 7} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 7} = {0, 6, 7} by decide)) a31)

theorem c16464 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 4, 6} → ¬ T {3, 4, 6} → ¬ T {4, 6, 7} → False := by
  intro a225 n23 n87 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 8, 9} {4, 6} {0, 3, 7} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n87 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)

theorem c16465 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 4, 6} → T {3, 4, 6} → T {4, 6, 7} → False := by
  intro a225 a23 a87 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 8, 9} {4, 6} {0, 3, 7} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c16467 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 4, 6} → T {4, 5, 6} → T {4, 6, 7} → False := by
  intro a225 a23 a101 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 8, 9} {4, 6} {0, 5, 7} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {4, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c16472 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 6, 7} → False := by
  intro a225 n24 n88 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 8, 9} {4, 7} {0, 3, 6} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)

theorem c16473 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 4, 7} → T {3, 4, 7} → T {4, 6, 7} → False := by
  intro a225 a24 a88 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 8, 9} {4, 7} {0, 3, 6} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c16483 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {0, 5, 6} → T {4, 5, 6} → T {5, 6, 7} → False := by
  intro a225 a27 a101 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 8, 9} {5, 6} {0, 4, 7} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {5, 6} = {4, 5, 6} by decide)) a101)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {5, 6} = {5, 6, 7} by decide)) a111)

theorem c16494 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → ¬ T {0, 6, 7} → ¬ T {3, 6, 7} → ¬ T {4, 6, 7} → False := by
  intro a225 n31 n95 n105
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 2, 8, 9} {6, 7} {0, 3, 4} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) ht)

theorem c16501 (h : TenSystem T Q) :
    Q {1, 2, 8, 9} → T {3, 6, 7} → T {4, 6, 7} → T {5, 6, 7} → False := by
  intro a225 a95 a105 a111
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 2, 8, 9} {6, 7} {3, 4, 5} a225 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {6, 7} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {6, 7} = {5, 6, 7} by decide)) a111)

theorem c16504 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → ¬ T {0, 2, 7} → ¬ T {6, 8, 9} → False := by
  intro a226 n13 n119
  have hc := h.complementary {1, 3, 4, 5} {0, 2, 7} a226 (by decide) (by decide)
  have he : ( {1, 3, 4, 5} : Finset Labels)ᶜ \ {0, 2, 7} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n119)

theorem c16530 (h : TenSystem T Q) :
    Q {1, 3, 4, 5} → ¬ T {0, 2, 6} → ¬ T {0, 6, 7} → ¬ T {0, 6, 8} → False := by
  intro a226 n12 n31 n32
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 5} {0, 6} {2, 7, 8} a226 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n31 (Eq.mp (congrArg T (show insert (7 : Labels) {0, 6} = {0, 6, 7} by decide)) ht)
  · exact n32 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases050
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases050.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c17174 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {0, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a230 n29 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {5, 8} {0, 6, 7} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c17176 (h : TenSystem T Q) :
    Q {1, 3, 4, 9} → ¬ T {2, 5, 8} → ¬ T {5, 6, 8} → ¬ T {5, 7, 8} → False := by
  intro a230 n78 n112 n114
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 4, 9} {5, 8} {2, 6, 7} a230 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)
  · exact n114 (Eq.mp (congrArg T (show insert (7 : Labels) {5, 8} = {5, 7, 8} by decide)) ht)

theorem c17203 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 2, 4} → T {7, 8, 9} → False := by
  intro a231 a10 a120
  have hc := h.complementary {1, 3, 5, 6} {0, 2, 4} a231 (by decide) (by decide)
  have he : ( {1, 3, 5, 6} : Finset Labels)ᶜ \ {0, 2, 4} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a10 a120

theorem c17205 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 2, 7} → T {4, 8, 9} → False := by
  intro a231 a13 a110
  have hc := h.complementary {1, 3, 5, 6} {0, 2, 7} a231 (by decide) (by decide)
  have he : ( {1, 3, 5, 6} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a13 a110

theorem c17207 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 2, 8} → T {4, 7, 9} → False := by
  intro a231 a14 a109
  have hc := h.complementary {1, 3, 5, 6} {0, 2, 8} a231 (by decide) (by decide)
  have he : ( {1, 3, 5, 6} : Finset Labels)ᶜ \ {0, 2, 8} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a14 a109

theorem c17211 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 4, 7} → T {2, 8, 9} → False := by
  intro a231 a24 a85
  have hc := h.complementary {1, 3, 5, 6} {0, 4, 7} a231 (by decide) (by decide)
  have he : ( {1, 3, 5, 6} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a85

theorem c17219 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 7, 9} → T {2, 4, 8} → False := by
  intro a231 a35 a74
  have hc := h.complementary {1, 3, 5, 6} {0, 7, 9} a231 (by decide) (by decide)
  have he : ( {1, 3, 5, 6} : Finset Labels)ᶜ \ {0, 7, 9} = {2, 4, 8} := by decide
  rw [he] at hc
  exact hc.mp a35 a74

theorem c17240 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → ¬ T {0, 2, 7} → ¬ T {0, 4, 7} → ¬ T {0, 7, 9} → False := by
  intro a231 n13 n24 n35
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 6} {0, 7} {2, 4, 9} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 7} = {0, 2, 7} by decide)) ht)
  · exact n24 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 7} = {0, 4, 7} by decide)) ht)
  · exact n35 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 7} = {0, 7, 9} by decide)) ht)

theorem c17255 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 2, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a231 a15 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 6} {0, 9} {2, 4, 7} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c17257 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 2, 9} → T {0, 4, 9} → T {0, 8, 9} → False := by
  intro a231 a15 a26 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 6} {0, 9} {2, 4, 8} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c17297 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 4, 7} → T {2, 4, 7} → T {4, 7, 9} → False := by
  intro a231 a24 a73 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 6} {4, 7} {0, 2, 9} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c17298 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → ¬ T {0, 4, 7} → ¬ T {4, 7, 8} → ¬ T {4, 7, 9} → False := by
  intro a231 n24 n108 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 6} {4, 7} {0, 8, 9} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n108 (Eq.mp (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c17299 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 4, 7} → T {4, 7, 8} → T {4, 7, 9} → False := by
  intro a231 a24 a108 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 6} {4, 7} {0, 8, 9} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 7} = {4, 7, 8} by decide)) a108)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c17315 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 4, 9} → T {4, 7, 9} → T {4, 8, 9} → False := by
  intro a231 a26 a109 a110
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 6} {4, 9} {0, 7, 8} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {4, 9} = {4, 8, 9} by decide)) a110)

theorem c17331 (h : TenSystem T Q) :
    Q {1, 3, 5, 6} → T {0, 7, 9} → T {4, 7, 9} → T {7, 8, 9} → False := by
  intro a231 a35 a109 a120
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 6} {7, 9} {0, 4, 8} a231 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {7, 9} = {4, 7, 9} by decide)) a109)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {7, 9} = {7, 8, 9} by decide)) a120)

theorem c17342 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {0, 2, 4} → ¬ T {6, 8, 9} → False := by
  intro a232 n10 n119
  have hc := h.complementary {1, 3, 5, 7} {0, 2, 4} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 2, 4} = {6, 8, 9} := by decide
  rw [he] at hc
  exact n10 (hc.mpr n119)

theorem c17343 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 2, 4} → T {6, 8, 9} → False := by
  intro a232 a10 a119
  have hc := h.complementary {1, 3, 5, 7} {0, 2, 4} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 2, 4} = {6, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a10 a119

theorem c17344 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {0, 2, 6} → ¬ T {4, 8, 9} → False := by
  intro a232 n12 n110
  have hc := h.complementary {1, 3, 5, 7} {0, 2, 6} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 8, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n110)

theorem c17346 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {0, 2, 8} → ¬ T {4, 6, 9} → False := by
  intro a232 n14 n107
  have hc := h.complementary {1, 3, 5, 7} {0, 2, 8} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 2, 8} = {4, 6, 9} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n107)

theorem c17351 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 4, 6} → T {2, 8, 9} → False := by
  intro a232 a23 a85
  have hc := h.complementary {1, 3, 5, 7} {0, 4, 6} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 4, 6} = {2, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a23 a85

theorem c17357 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 6, 8} → T {2, 4, 9} → False := by
  intro a232 a32 a75
  have hc := h.complementary {1, 3, 5, 7} {0, 6, 8} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 6, 8} = {2, 4, 9} := by decide
  rw [he] at hc
  exact hc.mp a32 a75

theorem c17361 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 8, 9} → T {2, 4, 6} → False := by
  intro a232 a36 a72
  have hc := h.complementary {1, 3, 5, 7} {0, 8, 9} a232 (by decide) (by decide)
  have he : ( {1, 3, 5, 7} : Finset Labels)ᶜ \ {0, 8, 9} = {2, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a36 a72

theorem c17365 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 2, 4} → T {0, 2, 6} → T {0, 2, 9} → False := by
  intro a232 a10 a12 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 7} {0, 2} {4, 6, 9} a232 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 2} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c17373 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 2, 4} → T {0, 4, 6} → T {0, 4, 9} → False := by
  intro a232 a10 a23 a26
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 7} {0, 4} {2, 6, 9} a232 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 4} = {0, 4, 9} by decide)) a26)

theorem c17378 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {0, 2, 6} → ¬ T {0, 4, 6} → ¬ T {0, 6, 8} → False := by
  intro a232 n12 n23 n32
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 7} {0, 6} {2, 4, 8} a232 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n23 (Eq.mp (congrArg T (show insert (4 : Labels) {0, 6} = {0, 4, 6} by decide)) ht)
  · exact n32 (Eq.mp (congrArg T (show insert (8 : Labels) {0, 6} = {0, 6, 8} by decide)) ht)

theorem c17387 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 2, 8} → T {0, 4, 8} → T {0, 6, 8} → False := by
  intro a232 a14 a25 a32
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 7} {0, 8} {2, 4, 6} a232 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 8} = {0, 2, 8} by decide)) a14)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 8} = {0, 4, 8} by decide)) a25)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 8} = {0, 6, 8} by decide)) a32)

theorem c17426 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → ¬ T {0, 2, 9} → ¬ T {2, 4, 9} → ¬ T {2, 6, 9} → False := by
  intro a232 n15 n75 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 7} {2, 9} {0, 4, 6} a232 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n75 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 9} = {2, 4, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) ht)

theorem c17437 (h : TenSystem T Q) :
    Q {1, 3, 5, 7} → T {0, 4, 6} → T {2, 4, 6} → T {4, 6, 9} → False := by
  intro a232 a23 a72 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 7} {4, 6} {0, 2, 9} a232 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c17483 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 2, 4} → T {6, 7, 9} → False := by
  intro a233 a10 a118
  have hc := h.complementary {1, 3, 5, 8} {0, 2, 4} a233 (by decide) (by decide)
  have he : ( {1, 3, 5, 8} : Finset Labels)ᶜ \ {0, 2, 4} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a10 a118

theorem c17484 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 2, 6} → ¬ T {4, 7, 9} → False := by
  intro a233 n12 n109
  have hc := h.complementary {1, 3, 5, 8} {0, 2, 6} a233 (by decide) (by decide)
  have he : ( {1, 3, 5, 8} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n109)

theorem c17485 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 2, 6} → T {4, 7, 9} → False := by
  intro a233 a12 a109
  have hc := h.complementary {1, 3, 5, 8} {0, 2, 6} a233 (by decide) (by decide)
  have he : ( {1, 3, 5, 8} : Finset Labels)ᶜ \ {0, 2, 6} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a12 a109

theorem c17487 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 2, 7} → T {4, 6, 9} → False := by
  intro a233 a13 a107
  have hc := h.complementary {1, 3, 5, 8} {0, 2, 7} a233 (by decide) (by decide)
  have he : ( {1, 3, 5, 8} : Finset Labels)ᶜ \ {0, 2, 7} = {4, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a13 a107

theorem c17493 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 7} → T {2, 6, 9} → False := by
  intro a233 a24 a82
  have hc := h.complementary {1, 3, 5, 8} {0, 4, 7} a233 (by decide) (by decide)
  have he : ( {1, 3, 5, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {2, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a82

theorem c17511 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 2, 4} → T {0, 4, 6} → T {0, 4, 7} → False := by
  intro a233 a10 a23 a24
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {0, 4} {2, 6, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 4} = {0, 2, 4} by decide)) a10)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 4} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 4} = {0, 4, 7} by decide)) a24)

theorem c17535 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 6, 9} → False := by
  intro a233 a15 a26 a33
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {0, 9} {2, 4, 6} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 9} = {0, 6, 9} by decide)) a33)

theorem c17537 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 2, 9} → T {0, 4, 9} → T {0, 7, 9} → False := by
  intro a233 a15 a26 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {0, 9} {2, 4, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 9} = {0, 4, 9} by decide)) a26)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c17552 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 2, 6} → ¬ T {2, 4, 6} → ¬ T {2, 6, 9} → False := by
  intro a233 n12 n72 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {2, 6} {0, 4, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (4 : Labels) {2, 6} = {2, 4, 6} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) ht)

theorem c17575 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 6} → T {2, 4, 6} → T {4, 6, 7} → False := by
  intro a233 a23 a72 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 6} {0, 2, 7} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)

theorem c17576 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 4, 6} → ¬ T {2, 4, 6} → ¬ T {4, 6, 9} → False := by
  intro a233 n23 n72 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {4, 6} {0, 2, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n72 (Eq.mp (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c17577 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 6} → T {2, 4, 6} → T {4, 6, 9} → False := by
  intro a233 a23 a72 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 6} {0, 2, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c17578 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 4, 6} → ¬ T {4, 6, 7} → ¬ T {4, 6, 9} → False := by
  intro a233 n23 n105 n107
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {4, 6} {0, 7, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n23 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) ht)
  · exact n107 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) ht)

theorem c17579 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a233 a23 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 6} {0, 7, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c17581 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {2, 4, 6} → T {4, 6, 7} → T {4, 6, 9} → False := by
  intro a233 a72 a105 a107
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 6} {2, 7, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 6} = {2, 4, 6} by decide)) a72)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {4, 6} = {4, 6, 7} by decide)) a105)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 6} = {4, 6, 9} by decide)) a107)

theorem c17583 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 7} → T {2, 4, 7} → T {4, 6, 7} → False := by
  intro a233 a24 a73 a105
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 7} {0, 2, 6} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) a105)

theorem c17585 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → T {0, 4, 7} → T {2, 4, 7} → T {4, 7, 9} → False := by
  intro a233 a24 a73 a109
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 3, 5, 8} {4, 7} {0, 2, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {4, 7} = {2, 4, 7} by decide)) a73)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) a109)

theorem c17586 (h : TenSystem T Q) :
    Q {1, 3, 5, 8} → ¬ T {0, 4, 7} → ¬ T {4, 6, 7} → ¬ T {4, 7, 9} → False := by
  intro a233 n24 n105 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 3, 5, 8} {4, 7} {0, 6, 9} a233 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n105 (Eq.mp (congrArg T (show insert (6 : Labels) {4, 7} = {4, 6, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases054
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases054.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c18851 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → T {0, 3, 9} → T {2, 3, 9} → T {3, 6, 9} → False := by
  intro a242 a21 a70 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 7} {3, 9} {0, 2, 6} a242 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)

theorem c18862 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → ¬ T {0, 6, 8} → ¬ T {3, 6, 8} → ¬ T {6, 8, 9} → False := by
  intro a242 n32 n96 n119
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 7} {6, 8} {0, 3, 9} a242 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n32 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 8} = {0, 6, 8} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 8} = {3, 6, 8} by decide)) ht)
  · exact n119 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 8} = {6, 8, 9} by decide)) ht)

theorem c18875 (h : TenSystem T Q) :
    Q {1, 4, 5, 7} → T {0, 8, 9} → T {2, 8, 9} → T {3, 8, 9} → False := by
  intro a242 a36 a85 a100
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 7} {8, 9} {0, 2, 3} a242 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {8, 9} = {0, 8, 9} by decide)) a36)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {8, 9} = {2, 8, 9} by decide)) a85)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {8, 9} = {3, 8, 9} by decide)) a100)

theorem c18889 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 9} → T {3, 6, 7} → False := by
  intro a243 a15 a95
  have hc := h.complementary {1, 4, 5, 8} {0, 2, 9} a243 (by decide) (by decide)
  have he : ( {1, 4, 5, 8} : Finset Labels)ᶜ \ {0, 2, 9} = {3, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a15 a95

theorem c18894 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 3, 9} → ¬ T {2, 6, 7} → False := by
  intro a243 n21 n80
  have hc := h.complementary {1, 4, 5, 8} {0, 3, 9} a243 (by decide) (by decide)
  have he : ( {1, 4, 5, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {2, 6, 7} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n80)

theorem c18896 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 6, 7} → ¬ T {2, 3, 9} → False := by
  intro a243 n31 n70
  have hc := h.complementary {1, 4, 5, 8} {0, 6, 7} a243 (by decide) (by decide)
  have he : ( {1, 4, 5, 8} : Finset Labels)ᶜ \ {0, 6, 7} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n31 (hc.mpr n70)

theorem c18903 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 3} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a243 a9 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {0, 2} {3, 6, 7} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c18913 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 3} → T {0, 3, 6} → T {0, 3, 9} → False := by
  intro a243 a9 a18 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {0, 3} {2, 6, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c18915 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 3} → T {0, 3, 7} → T {0, 3, 9} → False := by
  intro a243 a9 a19 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {0, 3} {2, 7, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c18937 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 9} → T {0, 3, 9} → T {0, 7, 9} → False := by
  intro a243 a15 a21 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {0, 9} {2, 3, 7} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c18943 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 3} → T {2, 3, 6} → T {2, 3, 7} → False := by
  intro a243 a9 a67 a68
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {2, 3} {0, 6, 7} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 3} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 3} = {2, 3, 7} by decide)) a68)

theorem c18954 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 2, 6} → ¬ T {2, 6, 7} → ¬ T {2, 6, 9} → False := by
  intro a243 n12 n80 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {2, 6} {0, 7, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n12 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 6} = {2, 6, 9} by decide)) ht)

theorem c18958 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 2, 7} → ¬ T {2, 3, 7} → ¬ T {2, 6, 7} → False := by
  intro a243 n13 n68 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {2, 7} {0, 3, 6} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) ht)
  · exact n68 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) ht)

theorem c18962 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 2, 7} → ¬ T {2, 6, 7} → ¬ T {2, 7, 9} → False := by
  intro a243 n13 n80 n84
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {2, 7} {0, 6, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) ht)
  · exact n84 (Eq.mp (congrArg T (show insert (9 : Labels) {2, 7} = {2, 7, 9} by decide)) ht)

theorem c18966 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 2, 9} → ¬ T {2, 3, 9} → ¬ T {2, 6, 9} → False := by
  intro a243 n15 n70 n82
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {2, 9} {0, 3, 6} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) ht)
  · exact n82 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 9} = {2, 6, 9} by decide)) ht)

theorem c18969 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 2, 9} → T {2, 3, 9} → T {2, 7, 9} → False := by
  intro a243 a15 a70 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {2, 9} {0, 3, 7} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)

theorem c18991 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 3, 9} → T {2, 3, 9} → T {3, 6, 9} → False := by
  intro a243 a21 a70 a97
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {3, 9} {0, 2, 6} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)

theorem c18995 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {0, 3, 9} → T {3, 6, 9} → T {3, 7, 9} → False := by
  intro a243 a21 a97 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {3, 9} {0, 6, 7} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c18997 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → T {2, 3, 9} → T {3, 6, 9} → T {3, 7, 9} → False := by
  intro a243 a70 a97 a99
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 8} {3, 9} {2, 6, 7} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) a70)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 9} = {3, 6, 9} by decide)) a97)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 9} = {3, 7, 9} by decide)) a99)

theorem c19000 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 6, 7} → ¬ T {2, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a243 n31 n80 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {6, 7} {0, 2, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c19002 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 6, 7} → ¬ T {3, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a243 n31 n95 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {6, 7} {0, 3, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n31 (Eq.mp (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c19004 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {2, 6, 7} → ¬ T {3, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a243 n80 n95 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {6, 7} {2, 3, 9} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n80 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) ht)
  · exact n95 (Eq.mp (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c19018 (h : TenSystem T Q) :
    Q {1, 4, 5, 8} → ¬ T {0, 7, 9} → ¬ T {3, 7, 9} → ¬ T {6, 7, 9} → False := by
  intro a243 n35 n99 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 5, 8} {7, 9} {0, 3, 6} a243 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n35 (Eq.mp (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) ht)
  · exact n99 (Eq.mp (congrArg T (show insert (3 : Labels) {7, 9} = {3, 7, 9} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (6 : Labels) {7, 9} = {6, 7, 9} by decide)) ht)

theorem c19023 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → T {0, 2, 3} → T {6, 7, 8} → False := by
  intro a244 a9 a117
  have hc := h.complementary {1, 4, 5, 9} {0, 2, 3} a244 (by decide) (by decide)
  have he : ( {1, 4, 5, 9} : Finset Labels)ᶜ \ {0, 2, 3} = {6, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a9 a117

theorem c19043 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → T {0, 2, 3} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a244 a9 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 9} {0, 2} {3, 6, 7} a244 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c19055 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → T {0, 2, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a244 a9 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 9} {0, 3} {2, 7, 8} a244 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c19091 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → T {0, 2, 6} → T {2, 3, 6} → T {2, 6, 7} → False := by
  intro a244 a12 a67 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 9} {2, 6} {0, 3, 7} a244 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 6} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 6} = {2, 3, 6} by decide)) a67)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 6} = {2, 6, 7} by decide)) a80)

theorem c19099 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → T {0, 2, 7} → T {2, 3, 7} → T {2, 6, 7} → False := by
  intro a244 a13 a68 a80
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 9} {2, 7} {0, 3, 6} a244 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {2, 7} = {2, 3, 7} by decide)) a68)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) a80)

theorem c19139 (h : TenSystem T Q) :
    Q {1, 4, 5, 9} → T {0, 6, 7} → T {2, 6, 7} → T {3, 6, 7} → False := by
  intro a244 a31 a80 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 5, 9} {6, 7} {0, 2, 3} a244 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) a80)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)

theorem c19163 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 3} → T {5, 8, 9} → False := by
  intro a245 a9 a116
  have hc := h.complementary {1, 4, 6, 7} {0, 2, 3} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 3} = {5, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a9 a116

theorem c19165 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 5} → T {3, 8, 9} → False := by
  intro a245 a11 a100
  have hc := h.complementary {1, 4, 6, 7} {0, 2, 5} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 5} = {3, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a11 a100

theorem c19167 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 8} → T {3, 5, 9} → False := by
  intro a245 a14 a94
  have hc := h.complementary {1, 4, 6, 7} {0, 2, 8} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 8} = {3, 5, 9} := by decide
  rw [he] at hc
  exact hc.mp a14 a94

theorem c19169 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 9} → T {3, 5, 8} → False := by
  intro a245 a15 a93
  have hc := h.complementary {1, 4, 6, 7} {0, 2, 9} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 2, 9} = {3, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a15 a93

theorem c19175 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 3, 9} → T {2, 5, 8} → False := by
  intro a245 a21 a78
  have hc := h.complementary {1, 4, 6, 7} {0, 3, 9} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 3, 9} = {2, 5, 8} := by decide
  rw [he] at hc
  exact hc.mp a21 a78

theorem c19176 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {2, 3, 9} → False := by
  intro a245 n29 n70
  have hc := h.complementary {1, 4, 6, 7} {0, 5, 8} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 9} := by decide
  rw [he] at hc
  exact n29 (hc.mpr n70)

theorem c19177 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 5, 8} → T {2, 3, 9} → False := by
  intro a245 a29 a70
  have hc := h.complementary {1, 4, 6, 7} {0, 5, 8} a245 (by decide) (by decide)
  have he : ( {1, 4, 6, 7} : Finset Labels)ᶜ \ {0, 5, 8} = {2, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a29 a70

theorem c19183 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 3} → T {0, 2, 5} → T {0, 2, 8} → False := by
  intro a245 a9 a11 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 7} {0, 2} {3, 5, 8} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 2} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 2} = {0, 2, 5} by decide)) a11)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c19191 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 3} → T {0, 3, 5} → T {0, 3, 8} → False := by
  intro a245 a9 a17 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 7} {0, 3} {2, 5, 8} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c19225 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 3} → T {2, 3, 5} → T {2, 3, 9} → False := by
  intro a245 a9 a66 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 7} {2, 3} {0, 5, 9} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {2, 3} = {2, 3, 5} by decide)) a66)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c19227 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 2, 3} → T {2, 3, 8} → T {2, 3, 9} → False := by
  intro a245 a9 a69 a70
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 7} {2, 3} {0, 8, 9} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {2, 3} = {0, 2, 3} by decide)) a9)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 3} = {2, 3, 8} by decide)) a69)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {2, 3} = {2, 3, 9} by decide)) a70)

theorem c19246 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {0, 2, 9} → ¬ T {2, 3, 9} → ¬ T {2, 5, 9} → False := by
  intro a245 n15 n70 n79
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 7} {2, 9} {0, 3, 5} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) ht)
  · exact n79 (Eq.mp (congrArg T (show insert (5 : Labels) {2, 9} = {2, 5, 9} by decide)) ht)

theorem c19248 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {0, 2, 9} → ¬ T {2, 3, 9} → ¬ T {2, 8, 9} → False := by
  intro a245 n15 n70 n85
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 7} {2, 9} {0, 3, 8} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n15 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 9} = {0, 2, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (3 : Labels) {2, 9} = {2, 3, 9} by decide)) ht)
  · exact n85 (Eq.mp (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) ht)

theorem c19272 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {0, 3, 9} → ¬ T {2, 3, 9} → ¬ T {3, 8, 9} → False := by
  intro a245 n21 n70 n100
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 7} {3, 9} {0, 2, 8} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n21 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) ht)
  · exact n70 (Eq.mp (congrArg T (show insert (2 : Labels) {3, 9} = {2, 3, 9} by decide)) ht)
  · exact n100 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 9} = {3, 8, 9} by decide)) ht)

theorem c19279 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → T {0, 5, 8} → T {2, 5, 8} → T {3, 5, 8} → False := by
  intro a245 a29 a78 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {1, 4, 6, 7} {5, 8} {0, 2, 3} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) a78)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c19280 (h : TenSystem T Q) :
    Q {1, 4, 6, 7} → ¬ T {0, 5, 8} → ¬ T {2, 5, 8} → ¬ T {5, 8, 9} → False := by
  intro a245 n29 n78 n116
  obtain ⟨w, hw, ht⟩ := three_pos h {1, 4, 6, 7} {5, 8} {0, 2, 9} a245 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n78 (Eq.mp (congrArg T (show insert (2 : Labels) {5, 8} = {2, 5, 8} by decide)) ht)
  · exact n116 (Eq.mp (congrArg T (show insert (9 : Labels) {5, 8} = {5, 8, 9} by decide)) ht)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases065
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases065.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c24639 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 5, 8} → T {1, 3, 6} → False := by
  intro a284 a29 a46
  have hc := h.complementary {2, 4, 7, 9} {0, 5, 8} a284 (by decide) (by decide)
  have he : ( {2, 4, 7, 9} : Finset Labels)ᶜ \ {0, 5, 8} = {1, 3, 6} := by decide
  rw [he] at hc
  exact hc.mp a29 a46

theorem c24643 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 1, 3} → T {0, 1, 5} → T {0, 1, 6} → False := by
  intro a284 a2 a4 a5
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 9} {0, 1} {3, 5, 6} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)

theorem c24647 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 1, 3} → T {0, 1, 6} → T {0, 1, 8} → False := by
  intro a284 a2 a5 a7
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 9} {0, 1} {3, 6, 8} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 1} = {0, 1, 8} by decide)) a7)

theorem c24653 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 1, 3} → T {0, 3, 5} → T {0, 3, 8} → False := by
  intro a284 a2 a17 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 9} {0, 3} {1, 5, 8} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 3} = {0, 3, 5} by decide)) a17)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c24703 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 1, 6} → T {1, 5, 6} → T {1, 6, 8} → False := by
  intro a284 a5 a55 a60
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 9} {1, 6} {0, 5, 8} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 6} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 6} = {1, 5, 6} by decide)) a55)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 6} = {1, 6, 8} by decide)) a60)

theorem c24724 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 3, 6} → ¬ T {1, 3, 6} → ¬ T {3, 6, 8} → False := by
  intro a284 n18 n46 n96
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 7, 9} {3, 6} {0, 1, 8} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n18 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 6} = {0, 3, 6} by decide)) ht)
  · exact n46 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 6} = {1, 3, 6} by decide)) ht)
  · exact n96 (Eq.mp (congrArg T (show insert (8 : Labels) {3, 6} = {3, 6, 8} by decide)) ht)

theorem c24742 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 5, 6} → ¬ T {3, 5, 6} → ¬ T {5, 6, 8} → False := by
  intro a284 n27 n91 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 7, 9} {5, 6} {0, 3, 8} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n27 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 6} = {0, 5, 6} by decide)) ht)
  · exact n91 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 6} = {3, 5, 6} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (8 : Labels) {5, 6} = {5, 6, 8} by decide)) ht)

theorem c24747 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → T {0, 5, 8} → T {1, 5, 8} → T {3, 5, 8} → False := by
  intro a284 a29 a57 a93
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 7, 9} {5, 8} {0, 1, 3} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) a29)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) a57)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) a93)

theorem c24748 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {1, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a284 n29 n57 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 7, 9} {5, 8} {0, 1, 6} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n57 (Eq.mp (congrArg T (show insert (1 : Labels) {5, 8} = {1, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c24750 (h : TenSystem T Q) :
    Q {2, 4, 7, 9} → ¬ T {0, 5, 8} → ¬ T {3, 5, 8} → ¬ T {5, 6, 8} → False := by
  intro a284 n29 n93 n112
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 4, 7, 9} {5, 8} {0, 3, 6} a284 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n29 (Eq.mp (congrArg T (show insert (0 : Labels) {5, 8} = {0, 5, 8} by decide)) ht)
  · exact n93 (Eq.mp (congrArg T (show insert (3 : Labels) {5, 8} = {3, 5, 8} by decide)) ht)
  · exact n112 (Eq.mp (congrArg T (show insert (6 : Labels) {5, 8} = {5, 6, 8} by decide)) ht)

theorem c24785 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → T {0, 1, 3} → T {0, 1, 5} → T {0, 1, 7} → False := by
  intro a285 a2 a4 a6
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 8, 9} {0, 1} {3, 5, 7} a285 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 1} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {0, 1} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 1} = {0, 1, 7} by decide)) a6)

theorem c24803 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → T {0, 1, 5} → T {0, 5, 6} → T {0, 5, 7} → False := by
  intro a285 a4 a27 a28
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 8, 9} {0, 5} {1, 6, 7} a285 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 5} = {0, 5, 6} by decide)) a27)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 5} = {0, 5, 7} by decide)) a28)

theorem c24827 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → T {0, 1, 3} → T {1, 3, 6} → T {1, 3, 7} → False := by
  intro a285 a2 a46 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 8, 9} {1, 3} {0, 6, 7} a285 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c24895 (h : TenSystem T Q) :
    Q {2, 4, 8, 9} → T {0, 6, 7} → T {1, 6, 7} → T {3, 6, 7} → False := by
  intro a285 a31 a59 a95
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 4, 8, 9} {6, 7} {0, 1, 3} a285 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {6, 7} = {0, 6, 7} by decide)) a31)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) a59)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {6, 7} = {3, 6, 7} by decide)) a95)

theorem c24903 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → T {0, 1, 3} → T {4, 8, 9} → False := by
  intro a286 a2 a110
  have hc := h.complementary {2, 5, 6, 7} {0, 1, 3} a286 (by decide) (by decide)
  have he : ( {2, 5, 6, 7} : Finset Labels)ᶜ \ {0, 1, 3} = {4, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a2 a110

theorem c24916 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → ¬ T {0, 4, 8} → ¬ T {1, 3, 9} → False := by
  intro a286 n25 n49
  have hc := h.complementary {2, 5, 6, 7} {0, 4, 8} a286 (by decide) (by decide)
  have he : ( {2, 5, 6, 7} : Finset Labels)ᶜ \ {0, 4, 8} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n25 (hc.mpr n49)

theorem c24965 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → T {0, 1, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a286 a2 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 7} {1, 3} {0, 4, 9} a286 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c24967 (h : TenSystem T Q) :
    Q {2, 5, 6, 7} → T {0, 1, 3} → T {1, 3, 8} → T {1, 3, 9} → False := by
  intro a286 a2 a48 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 7} {1, 3} {0, 8, 9} a286 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 3} = {1, 3, 8} by decide)) a48)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c25043 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 3} → T {4, 7, 9} → False := by
  intro a287 a2 a109
  have hc := h.complementary {2, 5, 6, 8} {0, 1, 3} a287 (by decide) (by decide)
  have he : ( {2, 5, 6, 8} : Finset Labels)ᶜ \ {0, 1, 3} = {4, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a2 a109

theorem c25045 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 4} → T {3, 7, 9} → False := by
  intro a287 a3 a99
  have hc := h.complementary {2, 5, 6, 8} {0, 1, 4} a287 (by decide) (by decide)
  have he : ( {2, 5, 6, 8} : Finset Labels)ᶜ \ {0, 1, 4} = {3, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a3 a99

theorem c25048 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {0, 1, 9} → ¬ T {3, 4, 7} → False := by
  intro a287 n8 n88
  have hc := h.complementary {2, 5, 6, 8} {0, 1, 9} a287 (by decide) (by decide)
  have he : ( {2, 5, 6, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n8 (hc.mpr n88)

theorem c25049 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 9} → T {3, 4, 7} → False := by
  intro a287 a8 a88
  have hc := h.complementary {2, 5, 6, 8} {0, 1, 9} a287 (by decide) (by decide)
  have he : ( {2, 5, 6, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {3, 4, 7} := by decide
  rw [he] at hc
  exact hc.mp a8 a88

theorem c25056 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {1, 3, 9} → False := by
  intro a287 n24 n49
  have hc := h.complementary {2, 5, 6, 8} {0, 4, 7} a287 (by decide) (by decide)
  have he : ( {2, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n49)

theorem c25057 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 4, 7} → T {1, 3, 9} → False := by
  intro a287 a24 a49
  have hc := h.complementary {2, 5, 6, 8} {0, 4, 7} a287 (by decide) (by decide)
  have he : ( {2, 5, 6, 8} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 9} := by decide
  rw [he] at hc
  exact hc.mp a24 a49

theorem c25073 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 3} → T {0, 3, 4} → T {0, 3, 9} → False := by
  intro a287 a2 a16 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 8} {0, 3} {1, 4, 9} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c25075 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 3} → T {0, 3, 7} → T {0, 3, 9} → False := by
  intro a287 a2 a19 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 8} {0, 3} {1, 7, 9} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c25097 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 9} → T {0, 3, 9} → T {0, 7, 9} → False := by
  intro a287 a8 a21 a35
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 8} {0, 9} {1, 3, 7} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {0, 9} = {0, 3, 9} by decide)) a21)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 9} = {0, 7, 9} by decide)) a35)

theorem c25107 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 3} → T {1, 3, 7} → T {1, 3, 9} → False := by
  intro a287 a2 a47 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 8} {1, 3} {0, 7, 9} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

theorem c25126 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {0, 1, 9} → ¬ T {1, 3, 9} → ¬ T {1, 4, 9} → False := by
  intro a287 n8 n49 n54
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 6, 8} {1, 9} {0, 3, 4} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (3 : Labels) {1, 9} = {1, 3, 9} by decide)) ht)
  · exact n54 (Eq.mp (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) ht)

theorem c25131 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 1, 9} → T {1, 4, 9} → T {1, 7, 9} → False := by
  intro a287 a8 a54 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 8} {1, 9} {0, 4, 7} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 9} = {1, 4, 9} by decide)) a54)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)

theorem c25150 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {0, 3, 9} → ¬ T {1, 3, 9} → ¬ T {3, 4, 9} → False := by
  intro a287 n21 n49 n90
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 6, 8} {3, 9} {0, 1, 4} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n21 (Eq.mp (congrArg T (show insert (0 : Labels) {3, 9} = {0, 3, 9} by decide)) ht)
  · exact n49 (Eq.mp (congrArg T (show insert (1 : Labels) {3, 9} = {1, 3, 9} by decide)) ht)
  · exact n90 (Eq.mp (congrArg T (show insert (4 : Labels) {3, 9} = {3, 4, 9} by decide)) ht)

theorem c25159 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → T {0, 4, 7} → T {1, 4, 7} → T {3, 4, 7} → False := by
  intro a287 a24 a52 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 8} {4, 7} {0, 1, 3} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c25162 (h : TenSystem T Q) :
    Q {2, 5, 6, 8} → ¬ T {0, 4, 7} → ¬ T {3, 4, 7} → ¬ T {4, 7, 9} → False := by
  intro a287 n24 n88 n109
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 6, 8} {4, 7} {0, 3, 9} a287 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n24 (Eq.mp (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) ht)
  · exact n88 (Eq.mp (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) ht)
  · exact n109 (Eq.mp (congrArg T (show insert (9 : Labels) {4, 7} = {4, 7, 9} by decide)) ht)

theorem c25183 (h : TenSystem T Q) :
    Q {2, 5, 6, 9} → T {0, 1, 3} → T {4, 7, 8} → False := by
  intro a288 a2 a108
  have hc := h.complementary {2, 5, 6, 9} {0, 1, 3} a288 (by decide) (by decide)
  have he : ( {2, 5, 6, 9} : Finset Labels)ᶜ \ {0, 1, 3} = {4, 7, 8} := by decide
  rw [he] at hc
  exact hc.mp a2 a108

theorem c25188 (h : TenSystem T Q) :
    Q {2, 5, 6, 9} → ¬ T {0, 1, 8} → ¬ T {3, 4, 7} → False := by
  intro a288 n7 n88
  have hc := h.complementary {2, 5, 6, 9} {0, 1, 8} a288 (by decide) (by decide)
  have he : ( {2, 5, 6, 9} : Finset Labels)ᶜ \ {0, 1, 8} = {3, 4, 7} := by decide
  rw [he] at hc
  exact n7 (hc.mpr n88)

theorem c25196 (h : TenSystem T Q) :
    Q {2, 5, 6, 9} → ¬ T {0, 4, 7} → ¬ T {1, 3, 8} → False := by
  intro a288 n24 n48
  have hc := h.complementary {2, 5, 6, 9} {0, 4, 7} a288 (by decide) (by decide)
  have he : ( {2, 5, 6, 9} : Finset Labels)ᶜ \ {0, 4, 7} = {1, 3, 8} := by decide
  rw [he] at hc
  exact n24 (hc.mpr n48)

theorem c25215 (h : TenSystem T Q) :
    Q {2, 5, 6, 9} → T {0, 1, 3} → T {0, 3, 7} → T {0, 3, 8} → False := by
  intro a288 a2 a19 a20
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 9} {0, 3} {1, 7, 8} a288 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 3} = {0, 3, 7} by decide)) a19)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 3} = {0, 3, 8} by decide)) a20)

theorem c25243 (h : TenSystem T Q) :
    Q {2, 5, 6, 9} → T {0, 1, 3} → T {1, 3, 4} → T {1, 3, 7} → False := by
  intro a288 a2 a44 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 6, 9} {1, 3} {0, 4, 7} a288 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c25329 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → T {0, 1, 9} → T {3, 4, 6} → False := by
  intro a289 a8 a87
  have hc := h.complementary {2, 5, 7, 8} {0, 1, 9} a289 (by decide) (by decide)
  have he : ( {2, 5, 7, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {3, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a8 a87

theorem c25334 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ T {0, 3, 9} → ¬ T {1, 4, 6} → False := by
  intro a289 n21 n51
  have hc := h.complementary {2, 5, 7, 8} {0, 3, 9} a289 (by decide) (by decide)
  have he : ( {2, 5, 7, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n21 (hc.mpr n51)

theorem c25335 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → T {0, 3, 9} → T {1, 4, 6} → False := by
  intro a289 a21 a51
  have hc := h.complementary {2, 5, 7, 8} {0, 3, 9} a289 (by decide) (by decide)
  have he : ( {2, 5, 7, 8} : Finset Labels)ᶜ \ {0, 3, 9} = {1, 4, 6} := by decide
  rw [he] at hc
  exact hc.mp a21 a51

theorem c25336 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ T {0, 4, 6} → ¬ T {1, 3, 9} → False := by
  intro a289 n23 n49
  have hc := h.complementary {2, 5, 7, 8} {0, 4, 6} a289 (by decide) (by decide)
  have he : ( {2, 5, 7, 8} : Finset Labels)ᶜ \ {0, 4, 6} = {1, 3, 9} := by decide
  rw [he] at hc
  exact n23 (hc.mpr n49)

theorem c25351 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → T {0, 1, 3} → T {0, 3, 4} → T {0, 3, 6} → False := by
  intro a289 a2 a16 a18
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 7, 8} {0, 3} {1, 4, 6} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {0, 3} = {0, 3, 4} by decide)) a16)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)

theorem c25355 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → T {0, 1, 3} → T {0, 3, 6} → T {0, 3, 9} → False := by
  intro a289 a2 a18 a21
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 7, 8} {0, 3} {1, 6, 9} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 3} = {0, 3, 6} by decide)) a18)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 3} = {0, 3, 9} by decide)) a21)

theorem c25368 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → ¬ T {0, 1, 6} → ¬ T {0, 3, 6} → ¬ T {0, 6, 9} → False := by
  intro a289 n5 n18 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {2, 5, 7, 8} {0, 6} {1, 3, 9} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n18 (Eq.mp (congrArg T (show insert (3 : Labels) {0, 6} = {0, 3, 6} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 6} = {0, 6, 9} by decide)) ht)

theorem c25385 (h : TenSystem T Q) :
    Q {2, 5, 7, 8} → T {0, 1, 3} → T {1, 3, 4} → T {1, 3, 9} → False := by
  intro a289 a2 a44 a49
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 5, 7, 8} {1, 3} {0, 4, 9} a289 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 3} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 3} = {1, 3, 9} by decide)) a49)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

-- Source module: OpenProofs.Lib.OAI.Geometry.Borsuk.FiniteCases.Cases067
section

/-!
Adapted from openai/math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Geometry/Borsuk/FiniteCases/Cases067.lean
Licensed under Apache 2.0; see the repository LICENSE.
Changes: project namespaces and imports, expanded local aliases,
and explicit sequencing for three module tactics.
-/


namespace OpenProofs.Lib.OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction
attribute [local instance] Classical.propDecidable
variable {T Q : Family}

theorem c26087 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 7} → False := by
  intro a294 a2 a45 a47
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {1, 3} {0, 5, 7} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 3} = {1, 3, 7} by decide)) a47)

theorem c26103 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 1, 5} → T {1, 4, 5} → T {1, 5, 7} → False := by
  intro a294 a4 a50 a56
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {1, 5} {0, 4, 7} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 5} = {0, 1, 5} by decide)) a4)
  · exact ht (Eq.mpr (congrArg T (show insert (4 : Labels) {1, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 5} = {1, 5, 7} by decide)) a56)

theorem c26121 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {1, 3, 4} → T {3, 4, 5} → T {3, 4, 7} → False := by
  intro a294 a44 a86 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {3, 4} {1, 5, 7} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {3, 4} = {1, 3, 4} by decide)) a44)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {3, 4} = {3, 4, 7} by decide)) a88)

theorem c26139 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 4, 5} → T {1, 4, 5} → T {3, 4, 5} → False := by
  intro a294 a22 a50 a86
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {4, 5} {0, 1, 3} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 5} = {0, 4, 5} by decide)) a22)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 5} = {1, 4, 5} by decide)) a50)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 5} = {3, 4, 5} by decide)) a86)

theorem c26147 (h : TenSystem T Q) :
    Q {2, 6, 8, 9} → T {0, 4, 7} → T {1, 4, 7} → T {3, 4, 7} → False := by
  intro a294 a24 a52 a88
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 6, 8, 9} {4, 7} {0, 1, 3} a294 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 7} = {0, 4, 7} by decide)) a24)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 7} = {1, 4, 7} by decide)) a52)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 7} = {3, 4, 7} by decide)) a88)

theorem c26168 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → ¬ T {0, 1, 6} → ¬ T {3, 4, 5} → False := by
  intro a295 n5 n86
  have hc := h.complementary {2, 7, 8, 9} {0, 1, 6} a295 (by decide) (by decide)
  have he : ( {2, 7, 8, 9} : Finset Labels)ᶜ \ {0, 1, 6} = {3, 4, 5} := by decide
  rw [he] at hc
  exact n5 (hc.mpr n86)

theorem c26172 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → ¬ T {0, 3, 5} → ¬ T {1, 4, 6} → False := by
  intro a295 n17 n51
  have hc := h.complementary {2, 7, 8, 9} {0, 3, 5} a295 (by decide) (by decide)
  have he : ( {2, 7, 8, 9} : Finset Labels)ᶜ \ {0, 3, 5} = {1, 4, 6} := by decide
  rw [he] at hc
  exact n17 (hc.mpr n51)

theorem c26175 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → T {0, 3, 6} → T {1, 4, 5} → False := by
  intro a295 a18 a50
  have hc := h.complementary {2, 7, 8, 9} {0, 3, 6} a295 (by decide) (by decide)
  have he : ( {2, 7, 8, 9} : Finset Labels)ᶜ \ {0, 3, 6} = {1, 4, 5} := by decide
  rw [he] at hc
  exact hc.mp a18 a50

theorem c26227 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → T {0, 1, 3} → T {1, 3, 5} → T {1, 3, 6} → False := by
  intro a295 a2 a45 a46
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 7, 8, 9} {1, 3} {0, 5, 6} a295 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 3} = {0, 1, 3} by decide)) a2)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {1, 3} = {1, 3, 5} by decide)) a45)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 3} = {1, 3, 6} by decide)) a46)

theorem c26259 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → T {0, 3, 4} → T {3, 4, 5} → T {3, 4, 6} → False := by
  intro a295 a16 a86 a87
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 7, 8, 9} {3, 4} {0, 5, 6} a295 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {3, 4} = {0, 3, 4} by decide)) a16)
  · exact ht (Eq.mpr (congrArg T (show insert (5 : Labels) {3, 4} = {3, 4, 5} by decide)) a86)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {3, 4} = {3, 4, 6} by decide)) a87)

theorem c26287 (h : TenSystem T Q) :
    Q {2, 7, 8, 9} → T {0, 4, 6} → T {1, 4, 6} → T {3, 4, 6} → False := by
  intro a295 a23 a51 a87
  obtain ⟨w, hw, ht⟩ := three_neg h {2, 7, 8, 9} {4, 6} {0, 1, 3} a295 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {4, 6} = {0, 4, 6} by decide)) a23)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {4, 6} = {1, 4, 6} by decide)) a51)
  · exact ht (Eq.mpr (congrArg T (show insert (3 : Labels) {4, 6} = {3, 4, 6} by decide)) a87)

theorem c26303 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 1, 2} → T {7, 8, 9} → False := by
  intro a296 a1 a120
  have hc := h.complementary {3, 4, 5, 6} {0, 1, 2} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 1, 2} = {7, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a120

theorem c26310 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {0, 2, 7} → ¬ T {1, 8, 9} → False := by
  intro a296 n13 n64
  have hc := h.complementary {3, 4, 5, 6} {0, 2, 7} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n13 (hc.mpr n64)

theorem c26311 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 2, 7} → T {1, 8, 9} → False := by
  intro a296 a13 a64
  have hc := h.complementary {3, 4, 5, 6} {0, 2, 7} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 2, 7} = {1, 8, 9} := by decide
  rw [he] at hc
  exact hc.mp a13 a64

theorem c26312 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {0, 2, 8} → ¬ T {1, 7, 9} → False := by
  intro a296 n14 n63
  have hc := h.complementary {3, 4, 5, 6} {0, 2, 8} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 2, 8} = {1, 7, 9} := by decide
  rw [he] at hc
  exact n14 (hc.mpr n63)

theorem c26317 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 7, 8} → T {1, 2, 9} → False := by
  intro a296 a34 a43
  have hc := h.complementary {3, 4, 5, 6} {0, 7, 8} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 7, 8} = {1, 2, 9} := by decide
  rw [he] at hc
  exact hc.mp a34 a43

theorem c26318 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {0, 7, 9} → ¬ T {1, 2, 8} → False := by
  intro a296 n35 n42
  have hc := h.complementary {3, 4, 5, 6} {0, 7, 9} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 7, 9} = {1, 2, 8} := by decide
  rw [he] at hc
  exact n35 (hc.mpr n42)

theorem c26320 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {0, 8, 9} → ¬ T {1, 2, 7} → False := by
  intro a296 n36 n41
  have hc := h.complementary {3, 4, 5, 6} {0, 8, 9} a296 (by decide) (by decide)
  have he : ( {3, 4, 5, 6} : Finset Labels)ᶜ \ {0, 8, 9} = {1, 2, 7} := by decide
  rw [he] at hc
  exact n36 (hc.mpr n41)

theorem c26331 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 1, 2} → T {0, 2, 7} → T {0, 2, 8} → False := by
  intro a296 a1 a13 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 6} {0, 2} {1, 7, 8} a296 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c26363 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 8} → False := by
  intro a296 a1 a41 a42
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 6} {1, 2} {0, 7, 8} a296 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 2} = {1, 2, 8} by decide)) a42)

theorem c26365 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a296 a1 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 6} {1, 2} {0, 7, 9} a296 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c26374 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → ¬ T {0, 1, 7} → ¬ T {1, 7, 8} → ¬ T {1, 7, 9} → False := by
  intro a296 n6 n62 n63
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 5, 6} {1, 7} {0, 8, 9} a296 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n6 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 7} = {0, 1, 7} by decide)) ht)
  · exact n62 (Eq.mp (congrArg T (show insert (8 : Labels) {1, 7} = {1, 7, 8} by decide)) ht)
  · exact n63 (Eq.mp (congrArg T (show insert (9 : Labels) {1, 7} = {1, 7, 9} by decide)) ht)

theorem c26391 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {0, 1, 9} → T {1, 7, 9} → T {1, 8, 9} → False := by
  intro a296 a8 a63 a64
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 6} {1, 9} {0, 7, 8} a296 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {1, 9} = {1, 8, 9} by decide)) a64)

theorem c26417 (h : TenSystem T Q) :
    Q {3, 4, 5, 6} → T {1, 2, 9} → T {2, 7, 9} → T {2, 8, 9} → False := by
  intro a296 a43 a84 a85
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 6} {2, 9} {1, 7, 8} a296 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {2, 9} = {1, 2, 9} by decide)) a43)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {2, 9} = {2, 7, 9} by decide)) a84)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {2, 9} = {2, 8, 9} by decide)) a85)

theorem c26450 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → ¬ T {0, 2, 6} → ¬ T {1, 8, 9} → False := by
  intro a297 n12 n64
  have hc := h.complementary {3, 4, 5, 7} {0, 2, 6} a297 (by decide) (by decide)
  have he : ( {3, 4, 5, 7} : Finset Labels)ᶜ \ {0, 2, 6} = {1, 8, 9} := by decide
  rw [he] at hc
  exact n12 (hc.mpr n64)

theorem c26471 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 8} → False := by
  intro a297 a1 a12 a14
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 7} {0, 2} {1, 6, 8} a297 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 2} = {0, 2, 8} by decide)) a14)

theorem c26473 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 9} → False := by
  intro a297 a1 a12 a15
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 7} {0, 2} {1, 6, 9} a297 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 2} = {0, 2, 9} by decide)) a15)

theorem c26480 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → ¬ T {0, 1, 6} → ¬ T {0, 2, 6} → ¬ T {0, 6, 9} → False := by
  intro a297 n5 n12 n33
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 5, 7} {0, 6} {1, 2, 9} a297 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n5 (Eq.mp (congrArg T (show insert (1 : Labels) {0, 6} = {0, 1, 6} by decide)) ht)
  · exact n12 (Eq.mp (congrArg T (show insert (2 : Labels) {0, 6} = {0, 2, 6} by decide)) ht)
  · exact n33 (Eq.mp (congrArg T (show insert (9 : Labels) {0, 6} = {0, 6, 9} by decide)) ht)

theorem c26497 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → T {0, 1, 9} → T {0, 2, 9} → T {0, 8, 9} → False := by
  intro a297 a8 a15 a36
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 7} {0, 9} {1, 2, 8} a297 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 9} = {0, 2, 9} by decide)) a15)
  · exact ht (Eq.mpr (congrArg T (show insert (8 : Labels) {0, 9} = {0, 8, 9} by decide)) a36)

theorem c26505 (h : TenSystem T Q) :
    Q {3, 4, 5, 7} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a297 a1 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 7} {1, 2} {0, 6, 9} a297 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c26583 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 2} → T {6, 7, 9} → False := by
  intro a298 a1 a118
  have hc := h.complementary {3, 4, 5, 8} {0, 1, 2} a298 (by decide) (by decide)
  have he : ( {3, 4, 5, 8} : Finset Labels)ᶜ \ {0, 1, 2} = {6, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a1 a118

theorem c26585 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 6} → T {2, 7, 9} → False := by
  intro a298 a5 a84
  have hc := h.complementary {3, 4, 5, 8} {0, 1, 6} a298 (by decide) (by decide)
  have he : ( {3, 4, 5, 8} : Finset Labels)ᶜ \ {0, 1, 6} = {2, 7, 9} := by decide
  rw [he] at hc
  exact hc.mp a5 a84

theorem c26587 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 7} → T {2, 6, 9} → False := by
  intro a298 a6 a82
  have hc := h.complementary {3, 4, 5, 8} {0, 1, 7} a298 (by decide) (by decide)
  have he : ( {3, 4, 5, 8} : Finset Labels)ᶜ \ {0, 1, 7} = {2, 6, 9} := by decide
  rw [he] at hc
  exact hc.mp a6 a82

theorem c26589 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 9} → T {2, 6, 7} → False := by
  intro a298 a8 a80
  have hc := h.complementary {3, 4, 5, 8} {0, 1, 9} a298 (by decide) (by decide)
  have he : ( {3, 4, 5, 8} : Finset Labels)ᶜ \ {0, 1, 9} = {2, 6, 7} := by decide
  rw [he] at hc
  exact hc.mp a8 a80

theorem c26597 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 6, 7} → T {1, 2, 9} → False := by
  intro a298 a31 a43
  have hc := h.complementary {3, 4, 5, 8} {0, 6, 7} a298 (by decide) (by decide)
  have he : ( {3, 4, 5, 8} : Finset Labels)ᶜ \ {0, 6, 7} = {1, 2, 9} := by decide
  rw [he] at hc
  exact hc.mp a31 a43

theorem c26600 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {0, 7, 9} → ¬ T {1, 2, 6} → False := by
  intro a298 n35 n40
  have hc := h.complementary {3, 4, 5, 8} {0, 7, 9} a298 (by decide) (by decide)
  have he : ( {3, 4, 5, 8} : Finset Labels)ᶜ \ {0, 7, 9} = {1, 2, 6} := by decide
  rw [he] at hc
  exact n35 (hc.mpr n40)

theorem c26605 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 2} → T {0, 1, 6} → T {0, 1, 9} → False := by
  intro a298 a1 a5 a8
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {0, 1} {2, 6, 9} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {0, 1} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 1} = {0, 1, 6} by decide)) a5)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {0, 1} = {0, 1, 9} by decide)) a8)

theorem c26611 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 2} → T {0, 2, 6} → T {0, 2, 7} → False := by
  intro a298 a1 a12 a13
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {0, 2} {1, 6, 7} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {0, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {0, 2} = {0, 2, 6} by decide)) a12)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {0, 2} = {0, 2, 7} by decide)) a13)

theorem c26643 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 7} → False := by
  intro a298 a1 a40 a41
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {1, 2} {0, 6, 7} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)

theorem c26645 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 2} → T {1, 2, 6} → T {1, 2, 9} → False := by
  intro a298 a1 a40 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {1, 2} {0, 6, 9} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 2} = {1, 2, 6} by decide)) a40)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c26647 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 2} → T {1, 2, 7} → T {1, 2, 9} → False := by
  intro a298 a1 a41 a43
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {1, 2} {0, 7, 9} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 2} = {0, 1, 2} by decide)) a1)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 2} = {1, 2, 7} by decide)) a41)
  · exact ht (Eq.mpr (congrArg T (show insert (9 : Labels) {1, 2} = {1, 2, 9} by decide)) a43)

theorem c26666 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {0, 1, 9} → ¬ T {1, 2, 9} → ¬ T {1, 6, 9} → False := by
  intro a298 n8 n43 n61
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 5, 8} {1, 9} {0, 2, 6} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n8 (Eq.mp (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) ht)
  · exact n43 (Eq.mp (congrArg T (show insert (2 : Labels) {1, 9} = {1, 2, 9} by decide)) ht)
  · exact n61 (Eq.mp (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) ht)

theorem c26671 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 1, 9} → T {1, 6, 9} → T {1, 7, 9} → False := by
  intro a298 a8 a61 a63
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {1, 9} {0, 6, 7} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {1, 9} = {0, 1, 9} by decide)) a8)
  · exact ht (Eq.mpr (congrArg T (show insert (6 : Labels) {1, 9} = {1, 6, 9} by decide)) a61)
  · exact ht (Eq.mpr (congrArg T (show insert (7 : Labels) {1, 9} = {1, 7, 9} by decide)) a63)

theorem c26682 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {0, 2, 7} → ¬ T {1, 2, 7} → ¬ T {2, 6, 7} → False := by
  intro a298 n13 n41 n80
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 5, 8} {2, 7} {0, 1, 6} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n13 (Eq.mp (congrArg T (show insert (0 : Labels) {2, 7} = {0, 2, 7} by decide)) ht)
  · exact n41 (Eq.mp (congrArg T (show insert (1 : Labels) {2, 7} = {1, 2, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (6 : Labels) {2, 7} = {2, 6, 7} by decide)) ht)

theorem c26704 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → ¬ T {1, 6, 7} → ¬ T {2, 6, 7} → ¬ T {6, 7, 9} → False := by
  intro a298 n59 n80 n118
  obtain ⟨w, hw, ht⟩ := three_pos h {3, 4, 5, 8} {6, 7} {1, 2, 9} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact n59 (Eq.mp (congrArg T (show insert (1 : Labels) {6, 7} = {1, 6, 7} by decide)) ht)
  · exact n80 (Eq.mp (congrArg T (show insert (2 : Labels) {6, 7} = {2, 6, 7} by decide)) ht)
  · exact n118 (Eq.mp (congrArg T (show insert (9 : Labels) {6, 7} = {6, 7, 9} by decide)) ht)

theorem c26715 (h : TenSystem T Q) :
    Q {3, 4, 5, 8} → T {0, 7, 9} → T {1, 7, 9} → T {2, 7, 9} → False := by
  intro a298 a35 a63 a84
  obtain ⟨w, hw, ht⟩ := three_neg h {3, 4, 5, 8} {7, 9} {0, 1, 2} a298 (by decide) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ht (Eq.mpr (congrArg T (show insert (0 : Labels) {7, 9} = {0, 7, 9} by decide)) a35)
  · exact ht (Eq.mpr (congrArg T (show insert (1 : Labels) {7, 9} = {1, 7, 9} by decide)) a63)
  · exact ht (Eq.mpr (congrArg T (show insert (2 : Labels) {7, 9} = {2, 7, 9} by decide)) a84)

end BorsukNine.FiniteObstruction

end OpenProofs.Lib.OAI
end

