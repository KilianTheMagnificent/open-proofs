import OpenProofs.Lib.MonochromaticQuantumGraph6x3Matchings

/-! Two canonical triples of monochromatic matchings. Each branch records a specified mixed
colouring, the matchings that could cancel it, and a further mixed colouring after that choice.
The finite checks compare these specified records against the fifteen perfect matchings. -/

open MonochromaticQuantumGraph

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3.Matchings

private abbrev Live (W : WeightsN 6 3 ℂ) (seen : List Record) := ∀ p ∈ seen, active W p

private abbrev assembled (seen : List Record) (p : Record) :=
  ∀ v, seen.any (fun r => decide (partner r.recordMatching v = partner p.recordMatching v ∧
    r.color v = p.color v ∧ r.color (partner p.recordMatching v) = p.color (partner p.recordMatching v))) = true

private abbrev compatible (seen : List Record) (p : Record) :=
  seen.all (fun r => decide (agrees r p)) = true

private theorem branch (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W) (seen : List Record)
    (live : Live W seen) (p : Record) (possible : List MId)
    (built : assembled seen p) (mixed : ¬ ∀ v, p.color v = p.color 0)
    (complete : ∀ m : MId, m ≠ p.recordMatching → compatible seen ⟨m, p.color⟩ → m ∈ possible)
    (next : ∀ m ∈ possible, Live W (⟨m, p.color⟩ :: seen) → False) : False := by
  have activeP : active W p := by
    intro v
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (built v)
    obtain ⟨he, h₁, h₂⟩ := of_decide_eq_true h
    have nz := live r hr v
    rwa [he, h₁, h₂] at nz
  obtain ⟨m, hm, hn⟩ := alternative W hW p activeP mixed
  have consistent : compatible seen ⟨m,p.color⟩ := by
    exact List.all_eq_true.mpr (fun r hr => decide_eq_true (agreeOfActive W hW (live r hr) hn))
  apply next m (complete m hm consistent)
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hn
  · exact live _ hr

private def bipartiteBase : List Record := [mono 0 0, mono 12 1, mono 7 2]

private def bipartitePivot : Record := ⟨2, ![0, 0, 2, 1, 1, 2]⟩

private def bipartiteASeen : List Record := ⟨1, bipartitePivot.color⟩ :: bipartiteBase

private def bipartiteAPivot : Record := ⟨6, ![2, 1, 1, 2, 0, 0]⟩

private def bipartiteAASeen : List Record := ⟨3, bipartiteAPivot.color⟩ :: bipartiteASeen

private def bipartiteAAPivot : Record := ⟨4, ![2, 2, 1, 1, 2, 2]⟩

private theorem bipartiteAACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteAASeen) : False := by
  apply branch W hW bipartiteAASeen live bipartiteAAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem bipartiteACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteASeen) : False := by
  apply branch W hW bipartiteASeen live bipartiteAPivot [3] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 3 := by simpa using hm
  exact bipartiteAACloses W hW

private def bipartiteBSeen : List Record := ⟨5, bipartitePivot.color⟩ :: bipartiteBase

private def bipartiteBPivot : Record := ⟨6, ![2, 1, 1, 2, 0, 0]⟩

private def bipartiteBASeen : List Record := ⟨9, bipartiteBPivot.color⟩ :: bipartiteBSeen

private def bipartiteBAPivot : Record := ⟨4, ![0, 2, 2, 2, 2, 0]⟩

private theorem bipartiteBACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteBASeen) : False := by
  apply branch W hW bipartiteBASeen live bipartiteBAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem bipartiteBCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteBSeen) : False := by
  apply branch W hW bipartiteBSeen live bipartiteBPivot [9] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 9 := by simpa using hm
  exact bipartiteBACloses W hW

private def bipartiteCSeen : List Record := ⟨10, bipartitePivot.color⟩ :: bipartiteBase

private def bipartiteCPivot : Record := ⟨6, ![2, 1, 1, 2, 0, 0]⟩

private def bipartiteCASeen : List Record := ⟨8, bipartiteCPivot.color⟩ :: bipartiteCSeen

private def bipartiteCAPivot : Record := ⟨11, ![0, 1, 0, 0, 1, 0]⟩

private theorem bipartiteCACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteCASeen) : False := by
  apply branch W hW bipartiteCASeen live bipartiteCAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem bipartiteCCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteCSeen) : False := by
  apply branch W hW bipartiteCSeen live bipartiteCPivot [8] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 8 := by simpa using hm
  exact bipartiteCACloses W hW

private theorem bipartiteCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W bipartiteBase) : False := by
  apply branch W hW bipartiteBase live bipartitePivot [1, 5, 10] (by decide) (by decide) (by decide)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact bipartiteACloses W hW
  · exact bipartiteBCloses W hW
  · exact bipartiteCCloses W hW

theorem bipartiteImpossible (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (h0 : active W (mono 0 0))    (h1 : active W (mono 12 1))    (h2 : active W (mono 7 2)) : False := by
  apply bipartiteCloses W hW
  intro p hp
  simp only [bipartiteBase, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private def prismBase : List Record := [mono 4 0, mono 10 1, mono 8 2]

private def prismPivot : Record := ⟨7, ![2, 0, 1, 2, 0, 1]⟩

private def prismASeen : List Record := ⟨0, prismPivot.color⟩ :: prismBase

private def prismAPivot : Record := ⟨1, ![2, 0, 2, 0, 2, 0]⟩

private def prismAASeen : List Record := ⟨12, prismAPivot.color⟩ :: prismASeen

private def prismAAPivot : Record := ⟨2, ![2, 0, 1, 0, 2, 1]⟩

private theorem prismAACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismAASeen) : False := by
  apply branch W hW prismAASeen live prismAAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem prismACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismASeen) : False := by
  apply branch W hW prismASeen live prismAPivot [12] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 12 := by simpa using hm
  exact prismAACloses W hW

private def prismBSeen : List Record := ⟨2, prismPivot.color⟩ :: prismBase

private def prismBPivot : Record := ⟨1, ![2, 0, 2, 0, 2, 0]⟩

private def prismBASeen : List Record := ⟨0, prismBPivot.color⟩ :: prismBSeen

private def prismBAPivot : Record := ⟨3, ![0, 1, 0, 1, 2, 0]⟩

private theorem prismBACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismBASeen) : False := by
  apply branch W hW prismBASeen live prismBAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem prismBCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismBSeen) : False := by
  apply branch W hW prismBSeen live prismBPivot [0] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 0 := by simpa using hm
  exact prismBACloses W hW

private def prismCSeen : List Record := ⟨6, prismPivot.color⟩ :: prismBase

private def prismCPivot : Record := ⟨3, ![0, 1, 0, 1, 0, 1]⟩

private def prismCASeen : List Record := ⟨0, prismCPivot.color⟩ :: prismCSeen

private def prismCAPivot : Record := ⟨1, ![0, 1, 2, 0, 2, 0]⟩

private theorem prismCACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismCASeen) : False := by
  apply branch W hW prismCASeen live prismCAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem prismCCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismCSeen) : False := by
  apply branch W hW prismCSeen live prismCPivot [0] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 0 := by simpa using hm
  exact prismCACloses W hW

private def prismDSeen : List Record := ⟨12, prismPivot.color⟩ :: prismBase

private def prismDPivot : Record := ⟨5, ![0, 2, 0, 2, 0, 2]⟩

private def prismDASeen : List Record := ⟨0, prismDPivot.color⟩ :: prismDSeen

private def prismDAPivot : Record := ⟨1, ![0, 2, 2, 0, 2, 0]⟩

private theorem prismDACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismDASeen) : False := by
  apply branch W hW prismDASeen live prismDAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem prismDCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismDSeen) : False := by
  apply branch W hW prismDSeen live prismDPivot [0] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 0 := by simpa using hm
  exact prismDACloses W hW

private def prismESeen : List Record := ⟨14, prismPivot.color⟩ :: prismBase

private def prismEPivot : Record := ⟨11, ![1, 2, 1, 2, 1, 2]⟩

private def prismEASeen : List Record := ⟨0, prismEPivot.color⟩ :: prismESeen

private def prismEAPivot : Record := ⟨1, ![1, 2, 2, 0, 2, 0]⟩

private theorem prismEACloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismEASeen) : False := by
  apply branch W hW prismEASeen live prismEAPivot [] (by decide) (by decide) (by decide)
  intro m hm
  simp at hm

private theorem prismECloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismESeen) : False := by
  apply branch W hW prismESeen live prismEPivot [0] (by decide) (by decide) (by decide)
  intro m hm
  obtain rfl : m = 0 := by simpa using hm
  exact prismEACloses W hW

private theorem prismCloses (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (live : Live W prismBase) : False := by
  apply branch W hW prismBase live prismPivot [0, 2, 6, 12, 14] (by decide) (by decide) (by decide)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact prismACloses W hW
  · exact prismBCloses W hW
  · exact prismCCloses W hW
  · exact prismDCloses W hW
  · exact prismECloses W hW

theorem prismImpossible (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    (h0 : active W (mono 4 0))    (h1 : active W (mono 10 1))    (h2 : active W (mono 8 2)) : False := by
  apply prismCloses W hW
  intro p hp
  simp only [prismBase, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

end OpenProofs.Lib.MonochromaticQuantumGraph6x3.Matchings
