import OpenProofs.Lib.MonochromaticQuantumGraph6x3Finale

/-! Relabel the alternating six-cycle of the first two monochromatic matchings. -/

open MonochromaticQuantumGraph
open OpenProofs.Lib.MonochromaticQuantumGraphSharp

namespace OpenProofs.Lib.MonochromaticQuantumGraph6x3.Matchings

/-- Follow the edges of the two matchings in alternation from vertex zero. -/
private def walk (m n : MId) : Vtx → Vtx :=
  let b := partner m 0
  let c := partner n b
  let d := partner m c
  let e := partner n d
  ![0, b, c, d, e, partner m e]

private abbrev Carries (order : Vtx → Vtx) (src dst : MId) :=
  ∀ v, order (partner src v) = partner dst (order v)

-- These tables check the given walk in each of the fifteen matching rows.
-- Its steps determine the vertex labels without choosing among permutations.
private theorem walkCorrect : ∀ m n : MId, disjoint m n →
    Function.Injective (walk m n) ∧ Carries (walk m n) 0 m ∧ Carries (walk m n) 12 n := by
  decide

private theorem prismWith (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W)
    {m : MId} (h₀ : active W (mono 0 0)) (h₁ : active W (mono 12 1)) (h₂ : active W (mono m 2))
    (order : Vtx → Vtx) (hord : Function.Injective order)
    (h4 : Carries order 4 0) (h10 : Carries order 10 12) (h8 : Carries order 8 m) : False := by
  let σ := Equiv.ofBijective order hord.bijective_of_finite
  exact prismImpossible _ (mqgs_relabelWeights_eqSystem W σ hW)
    (transfer σ h₀ h4) (transfer σ h₁ h10) (transfer σ h₂ h8)

theorem threeColorsImpossible (W : WeightsN 6 3 ℂ) (hW : EqSystemN 6 3 W) : False := by
  obtain ⟨m₀, h₀⟩ := existsMono W hW 0
  obtain ⟨m₁, h₁⟩ := existsMono W hW 1
  obtain ⟨inj, c₀, c₁⟩ := walkCorrect m₀ m₁ (disjointOfColors hW h₀ h₁ (by decide))
  let σ := Equiv.ofBijective (walk m₀ m₁) inj.bijective_of_finite
  let W' := mqgs_relabelWeights W σ
  have sol := mqgs_relabelWeights_eqSystem W σ hW
  have t₀ : active W' (mono 0 0) := transfer σ h₀ c₀
  have t₁ : active W' (mono 12 1) := transfer σ h₁ c₁
  obtain ⟨m, t₂⟩ := existsMono W' sol 2
  have candidates : ∀ m : MId, disjoint 0 m → disjoint 12 m → m = 7 ∨ m = 8 ∨ m = 4 ∨ m = 10 := by decide
  rcases candidates m (disjointOfColors sol t₀ t₂ (by decide)) (disjointOfColors sol t₁ t₂ (by decide))
    with rfl | rfl | rfl | rfl
  · exact bipartiteImpossible _ sol t₀ t₁ t₂
  · exact prismWith W' sol t₀ t₁ t₂ ![0,4,1,3,5,2] (by decide) (by decide) (by decide) (by decide)
  · exact prismWith W' sol t₀ t₁ t₂ ![1,3,0,4,2,5] (by decide) (by decide) (by decide) (by decide)
  · exact prismWith W' sol t₀ t₁ t₂ ![2,0,3,5,1,4] (by decide) (by decide) (by decide) (by decide)

end OpenProofs.Lib.MonochromaticQuantumGraph6x3.Matchings
