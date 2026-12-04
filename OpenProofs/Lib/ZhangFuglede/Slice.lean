import Mathlib
import FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets

namespace OpenProofs.Lib.ZhangFuglede

open MeasureTheory Set Filter

/-- A union of half-open unit cubes with integer lower corners in F. -/
def cubes {d : ℕ} (F : Set (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x | (fun i => ⌊x i⌋) ∈ F}

theorem unique_center_ae {d : ℕ} {Ω : Set (Fin d → ℝ)} (h : tilesByTranslation Ω) :
    ∃ T : Set (Fin d → ℝ), ∀ᵐ x ∂volume, ∃! t : T, x - t.1 ∈ Ω := by
  obtain ⟨T, hT, hc, hd⟩ := h
  have : Countable T := hT.to_subtype
  have cov : ∀ᵐ x ∂volume, x ∈ ⋃ t ∈ T, translateSet Ω t := by
    apply mem_ae_iff.mpr
    rw [Set.compl_eq_univ_sdiff]
    exact hc
  have dis : ∀ᵐ x ∂volume, ∀ t u : T, t ≠ u →
      x ∉ translateSet Ω t.1 ∩ translateSet Ω u.1 := by
    apply ae_all_iff.mpr
    intro t
    apply ae_all_iff.mpr
    intro u
    by_cases he : t = u
    · simp [he]
    · have hm := hd t.2 u.2 (fun eq => he (Subtype.ext eq))
      have ha : ∀ᵐ x ∂volume, x ∉ translateSet Ω t.1 ∩ translateSet Ω u.1 := compl_mem_ae_iff.mpr hm
      filter_upwards [ha] with x hx
      exact fun _ => hx
  refine ⟨T, ?_⟩
  filter_upwards [cov, dis] with x hx hxdis
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨⟨t, ht⟩, hxt, ?_⟩
  intro u hu
  by_contra hne
  exact hxdis u ⟨t,ht⟩ hne ⟨hu,hxt⟩

/-- Restrict a real-space tiling to a single generic translate of the integer lattice. -/
theorem lattice_tiling_of_cube_tiling {d : ℕ} {F : Set (Fin d → ℤ)}
    (h : tilesByTranslation (cubes F)) :
    ∃ S : Set (Fin d → ℤ), ∀ m : Fin d → ℤ, ∃! s : S, m - s.1 ∈ F := by
  classical
  obtain ⟨T, ht⟩ := unique_center_ae h
  have allm : ∀ᵐ x ∂volume, ∀ m : Fin d → ℤ,
      ∃! t : T, (x + (fun i => (m i : ℝ))) - t.1 ∈ cubes F := by
    apply ae_all_iff.mpr
    intro m
    exact (measurePreserving_add_right volume (fun i => (m i : ℝ))).quasiMeasurePreserving.ae ht
  obtain ⟨x,hx⟩ := allm.exists
  let b (t : T) (i : Fin d) : ℤ := -⌊x i - t.1 i⌋
  have equivalence (m : Fin d → ℤ) (t : T) :
      (x + (fun i => (m i : ℝ))) - t.1 ∈ cubes F ↔ m - b t ∈ F := by
    change ((fun i => ⌊x i + (m i : ℝ) - t.1 i⌋) ∈ F) ↔ _
    have eqn : (fun i => ⌊x i + (m i : ℝ) - t.1 i⌋) = m - b t := by
      funext i
      rw [show x i + (m i : ℝ) - t.1 i = (x i - t.1 i) + (m i : ℝ) by ring, Int.floor_add_intCast]
      simp [b, add_comm]
    rw [eqn]
  refine ⟨Set.range b, fun m => ?_⟩
  obtain ⟨t, htmem, htuniq⟩ := hx m
  refine ⟨⟨b t, ⟨t,rfl⟩⟩, (equivalence m t).mp htmem, ?_⟩
  rintro ⟨_,u,rfl⟩ hu
  exact Subtype.ext (congrArg b (htuniq u ((equivalence m u).mpr hu)))

/-- An integer tile supported on an embedded subgroup must tile that subgroup. -/
theorem tiling_of_embedded_tiling {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G →+ H) (he : Function.Injective e) (F : Set G)
    (tile : ∃ S : Set H, ∀ h : H, ∃! t : S, h - t.1 ∈ e '' F) :
    ∃ R : Set G, ∀ g : G, ∃! r : R, g - r.1 ∈ F := by
  obtain ⟨S, hS⟩ := tile
  refine ⟨e ⁻¹' S, fun g => ?_⟩
  obtain ⟨t, ⟨f, hf, eqf⟩, htuniq⟩ := hS (e g)
  have eqt : e (g-f) = t.1 := by rw [map_sub, eqf]; abel
  refine ⟨⟨g-f, show e (g-f) ∈ S from eqt ▸ t.2⟩, ?_, ?_⟩
  · simpa using hf
  · intro r hr
    have herr : e g - e r.1 ∈ e '' F := ⟨g-r.1, hr, map_sub _ _ _⟩
    have equ := htuniq ⟨e r.1,r.2⟩ herr
    apply Subtype.ext
    apply he
    exact (congrArg Subtype.val equ).trans eqt.symm

/-- One failure to tile the planar integer lattice rules out real cube tilings after padding. -/
theorem no_cube_tiling_of_no_lattice_tiling {d : ℕ} (e : (Fin 2 → ℤ) →+ (Fin d → ℤ))
    (he : Function.Injective e) (F : Set (Fin 2 → ℤ))
    (hF : ¬ ∃ R : Set (Fin 2 → ℤ), ∀ g : Fin 2 → ℤ, ∃! r : R, g - r.1 ∈ F) :
    ¬ tilesByTranslation (cubes (e '' F)) := fun h =>
  hF (tiling_of_embedded_tiling e he F (lattice_tiling_of_cube_tiling h))

def cell {d : ℕ} (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (m i : ℝ) ((m i : ℝ) + 1)

theorem mem_cell {d : ℕ} (m : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ cell m ↔ (fun i => ⌊x i⌋) = m := by
  simp [cell, Set.mem_pi, funext_iff, Int.floor_eq_iff]

theorem cubes_geometry {d : ℕ} (F : Finset (Fin d → ℤ)) :
    Bornology.IsBounded (cubes (F : Set (Fin d → ℤ))) ∧
      MeasurableSet (cubes (F : Set (Fin d → ℤ))) ∧
      volume (cubes (F : Set (Fin d → ℤ))) = F.card := by
  classical
  have hu : cubes (F : Set (Fin d → ℤ)) = ⋃ m ∈ F, cell m := by
    ext x
    simp [cubes, mem_cell]
  have hm (m : Fin d → ℤ) : MeasurableSet (cell m) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hv (m : Fin d → ℤ) : volume (cell m) = 1 := by
    simp [cell, Real.volume_pi_Ico]
  rw [hu]
  refine ⟨(Bornology.isBounded_biUnion_finset _).2 (fun m _ => ?_), ?_, ?_⟩
  · exact Bornology.IsBounded.pi (fun i => (Metric.isBounded_Icc (m i : ℝ) ((m i : ℝ)+1)).subset Set.Ico_subset_Icc_self)
  · exact F.finite_toSet.measurableSet_biUnion fun m _ => hm m
  · rw [measure_biUnion_finset (f := cell) _ (fun m _ => hm m)]
    · simp [hv]
    · intro m _ n _ hmn
      exact Set.disjoint_left.mpr fun x hxm hxn => hmn (((mem_cell m x).mp hxm).symm.trans ((mem_cell n x).mp hxn))

/-- The exact finite arithmetic used by the aligned-cell boundary argument. -/
theorem boundary_budget_49 :
    4 * 720 * (10000 + 2*49)^2 < 60 * 49 * 10000^2 ∧ 60 * 49^2 = 144060 := by decide

end OpenProofs.Lib.ZhangFuglede
