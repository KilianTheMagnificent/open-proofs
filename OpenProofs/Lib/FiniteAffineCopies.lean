import FormalConjectures.ErdosProblems.«120»
/-! Small affine copies of a finite set inside a positive-measure set. -/
namespace OpenProofs.Lib.FiniteAffineCopies
open Set MeasureTheory Filter
open scoped Topology Pointwise

theorem finite_set_compact_affine_copy (F : Finset ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hpos : 0<volume K) : ∃ a b : ℝ, a≠0 ∧ ∀ x∈F, a*x+b∈K := by
  classical
  have htrans : Tendsto (fun g : ℝ => volume ((g +ᵥ K) \ K)) (𝓝 0) (𝓝 0) :=
    tendsto_measure_vadd_sdiff_isCompact_isClosed (μ:=volume) hK hK.isClosed
  have hsum : Tendsto (fun a : ℝ => ∑ x∈F, volume (((a*x) +ᵥ K) \ K)) (𝓝 0) (𝓝 0) := by
    have hx (x : ℝ) : Tendsto (fun a : ℝ => volume (((a*x) +ᵥ K) \ K)) (𝓝 0) (𝓝 0) := by
      apply htrans.comp
      simpa using (continuous_mul_const x).tendsto (0:ℝ)
    simpa using tendsto_finsetSum F (fun x _ => hx x)
  have hsmall : ∀ᶠ a : ℝ in 𝓝 0, (∑ x∈F,volume (((a*x) +ᵥ K) \ K))<volume K :=
    hsum.eventually (gt_mem_nhds hpos)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let a := ε/2
  have ha : a≠0 := by dsimp [a]; linarith
  have hnear : dist a 0<ε := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by dsimp [a]; linarith)]
    dsimp [a]; linarith
  have hlt := hball hnear
  let bad : ℝ → Set ℝ := fun x => (fun b => a*x+b) ⁻¹' (((a*x) +ᵥ K) \ K)
  have hbad (x : ℝ) : volume (bad x)=volume (((a*x) +ᵥ K) \ K) :=
    measure_preimage_add volume (a*x) _
  have hex : ∃ b∈K, ∀ x∈F, a*x+b∈K := by
    by_contra hn
    push Not at hn
    have hcover : K⊆⋃ x∈F, bad x := by
      intro b hb
      obtain ⟨x,hx,hnot⟩ := hn b hb
      apply mem_iUnion₂.mpr
      refine ⟨x,hx,?_⟩
      change a*x+b∈((a*x) +ᵥ K) \ K
      refine ⟨?_,hnot⟩
      exact ⟨b,hb,rfl⟩
    have hle : volume K ≤ ∑ x∈F,volume (((a*x) +ᵥ K) \ K) := by
      calc
        _ ≤ volume (⋃ x∈F,bad x) := measure_mono hcover
        _ ≤ ∑ x∈F,volume (bad x) := measure_biUnion_finset_le F bad
        _ = _ := by simp_rw [hbad]
    exact (not_le_of_gt hlt) hle
  obtain ⟨b,_,hb⟩ := hex
  exact ⟨a,b,ha,hb⟩

theorem finite_set_finite_affine_copy {A E : Set ℝ} (hA : A.Finite) (hE : MeasurableSet E)
    (hpos : 0<volume E) : ∃ a b : ℝ, a≠0 ∧ (fun x => a*x+b) '' A ⊆ E := by
  classical
  obtain ⟨K,hKE,hK,hposK⟩ := hE.exists_lt_isCompact hpos
  obtain ⟨a,b,ha,hb⟩ := finite_set_compact_affine_copy hA.toFinset hK hposK
  refine ⟨a,b,ha,?_⟩
  rintro y ⟨x,hx,rfl⟩
  exact hKE (hb x (hA.mem_toFinset.mpr hx))

theorem finite_set_finite_not_for {A : Set ℝ} (hA : A.Finite) : ¬ Erdos120.Erdos120For A := by
  rintro ⟨E,hE,hpos,havoid⟩
  obtain ⟨a,b,ha,hab⟩ := finite_set_finite_affine_copy hA hE hpos
  exact havoid a b ha hab

end OpenProofs.Lib.FiniteAffineCopies
