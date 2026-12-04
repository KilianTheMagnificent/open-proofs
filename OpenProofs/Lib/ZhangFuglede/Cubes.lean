import OpenProofs.Lib.ZhangFuglede.Characters
import OpenProofs.Lib.ZhangFuglede.Slice
import OpenProofs.Lib.ZhangFuglede.CubeFourier

namespace OpenProofs.Lib.ZhangFuglede

open Set MeasureTheory Filter UnitAddTorus
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ}
local instance zf_fold_measure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem zf_exp_add (f g x : Fin d → ℝ) :
    exponentialCharacter (f+g) x = exponentialCharacter f x * exponentialCharacter g x := by
  simp only [zf_exp, ← zf_ch_add, zf_dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem zf_exp_add_x (f x y : Fin d → ℝ) :
    exponentialCharacter f (x+y) = exponentialCharacter f x * exponentialCharacter f y := by
  simp only [zf_exp, ← zf_ch_add, zf_dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem zf_exp_sub (f g x : Fin d → ℝ) :
    exponentialCharacter (f-g) x = exponentialCharacter f x * conj (exponentialCharacter g x) := by
  simp only [zf_exp, ← zf_ch_sub, zf_dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem zf_int_exp (m a : Fin d → ℤ) : exponentialCharacter (zf_real m) (zf_real a) = 1 := by
  rw [zf_exp]
  convert zf_ch_int (∑ i, m i * a i) using 2
  simp [zf_dot,zf_real]

theorem zf_unit_int (m : Fin d → ℤ) (hm : m ≠ 0) :
    ∫ x in unitCube d, exponentialCharacter (zf_real m) x = 0 := by
  let q := {x : Fin d → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin d → ℝ) i) (((0 : Fin d → ℝ) i)+1)}
  have hq : volume.restrict (unitCube d) = volume.restrict q := by
    apply Measure.restrict_congr_set
    have h₁ := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Fin d → ℝ)) (g := (1 : Fin d → ℝ))
    have h₂ := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Fin d → ℝ)) (g := (1 : Fin d → ℝ))
    simpa [unitCube, q, Set.pi, volume_pi] using h₁.trans h₂.symm
  have H := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 m
  rw [if_neg (Ne.symm hm), ContinuousMap.inner_toLp] at H
  simp [mFourier_zero] at H
  have he := integral_preimage (fun t => mFourier m t) (0 : Fin d → ℝ)
  rw [hq]
  change (∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin d → ℝ) i) (((0 : Fin d → ℝ) i)+1)},
    exponentialCharacter (fun i => (m i : ℝ)) x) = 0
  simpa only [integer_character] using he.symm.trans H

theorem zf_pre_cell (a : Fin d → ℤ) :
    (fun x : Fin d → ℝ => x + zf_real a) ⁻¹' cell a = unitCube d := by
  ext x
  simp only [mem_preimage, cell, unitCube, mem_univ_pi, Set.mem_Ico, Pi.add_apply, zf_real]
  constructor <;> intro h i <;> have := h i <;> constructor <;> linarith

theorem zf_shift_pres (a : Fin d → ℤ) :
    MeasurePreserving (fun x : Fin d → ℝ => x + zf_real a)
      (volume.restrict (unitCube d)) (volume.restrict (cell a)) := by
  rw [← zf_pre_cell a]
  exact (measurePreserving_add_right volume (zf_real a)).restrict_preimage_emb
    (Homeomorph.addRight (zf_real a)).measurableEmbedding _

theorem zf_cells {I : Type*} (A : I → Fin d → ℤ) :
    cubes (Set.range A) = ⋃ i, cell (A i) := by
  ext x
  simp [cubes, mem_cell, eq_comm]

theorem zf_subcell {I : Type*} (A : I → Fin d → ℤ) (i : I) : cell (A i) ⊆ cubes (Set.range A) := by
  rw [zf_cells]
  exact subset_iUnion (fun j => cell (A j)) i

/-- Split a Lebesgue integral into integrals over unit cubes translated to the origin. -/
theorem zf_split {I : Type*} [Fintype I] {A : I → Fin d → ℤ} (hA : Function.Injective A)
    {f : (Fin d → ℝ) → ℂ} (hf : IntegrableOn f (cubes (Set.range A))) :
    ∫ x in cubes (Set.range A), f x = ∑ i, ∫ x in unitCube d, f (x + zf_real (A i)) := by
  have hm (i : I) : MeasurableSet (cell (A i)) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hd : Pairwise (fun i j => Disjoint (cell (A i)) (cell (A j))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x h k => hij (hA (((mem_cell _ _).mp h).symm.trans ((mem_cell _ _).mp k)))
  rw [zf_cells, integral_iUnion_fintype hm hd (fun i => hf.mono_set (zf_subcell A i))]
  exact Finset.sum_congr rfl fun i _ => ((zf_shift_pres (A i)).integral_comp
    (Homeomorph.addRight (zf_real (A i))).measurableEmbedding f).symm

theorem zf_mem_weight {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 μ)
    (w : Fin d → ℝ) : MemLp (fun x => f x * conj (exponentialCharacter w x)) 2 μ := by
  apply hf.of_le (hf.aestronglyMeasurable.mul ((Complex.continuous_conj.comp
    (continuous_exponentialCharacter w)).aestronglyMeasurable))
  exact ae_of_all _ fun x => by simp [norm_exponentialCharacter]

def zf_fold {I : Type*} [Fintype I] (A : I → Fin d → ℤ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ := ∑ i, f (x + zf_real (A i)) * conj (exponentialCharacter w (x + zf_real (A i)))

theorem zf_fold_lp {I : Type*} [Fintype I] (A : I → Fin d → ℤ) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubes (Set.range A)))) :
    MemLp (zf_fold A w f) 2 (volume.restrict (unitCube d)) := by
  apply memLp_finsetSum
  intro i _
  exact ((zf_mem_weight hf w).mono_measure (Measure.restrict_mono (zf_subcell A i) le_rfl)).comp_measurePreserving
    (zf_shift_pres (A i))

theorem zf_index_geometry {I : Type*} [Fintype I] {A : I → Fin d → ℤ} (ha : Function.Injective A) :
    Bornology.IsBounded (cubes (Set.range A)) ∧ MeasurableSet (cubes (Set.range A)) ∧
      volume (cubes (Set.range A)) = Fintype.card I := by
  classical
  let e : I ↪ (Fin d → ℤ) := ⟨A,ha⟩
  have h : ((Finset.univ.map e : Finset _) : Set _) = Set.range A := by ext x; simp [e]
  simpa only [h, Finset.card_map, Finset.card_univ] using cubes_geometry (Finset.univ.map e)

theorem zf_fold_coeff {I : Type*} [Fintype I] {A : I → Fin d → ℤ} (ha : Function.Injective A)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubes (Set.range A))))
    (w : Fin d → ℝ) (m : Fin d → ℤ) :
    (∫ x in unitCube d, exponentialCharacter (zf_real m) x * zf_fold A w f x) =
    ∫ x in cubes (Set.range A), f x * conj (exponentialCharacter (w - zf_real m) x) := by
  have fin : volume (cubes (Set.range A)) ≠ ⊤ := by rw [(zf_index_geometry ha).2.2]; simp
  let : IsFiniteMeasure (volume.restrict (cubes (Set.range A))) := isFiniteMeasure_restrict.mpr fin
  let weighted (x : Fin d → ℝ) := f x * conj (exponentialCharacter (w - zf_real m) x)
  have hi : IntegrableOn weighted (cubes (Set.range A)) := (zf_mem_weight hf _).integrable (by norm_num)
  rw [zf_split ha hi]
  have term (i : I) (x : Fin d → ℝ) :
      exponentialCharacter (zf_real m) x * (f (x + zf_real (A i)) * conj (exponentialCharacter w (x + zf_real (A i)))) =
      weighted (x + zf_real (A i)) := by
    simp only [weighted, zf_exp_sub, map_mul, starRingEnd_self_apply,
      zf_exp_add_x (zf_real m), zf_int_exp, mul_one]
    ring
  simp only [zf_fold, Finset.mul_sum, term]
  apply integral_finsetSum
  intro i _
  exact (zf_shift_pres (A i)).integrable_comp_emb (Homeomorph.addRight (zf_real (A i))).measurableEmbedding |>.mpr
    (hi.mono_set (zf_subcell A i))

/-- Cube Fourier uniqueness first recovers the finite row inner products almost everywhere.
    The finite spanning hypothesis then recovers every component. -/
theorem zf_fold_zero {I J : Type*} [Fintype I] [Fintype J]
    {A : I → Fin d → ℤ} (ha : Function.Injective A) (L : J → Fin d → ℝ)
    (span : Submodule.span ℂ (Set.range fun j => zf_rows A (L j)) = ⊤)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubes (Set.range A))))
    (hz : ∀ j m, ∫ x in cubes (Set.range A), f x * conj (exponentialCharacter (L j - zf_real m) x) = 0) :
    f =ᵐ[volume.restrict (cubes (Set.range A))] 0 := by
  have allj : ∀ᵐ x ∂volume.restrict (unitCube d), ∀ j, zf_fold A (L j) f x = 0 := by
    apply ae_all_iff.mpr
    intro j
    exact cube_fourier_unique _ (zf_fold_lp A (L j) hf) fun m => (zf_fold_coeff ha hf (L j) m).trans (hz j m)
  have allzero : ∀ᵐ x ∂volume.restrict (unitCube d), ∀ i, f (x + zf_real (A i)) = 0 := by
    filter_upwards [allj] with x hx
    let g : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => f (x + zf_real (A i)))
    have row (j : J) : inner ℂ (zf_rows A (L j)) g = 0 := by
      have h := hx j
      have hsum : zf_fold A (L j) f x = (inner ℂ (zf_rows A (L j)) g) * conj (exponentialCharacter (L j) x) := by
        rw [PiLp.inner_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [zf_exp_add_x, map_mul, RCLike.inner_apply, zf_rows, g, PiLp.toLp_apply]
        ring
      rw [hsum] at h
      exact (mul_eq_zero.mp h).resolve_right (by simp [exponentialCharacter])
    have hs : Submodule.span ℂ (Set.range fun j => zf_rows A (L j)) ≤ (innerSL ℂ g).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact inner_eq_zero_symm.mp (row j)
    rw [span] at hs
    have gz : g = 0 := inner_self_eq_zero.mp (hs (show g ∈ (⊤ : Submodule ℂ _) from trivial))
    intro i
    exact congrArg (fun z : EuclideanSpace ℂ I => z i) gz
  rw [zf_cells]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro i
  rw [← (zf_shift_pres (A i)).map_eq]
  apply (Homeomorph.addRight (zf_real (A i))).measurableEmbedding.ae_map_iff.mpr
  exact allzero.mono fun x hx => hx i

theorem zf_ortho_integral {I J : Type*} [Fintype I]
    {A : I → Fin d → ℤ} (ha : Function.Injective A) (L : J → Fin d → ℝ)
    (ho : Pairwise fun u v => inner ℂ (zf_rows A (L u)) (zf_rows A (L v)) = 0)
    (u v : J) (m n : Fin d → ℤ) (hne : L u + zf_real m ≠ L v + zf_real n) :
    ∫ x in cubes (Set.range A), exponentialCharacter (L v + zf_real n) x *
      conj (exponentialCharacter (L u + zf_real m) x) = 0 := by
  have fin : volume (cubes (Set.range A)) ≠ ⊤ := by rw [(zf_index_geometry ha).2.2]; simp
  let : IsFiniteMeasure (volume.restrict (cubes (Set.range A))) := isFiniteMeasure_restrict.mpr fin
  let w := (L v + zf_real n) - (L u + zf_real m)
  have hcalc : (∫ x in cubes (Set.range A), exponentialCharacter w x) =
      (∫ x in unitCube d, exponentialCharacter w x) * inner ℂ (zf_rows A (L u)) (zf_rows A (L v)) := by
    rw [zf_split ha ((exponentialCharacter_memLp fin w).integrable (by norm_num)), PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [zf_exp_add_x, integral_mul_const, RCLike.inner_apply, zf_rows, PiLp.toLp_apply]
    simp only [w, zf_exp_sub, zf_exp_add, zf_int_exp, mul_one]
  simp_rw [← zf_exp_sub]
  change (∫ x in cubes (Set.range A), exponentialCharacter w x) = 0
  rw [hcalc]
  by_cases h : u = v
  · subst v
    have he : w = zf_real (n-m) := by ext i; simp [w,zf_real]
    have hn : n-m ≠ 0 := fun hz => hne (by rw [sub_eq_zero.mp hz])
    rw [he, zf_unit_int _ hn, zero_mul]
  · rw [ho h, mul_zero]

theorem isSpectral_cubes_of_finite_spectrum {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {A : I → Fin d → ℤ} (ha : Function.Injective A) (L : J → Fin d → ℝ)
    (ho : Pairwise fun u v => inner ℂ (zf_rows A (L u)) (zf_rows A (L v)) = 0)
    (span : Submodule.span ℂ (Set.range fun j => zf_rows A (L j)) = ⊤) :
    isSpectral (cubes (Set.range A)) := by
  classical
  let Ω := cubes (Set.range A)
  let Λ := Set.range fun p : J × (Fin d → ℤ) => L p.1 + zf_real p.2
  obtain ⟨_,hm,hv⟩ := zf_index_geometry ha
  have fin : volume Ω ≠ ⊤ := by change volume (cubes _) ≠ ⊤; rw [hv]; simp
  have pos : 0 < volume Ω := by change 0 < volume (cubes _); rw [hv]; exact_mod_cast Fintype.card_pos
  let e (w : Fin d → ℝ) := (exponentialCharacter_memLp fin w).toLp (exponentialCharacter w)
  have innerE (w : Fin d → ℝ) (g : Lp ℂ 2 (volume.restrict Ω)) :
      inner ℂ (e w) g = ∫ x in Ω, g x * conj (exponentialCharacter w x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(exponentialCharacter_memLp fin w).coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ => g x * conj z) hx
  refine ⟨Λ,hm.nullMeasurableSet, pos,fin,?_,?_⟩
  · rintro _ ⟨⟨u,m⟩,rfl⟩ _ ⟨⟨v,n⟩,rfl⟩ hne
    rw [show inner ℂ (e _) (e _) = _ from innerE _ _]
    apply Eq.trans (integral_congr_ae ?_) (zf_ortho_integral ha L ho u v m n hne)
    filter_upwards [(exponentialCharacter_memLp fin (L v + zf_real n)).coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ => z * _) hx
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have hz (j : J) (m : Fin d → ℤ) :
        ∫ x in Ω, g x * conj (exponentialCharacter (L j - zf_real m) x) = 0 := by
      have hl : L j - zf_real m ∈ Λ := ⟨(j,-m), by ext i; simp [zf_real,sub_eq_add_neg]⟩
      rw [← innerE]
      apply Submodule.inner_right_of_mem_orthogonal _ hg
      exact Submodule.subset_span ⟨⟨_,hl⟩,rfl⟩
    apply Lp.ext
    exact (zf_fold_zero ha L span (Lp.memLp g) hz).trans (Lp.coeFn_zero ℂ 2 _).symm


end
end OpenProofs.Lib.ZhangFuglede
