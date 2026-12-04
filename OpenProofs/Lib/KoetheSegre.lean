import OpenProofs.Lib.KoetheHyperplane

/-! Homogeneous quotients and their degree-one sections. -/

noncomputable section

namespace OpenProofs.Lib.KoetheSegre

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {F ι : Type} [Field F]
abbrev SegrePoly (ι F : Type) [CommSemiring F] := MvPolynomial ι F

def quotientDegree (P : Ideal (SegrePoly ι F)) (d : ℕ) : Submodule F (SegrePoly ι F ⧸ P) :=
  (homogeneousSubmodule ι F d).map (Ideal.Quotient.mkₐ F P).toLinearMap

private instance (P : Ideal (SegrePoly ι F)) : SetLike.GradedMonoid (quotientDegree P) where
  one_mem := ⟨1,isHomogeneous_one ι F, map_one (Ideal.Quotient.mkₐ F P)⟩
  mul_mem := by
    rintro i j _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,IsHomogeneous.mul ha hb,map_mul (Ideal.Quotient.mkₐ F P) _ _⟩

private theorem quotient_internal (P : Ideal (SegrePoly ι F))
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) :
    DirectSum.IsInternal (quotientDegree P) := by
  classical
  let mk := Ideal.Quotient.mkₐ F P
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hs i hi
    choose! u hu he using hv
    have hsum : ∑ j ∈ s, u j ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change mk (∑ j ∈ s, u j) = 0
      rw [map_sum]
      exact (Finset.sum_congr rfl (fun j hj => he j hj)).trans hs
    have hpart := homogeneousComponent_mem_of_mem hP hsum i
    rw [map_sum,Finset.sum_eq_single_of_mem i hi] at hpart
    · rw [homogeneousComponent_eq_self (hu i hi)] at hpart
      rw [← he i hi]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpart
    · intro j hj hji
      simp [homogeneousComponent_of_mem (hu j hj),Ne.symm hji]
  · apply top_unique
    intro x _
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    change mk f ∈ _
    rw [← sum_homogeneousComponent f,map_sum]
    exact Submodule.sum_mem _ fun d _ => (le_iSup (quotientDegree P) d)
      (show mk (homogeneousComponent d f) ∈ quotientDegree P d from
        ⟨_,homogeneousComponent_mem _ _, rfl⟩)

@[instance_reducible] def quotientGrading (P : Ideal (SegrePoly ι F)) (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) :
    GradedAlgebra (quotientDegree P) := (quotient_internal P hP).gradedAlgebra

private theorem project_quotient (P : Ideal (SegrePoly ι F))
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) (d : ℕ) (f : SegrePoly ι F) :
    let := quotientGrading P hP
    GradedRing.proj (quotientDegree P) d (Ideal.Quotient.mk P f) =
      Ideal.Quotient.mk P (homogeneousComponent d f) := by
  let := quotientGrading P hP
  classical
  let mk := Ideal.Quotient.mkₐ F P
  have hmem (j : ℕ) : mk (homogeneousComponent j f) ∈ quotientDegree P j :=
    ⟨_,homogeneousComponent_mem _ _, rfl⟩
  change GradedRing.proj _ d (mk f) = _
  conv in mk f => rw [← sum_homogeneousComponent f,map_sum]
  rw [map_sum]
  by_cases h : d < f.totalDegree+1
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr h)]
    · exact DirectSum.decompose_of_mem_same _ (hmem d)
    · intro j _ hj
      exact DirectSum.decompose_of_mem_ne _ (hmem j) hj
  · rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
    exact Finset.sum_eq_zero fun j hj => DirectSum.decompose_of_mem_ne _ (hmem j)
      (fun he => h (he ▸ Finset.mem_range.mp hj))

/-- A degree-one equation can be imposed on a homogeneous prime without losing
more than one independent parameter. -/
theorem cut_quotient [Infinite F] [Fintype ι] (P : Ideal (SegrePoly ι F)) [P.IsPrime]
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F))
    {g : SegrePoly ι F} (hg : g.IsHomogeneous 1) :
    ∃ Q : Ideal (SegrePoly ι F), Q.IsPrime ∧ Q.IsHomogeneous (homogeneousSubmodule ι F) ∧
      P ≤ Q ∧ g ∈ Q ∧ Algebra.trdeg F (SegrePoly ι F ⧸ P) ≤ Algebra.trdeg F (SegrePoly ι F ⧸ Q) + 1 := by
  classical
  by_cases hm : g ∈ P
  · exact ⟨P,inferInstance,hP,le_rfl,hm,by simp⟩
  let A := SegrePoly ι F ⧸ P
  let mk := Ideal.Quotient.mkₐ F P
  let := quotientGrading P hP
  let e := Fintype.equivFin ι
  let x : Fin (Fintype.card ι+1) → A := Fin.cons (mk g) (fun i => mk (X (e.symm i)))
  have hx (i) : x i ∈ quotientDegree P 1 := by
    refine Fin.cases ⟨g,hg,rfl⟩ (fun j => ⟨X _,isHomogeneous_X _ _,rfl⟩) i
  have htop : Algebra.adjoin F (Set.range x) = ⊤ := by
    apply top_unique
    intro a ha
    clear ha
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    change mk f ∈ _
    induction f using MvPolynomial.induction_on with
    | C r => exact (Algebra.adjoin F (Set.range x)).algebraMap_mem r
    | add f g hf hg => simpa only [map_add] using add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      apply (Algebra.adjoin F (Set.range x)).mul_mem hf
      apply Algebra.subset_adjoin
      exact ⟨(e i).succ,by simp [x]⟩
  have hall : Algebra.IsIntegral (Algebra.adjoin F (Set.range x)) A := by
    rw [htop]
    exact ⟨fun a => isIntegral_algebraMap (x := (⟨a,trivial⟩ : (⊤ : Subalgebra F A)))⟩
  obtain ⟨J,t,z,hJ,homJ,hgJ,_,hz,ht⟩ := KoetheHyperplane.linear_cut
    (quotientDegree P) x hx (fun h => hm (Ideal.Quotient.eq_zero_iff_mem.mp h)) hall
  let Q := J.comap mk
  have incl : P ≤ Q := fun a ha => by
    change Ideal.Quotient.mk P a ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact J.zero_mem
  refine ⟨Q,Ideal.comap_isPrime _ _,?_,incl,hgJ,?_⟩
  · intro d f hf
    change mk _ ∈ J
    have hh := homJ d (show mk f ∈ J from hf)
    change GradedRing.proj (quotientDegree P) d (mk f) ∈ J at hh
    rw [show GradedRing.proj (quotientDegree P) d (mk f) =
      mk (homogeneousComponent d f) from project_quotient P hP d f] at hh
    convert! hh using 1
    exact congrArg mk (decomposition.decompose'_apply f d)
  · let ψ := (Ideal.Quotient.mkₐ F J).comp mk
    let lift : SegrePoly ι F ⧸ Q →ₐ[F] A ⧸ J := Ideal.Quotient.liftₐ Q ψ (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
    choose u hu using fun i => Ideal.Quotient.mk_surjective (z i)
    have unabh : AlgebraicIndependent F (fun i => Ideal.Quotient.mk Q (u i)) := by
      apply AlgebraicIndependent.of_comp lift
      convert! hz using 1
      funext i
      change Ideal.Quotient.mk J (Ideal.Quotient.mk P (u i)) = Ideal.Quotient.mk J (z i)
      rw [hu]
    have tz : (t : Cardinal) ≤ Algebra.trdeg F (SegrePoly ι F ⧸ Q) := by
      simpa using unabh.cardinalMk_le_trdeg
    exact ht.trans (by simpa only [Nat.cast_add,Nat.cast_one] using add_le_add_left tz 1)

section Product

variable {κ : Type}

/-- Adjoin a new block with three free coordinates, recording only the
products of old coordinates with one new coordinate. -/
def productMap (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3) :
    SegrePoly κ F →ₐ[F] SegrePoly (Fin 3) (SegrePoly ι F ⧸ P) :=
  aeval (fun w => C (Ideal.Quotient.mk P (X (e w).1)) * X (e w).2)

def productPrime (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3) : Ideal (SegrePoly κ F) :=
  RingHom.ker (productMap P e).toRingHom

theorem product_prime (P : Ideal (SegrePoly ι F)) [P.IsPrime] (e : κ ≃ ι × Fin 3) :
    (productPrime P e).IsPrime := RingHom.ker_isPrime _

theorem product_homogeneous (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3) :
    (productPrime P e).IsHomogeneous (homogeneousSubmodule κ F) := by
  classical
  let A := SegrePoly ι F ⧸ P
  let φ := productMap P e
  intro d f hf
  change φ _ = 0
  rw [show ((DirectSum.decompose (homogeneousSubmodule κ F) f d : _) : SegrePoly κ F) =
    homogeneousComponent d f from decomposition.decompose'_apply f d]
  change φ f = 0 at hf
  let z := fun j => φ (homogeneousComponent j f)
  have hz (j : ℕ) : (z j).IsHomogeneous j := by
    simpa only [z,φ,productMap,one_mul] using (homogeneousComponent_isHomogeneous j f).aeval
      (fun w => C (Ideal.Quotient.mk P (X (e w).1)) * X (e w).2)
      (fun w => isHomogeneous_C_mul_X _ _)
  by_cases hd : d < f.totalDegree+1
  · have hs : ∑ j ∈ Finset.range (f.totalDegree+1), z j = 0 := by
      simp only [z,← map_sum,sum_homogeneousComponent,hf]
    have he := congrArg (homogeneousComponent (R := A) d) hs
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)] at he
    · exact (homogeneousComponent_eq_self (hz d)).symm.trans he
    · intro i _ hi
      simp [homogeneousComponent_of_mem (hz i),Ne.symm hi]
  · rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]

private theorem scaled_variables_injective {A σ : Type} [CommRing A] [IsDomain A]
    {a : A} (ha : a ≠ 0) :
    Function.Injective (aeval (fun i : σ => C a * X i) : SegrePoly σ A →ₐ[A] SegrePoly σ A) := by
  classical
  let φ := aeval (R := A) (fun i : σ => C a * X i)
  have hm (d : σ →₀ ℕ) (b : A) : φ (monomial d b) =
      monomial d (b * ∏ i ∈ d.support, a ^ d i) := by
    simp only [φ,aeval_monomial, algebraMap_eq, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      ← map_pow,← map_prod,prod_X_pow_eq_monomial,C_mul_monomial,mul_one]
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  ext d
  have he := congrArg (coeff d) hf
  change coeff d (φ f) = coeff d 0 at he
  conv at he in φ f => rw [← f.support_sum_monomial_coeff,map_sum]
  simp only [coeff_sum,hm,coeff_monomial,coeff_zero] at he
  by_cases hd : d ∈ f.support
  · have hn : (∏ i ∈ d.support, a ^ d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ ha)
    simpa [hd,hn] using he
  · simpa using notMem_support_iff.mp hd

/-- Two independent affine coordinates are gained by adjoining a three-coordinate block. -/
theorem product_dimension (P : Ideal (SegrePoly ι F)) [P.IsPrime] (e : κ ≃ ι × Fin 3)
    {i₀ : ι} (hv : X i₀ ∉ P) :
    Algebra.trdeg F (SegrePoly ι F ⧸ P) + 2 ≤ Algebra.trdeg F (SegrePoly κ F ⧸ productPrime P e) := by
  classical
  let A := SegrePoly ι F ⧸ P
  let φ := productMap P e
  let spec : SegrePoly (Fin 3) A →ₐ[A] SegrePoly (Fin 2) A := aeval (Fin.cons 1 X)
  let θ := (spec.restrictScalars F).comp φ
  let U : Subalgebra F (SegrePoly (Fin 2) A) := θ.range
  let : CommRing U := Subalgebra.toCommRing (R := F) (A := SegrePoly (Fin 2) A) U
  let v := Ideal.Quotient.mk P (X i₀)
  have hv' : v ≠ 0 := fun h => hv (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have img (i : ι) (j : Fin 3) :
      θ (X (e.symm (i,j))) = C (Ideal.Quotient.mk P (X i)) * ((Fin.cons 1 X : Fin 3 → SegrePoly (Fin 2) A) j) := by
    change spec (productMap P e (X (e.symm (i,j)))) = _
    rw [productMap,aeval_X,e.apply_symm_apply,map_mul]
    exact congrArg₂ (· * ·) (aeval_C _ _) (aeval_X _ _)
  have coeffs (a : A) : C a ∈ U := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    induction f using MvPolynomial.induction_on with
    | C r => exact U.algebraMap_mem r
    | add f g hf hg => simpa only [map_add] using U.add_mem hf hg
    | mul_X f i hf =>
      simp only [map_mul]
      apply U.mul_mem hf
      exact ⟨_,(img i 0).trans (mul_one _)⟩
  let scale : SegrePoly (Fin 2) A →ₐ[A] SegrePoly (Fin 2) A := aeval (fun j => C v * X j)
  have member (f : SegrePoly (Fin 2) A) : scale f ∈ U := by
    induction f using MvPolynomial.induction_on with
    | C r => simpa [scale] using coeffs r
    | add f g hf hg => simpa only [map_add] using U.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      apply U.mul_mem hf
      exact ⟨_,(img i₀ i.succ).trans (by simp [scale,v])⟩
  let emb := (scale.restrictScalars F).codRestrict U member
  have hinj : Function.Injective emb := fun x y h =>
    scaled_variables_injective hv' (congrArg Subtype.val h)
  let ψ : (SegrePoly κ F ⧸ productPrime P e) →ₐ[F] U :=
    Ideal.Quotient.liftₐ _ θ.rangeRestrict (fun a ha => by
      apply Subtype.ext
      change spec (φ a) = 0
      rw [show φ a = 0 from ha,map_zero])
  have onto : Function.Surjective ψ := by
    rintro ⟨a,b,hb⟩
    exact ⟨Ideal.Quotient.mk _ b,Subtype.ext hb⟩
  have hl : Algebra.trdeg F (SegrePoly (Fin 2) A) ≤ Algebra.trdeg F U := trdeg_le_of_injective emb hinj
  have hr : Algebra.trdeg F U ≤ Algebra.trdeg F (SegrePoly κ F ⧸ productPrime P e) :=
    trdeg_le_of_surjective ψ onto
  have hdim := hl.trans hr
  rw [← trdeg_add_eq F A,MvPolynomial.trdeg_of_isDomain] at hdim
  simpa [A] using hdim

theorem eval_scaled {B : Type} [CommRing B] [Algebra F B] {f : SegrePoly ι F}
    {d : ℕ} (hf : f.IsHomogeneous d) (x : ι → B) (b : B) :
    aeval (fun i => x i * b) f = aeval x f * b^d := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff,map_sum]
  conv in aeval x f => rw [← f.support_sum_monomial_coeff,map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [aeval_monomial,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hf.degree_eq_sum_deg_support hw,mul_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem slice_equation (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3)
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) (j : Fin 3) {f : SegrePoly ι F} (hf : f ∈ P) :
    rename (fun i => e.symm (i,j)) f ∈ productPrime P e := by
  classical
  let A := SegrePoly ι F ⧸ P
  let m := Ideal.Quotient.mkₐ F P
  let vars (i : ι) : SegrePoly (Fin 3) A := C (m (X i))
  have eqn : aeval vars = (IsScalarTower.toAlgHom F A (SegrePoly (Fin 3) A)).comp m := by
    ext i : 1
    exact aeval_X _ _
  change productMap P e _ = 0
  conv in f => rw [← sum_homogeneousComponent f]
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro d _
  dsimp only [productMap]
  rw [aeval_rename]
  have repl : (fun w : κ => C (Ideal.Quotient.mk P (X (e w).1)) * X (e w).2) ∘ (fun i => e.symm (i,j)) =
      (fun i => vars i * X j) := by funext i; simp only [Function.comp_apply,e.apply_symm_apply]; rfl
  change aeval _ (homogeneousComponent d f) = 0
  rw [repl,eval_scaled (homogeneousComponent_isHomogeneous d f) vars (X j),eqn]
  have hz : m (homogeneousComponent d f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hP hf _)
  change C (m (homogeneousComponent d f)) * X j ^ d = 0
  rw [hz,map_zero,zero_mul]

theorem split_product_point (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3)
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) {t : κ → F}
    (ht : t ∈ zeroLocus F (productPrime P e)) (ht0 : t ≠ 0) :
    ∃ u : ι → F, ∃ b : Fin 3 → F, u ∈ zeroLocus F P ∧ u ≠ 0 ∧ b ≠ 0 ∧
      ∀ w, t w = u (e w).1 * b (e w).2 := by
  classical
  obtain ⟨w₀,hw⟩ : ∃ w, t w ≠ 0 := Function.ne_iff.mp ht0
  let i₀ := (e w₀).1
  let j₀ := (e w₀).2
  let u := fun i => t (e.symm (i,j₀))
  let b := fun j => t (e.symm (i₀,j)) / t w₀
  have u0 : u i₀ = t w₀ := by simp [u,i₀,j₀]
  have b0 : b j₀ = 1 := by simp [b,i₀,j₀,hw]
  refine ⟨u,b,fun f hf => ?_,fun h => hw (u0.symm.trans (congrFun h i₀)),
    fun h => one_ne_zero (b0.symm.trans (congrFun h j₀)),?_⟩
  · have z := ht _ (slice_equation P e hP j₀ hf)
    rw [aeval_rename] at z
    exact z
  · intro w
    let l := e.symm ((e w).1,j₀)
    let r := e.symm (i₀,(e w).2)
    have hrel : X w * X w₀ - X l * X r ∈ productPrime P e := by
      change productMap P e _ = 0
      simp [productMap,l,r,i₀,j₀]
      ring
    have hh := ht _ hrel
    simp only [map_sub,map_mul,aeval_X,sub_eq_zero] at hh
    change t w = t l * (t r / t w₀)
    rw [← mul_div_assoc,eq_div_iff hw]
    exact hh

def fixedSub (e : κ ≃ ι × Fin 3) (b : Fin 3 → F) : SegrePoly κ F →ₐ[F] SegrePoly ι F :=
  aeval (fun w => C (b (e w).2) * X (e w).1)

private def fixedSection (e : κ ≃ ι × Fin 3) (b : Fin 3 → F) (j : Fin 3) :
    SegrePoly ι F →ₐ[F] SegrePoly κ F := aeval (fun i => C (b j)⁻¹ * X (e.symm (i,j)))

set_option backward.isDefEq.respectTransparency false in
private theorem fixed_retract (e : κ ≃ ι × Fin 3) {b : Fin 3 → F} {j : Fin 3} (h : b j ≠ 0) :
    (fixedSub e b).comp (fixedSection e b j) = AlgHom.id F (SegrePoly ι F) := by
  ext i : 1
  change fixedSub e b (fixedSection e b j (X i)) = X i
  rw [fixedSection,aeval_X,map_mul]
  simp only [fixedSub,aeval_C,aeval_X,e.apply_symm_apply,algebraMap_eq,← mul_assoc,
    ← map_mul,inv_mul_cancel₀ h,map_one,one_mul]

theorem fixed_dimension (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3) {b : Fin 3 → F} (hb : b ≠ 0) :
    Algebra.trdeg F (SegrePoly ι F ⧸ P) ≤ Algebra.trdeg F (SegrePoly κ F ⧸ P.comap (fixedSub e b)) := by
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp hb
  let φ := (Ideal.Quotient.mkₐ F P).comp (fixedSub e b)
  let ψ : SegrePoly κ F ⧸ P.comap (fixedSub e b) →ₐ[F] SegrePoly ι F ⧸ P :=
    Ideal.Quotient.liftₐ _ φ (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  apply trdeg_le_of_surjective ψ
  intro x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ (fixedSection e b j f),
    congrArg (Ideal.Quotient.mk P) (DFunLike.congr_fun (fixed_retract e hj) f)⟩

theorem fixed_homogeneous (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3) (b : Fin 3 → F)
    (hP : P.IsHomogeneous (homogeneousSubmodule ι F)) :
    (P.comap (fixedSub e b)).IsHomogeneous (homogeneousSubmodule κ F) := by
  classical
  let φ := fixedSub e b
  intro d f hf
  change φ _ ∈ P
  rw [show ((DirectSum.decompose (homogeneousSubmodule κ F) f d : _) : SegrePoly κ F) =
    homogeneousComponent d f from decomposition.decompose'_apply f d]
  have hom (j : ℕ) : (φ (homogeneousComponent j f)).IsHomogeneous j := by
    simpa only [φ,fixedSub,one_mul] using (homogeneousComponent_isHomogeneous j f).aeval
      (fun w => C (b (e w).2) * X (e w).1) (fun w => isHomogeneous_C_mul_X _ _)
  have h := homogeneousComponent_mem_of_mem hP (show φ f ∈ P from hf) d
  by_cases hd : d < f.totalDegree+1
  · conv at h in φ f => rw [← sum_homogeneousComponent f,map_sum]
    rw [map_sum,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)] at h
    · rwa [homogeneousComponent_eq_self (hom d)] at h
    · intro i _ hi
      simp [homogeneousComponent_of_mem (hom i),Ne.symm hi]
  · rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
    exact P.zero_mem

theorem split_fixed_point (P : Ideal (SegrePoly ι F)) (e : κ ≃ ι × Fin 3) {b : Fin 3 → F}
    (hb : b ≠ 0) {t : κ → F} (ht : t ∈ zeroLocus F (P.comap (fixedSub e b))) (ht0 : t ≠ 0) :
    ∃ u : ι → F, u ∈ zeroLocus F P ∧ u ≠ 0 ∧ ∀ w, t w = u (e w).1 * b (e w).2 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp hb
  let s := fixedSection e b j
  let u := fun i => (b j)⁻¹ * t (e.symm (i,j))
  have hs (f) : fixedSub e b (s f) = f := DFunLike.congr_fun (fixed_retract e hj) f
  have val : (aeval t).comp s = aeval u := by ext i; simp [s,fixedSection,u]
  have eqn (w : κ) : t w = u (e w).1 * b (e w).2 := by
    have hz : X w - s (fixedSub e b (X w)) ∈ P.comap (fixedSub e b) := by
      change fixedSub e b _ ∈ P
      rw [map_sub,hs,sub_self]
      exact P.zero_mem
    have hh := ht _ hz
    simp only [map_sub,aeval_X,sub_eq_zero] at hh
    rw [hh,← AlgHom.comp_apply,val]
    simp [fixedSub,mul_comm]
  refine ⟨u,fun f hf => ?_,fun h => ht0 (funext fun w => by simp [eqn w,h]),eqn⟩
  have hm : s f ∈ P.comap (fixedSub e b) := by change fixedSub e b (s f) ∈ P; rwa [hs]
  exact (DFunLike.congr_fun val f).symm.trans (ht _ hm)

end Product

end OpenProofs.Lib.KoetheSegre
